import Grassmann.Graph.Adjacency
import Grassmann.Subspace.LocalFun
import Grassmann.Graph.ZoomWindow
import UniqueGames.DKKMS.AgreementTest.Assignment
import Probability.FDist.Uniform
import Grassmann.Counting.GrCard
import Hardness.FourToOne.Prelim.Ambient

/-!
# The Grassmann graph, its edge distribution, and tables with nil (Sections 3.1 and 3.2.2)

This file sets up the Grassmann-side vocabulary of Fei, Minzer and Wang, *On the Hardness of 4-to-1
Games with Perfect Completeness* (ECCC TR26-179):

* `Hardness.FourToOne.Gr V ℓ`: the vertex set of the Grassmann graph `Gr(V,ℓ)` of Section 3.1,
  i.e. the `ℓ`-dimensional subspaces of `V`.  This is `Grassmann.GrVertex` under the paper's name,
  and the adjacency relation "meet in dimension `ℓ-1`" is `Grassmann.GrVertex.Adjacent`.
* `Hardness.FourToOne.grassmannEdge V ℓ`: the paper's `𝒢(V,ℓ)`, the uniform distribution over the
  (ordered) edges of `Gr(V,ℓ)`, as a `Probability.FDist`.
* Tables with a nil element, `F[L] ∈ L^* ∪ {nil}` (Section 3.2.2), together with the passing
  probability of the Grassmann agreement test and of the "equality test" of Theorem 3.3.
* Zoom-in / zoom-out vocabulary: the conditional distribution of `L ∈ Gr(V,ℓ)` given
  `Q ⊆ L ⊆ W`, which is the uniform distribution on the zoom window `Grassmann.zoom`.

## Relation to `UniqueGames.DKKMS.agr`

The formalization of Dinur, Khot, Kindler, Minzer and Safra (DKKMS) has a Grassmann agreement test,
`UniqueGames.DKKMS.agrT`/`UniqueGames.DKKMS.agr`.  It is *not* the same functional as the paper's:
`agr_t` samples `L'` of dimension `t` and then `L₁, L₂ ⊇ L'` *independently* (so the diagonal
`L₁ = L₂` has positive weight), whereas the paper's `𝒢(V,ℓ)` is uniform over the edges of the
graph, i.e. over pairs with `dim(L₁ ∩ L₂) = ℓ - 1` exactly; and the paper's tables are partial
(`Option`-valued).  The two are related by `grassmannTestPass_le_agr` below.

## Convention on empty windows

All probabilities in this file are taken through `unifProb`, which is the `FDist.uniform`
probability on a nonempty finite type and `0` on an empty one.  This keeps every statement of
Sections 3-6 total: no definition needs a `Nonempty` side condition.
-/

namespace Hardness.FourToOne

open Boolean Grassmann Probability Boolean Grassmann Probability Boolean Grassmann Probability Boolean Grassmann Probability
open UniqueGames.DKKMS

noncomputable section

universe u

variable {V : Type u} [AddCommGroup V] [Module F2 V] {ell : ℕ}

/-! ## Uniform probabilities on a possibly empty finite type -/

/-- The probability of `E` under the uniform distribution on the finite type `α`, with the
convention that it is `0` when `α` is empty.  The probabilities of this formalization of TR26-179
are phrased through it, so that empty zoom windows need no side condition. -/
def unifProb (α : Type*) [Fintype α] (E : α → Prop) : ℝ := by
  classical
  exact if h : Nonempty α then haveI := h; (FDist.uniform α).prob E else 0

theorem unifProb_nonneg (α : Type*) [Fintype α] (E : α → Prop) : 0 ≤ unifProb α E := by
  classical
  unfold unifProb
  split
  · exact FDist.prob_nonneg _ _
  · exact le_refl 0

theorem unifProb_le_one (α : Type*) [Fintype α] (E : α → Prop) : unifProb α E ≤ 1 := by
  classical
  unfold unifProb
  split
  · exact FDist.prob_le_one _ _
  · norm_num

/-- On a nonempty type `unifProb` is the `FDist.uniform` probability. -/
theorem unifProb_eq_prob (α : Type*) [Fintype α] [hne : Nonempty α] (E : α → Prop)
    [DecidablePred E] : unifProb α E = (FDist.uniform α).prob E := by
  classical
  unfold unifProb
  rw [dif_pos hne]
  congr 1

/-- `unifProb` is the uniform average of the indicator of `E`. -/
theorem unifProb_eq_ratio (α : Type*) [Fintype α] [Nonempty α] (E : α → Prop)
    [DecidablePred E] :
    unifProb α E = (∑ a : α, if E a then (1 : ℝ) else 0) / (Fintype.card α : ℝ) := by
  classical
  rw [unifProb_eq_prob]
  exact FDist.uniform_prob_eq_average_indicator α E

/-! ## The Grassmann graph `Gr(V, ℓ)` (Section 3.1) -/

/-- **Section 3.1.**  The vertex set of the Grassmann graph `Gr(V,ℓ)`: the `ℓ`-dimensional
subspaces of `V`.  This is `Grassmann.GrVertex` under the paper's name
(argument order follows the paper). -/
abbrev Gr (V : Type u) [AddCommGroup V] [Module F2 V] (ell : ℕ) : Type u := GrVertex ell V

/-- **Section 3.1.**  The paper's `Gr(𝔽₂^ι, ℓ)` in the ambient coordinate encoding of
`Hardness.FourToOne.Prelim.Ambient`. -/
abbrev GrAmbient (ι : Type*) [Fintype ι] [DecidableEq ι] (ell : ℕ) : Type _ :=
  Gr (F2Vec ι) ell

/-- **Section 3.1.**  An edge of the Grassmann graph, as an *ordered* pair of vertices meeting in
dimension `ℓ - 1`.  Adjacency is `GrVertex.Adjacent`. -/
def GrEdge (V : Type u) [AddCommGroup V] [Module F2 V] (ell : ℕ) : Type u :=
  {p : Gr V ell × Gr V ell // GrVertex.Adjacent p.1 p.2}

instance instFiniteGrEdge [Finite V] : Finite (GrEdge V ell) := by
  unfold GrEdge; infer_instance

instance instFintypeGrEdge [Finite V] : Fintype (GrEdge V ell) := Fintype.ofFinite _

/-- The first endpoint of an edge. -/
abbrev GrEdge.fst (e : GrEdge V ell) : Gr V ell := e.1.1

/-- The second endpoint of an edge. -/
abbrev GrEdge.snd (e : GrEdge V ell) : Gr V ell := e.1.2

/-- The intersection `L₁ ∩ L₂` of the endpoints of an edge; it has dimension `ℓ - 1`. -/
abbrev GrEdge.meet (e : GrEdge V ell) : Submodule F2 V :=
  (e.fst : Submodule F2 V) ⊓ (e.snd : Submodule F2 V)

theorem GrEdge.finrank_meet (e : GrEdge V ell) :
    Module.finrank F2 e.meet = ell - 1 := e.2

theorem GrEdge.meet_le_fst (e : GrEdge V ell) : e.meet ≤ (e.fst : Submodule F2 V) := inf_le_left

theorem GrEdge.meet_le_snd (e : GrEdge V ell) : e.meet ≤ (e.snd : Submodule F2 V) := inf_le_right

/-! ## The distributions of Section 3.1 -/

/-- **Section 3.1.**  The uniform distribution over the vertices of `Gr(V,ℓ)`. -/
def grassmannVertex (V : Type u) [AddCommGroup V] [Module F2 V] (ell : ℕ) [Finite V]
    [Nonempty (Gr V ell)] : FDist (Gr V ell) :=
  FDist.uniform (Gr V ell)

/-- **Section 3.1.**  The paper's `𝒢(V,ℓ)`: the uniform distribution over the edges of the
Grassmann graph, i.e. over ordered pairs `(L₁,L₂)` of `ℓ`-dimensional subspaces with
`dim (L₁ ∩ L₂) = ℓ - 1`. -/
def grassmannEdge (V : Type u) [AddCommGroup V] [Module F2 V] (ell : ℕ) [Finite V]
    [Nonempty (GrEdge V ell)] : FDist (GrEdge V ell) :=
  FDist.uniform (GrEdge V ell)

/-! ## Zoom-ins and zoom-outs -/

variable [Finite V] [Module.Finite F2 V]

/-- **Section 3.2.2.**  The zoom window `{L ∈ Gr(V,ℓ) : Q ⊆ L ⊆ W}` as a type.  Its underlying
`Finset` is `Grassmann.zoom`. -/
def GrZoom (V : Type u) [AddCommGroup V] [Module F2 V] [Finite V] [Module.Finite F2 V]
    (ell : ℕ) (Q W : Submodule F2 V) : Type u :=
  {L : Gr V ell // L ∈ zoom ell Q W}

instance instFintypeGrZoom (ell : ℕ) (Q W : Submodule F2 V) :
    Fintype (GrZoom V ell Q W) := by
  unfold GrZoom; infer_instance

theorem mem_grZoom {ell : ℕ} {Q W : Submodule F2 V} (L : GrZoom V ell Q W) :
    Q ≤ (L.1 : Submodule F2 V) ∧ (L.1 : Submodule F2 V) ≤ W :=
  mem_zoom.1 L.2

/-- **Section 3.2.2.**  The conditional distribution of `L ∈ Gr(V,ℓ)` given `Q ⊆ L ⊆ W`: the
uniform distribution on the zoom window. -/
def zoomDist (ell : ℕ) (Q W : Submodule F2 V) [Nonempty (GrZoom V ell Q W)] :
    FDist (GrZoom V ell Q W) :=
  FDist.uniform (GrZoom V ell Q W)

/-- **Section 3.2.2.**  The conditional probability
`P_{L ∈ Gr(V,ℓ)}[E(L) | Q ⊆ L ⊆ W]`, with the convention that it is `0` when no such `L`
exists. -/
def zoomProb (ell : ℕ) (Q W : Submodule F2 V) (E : Gr V ell → Prop) : ℝ :=
  unifProb (GrZoom V ell Q W) fun L => E L.1

theorem zoomProb_nonneg (ell : ℕ) (Q W : Submodule F2 V) (E : Gr V ell → Prop) :
    0 ≤ zoomProb ell Q W E :=
  unifProb_nonneg _ _

theorem zoomProb_le_one (ell : ℕ) (Q W : Submodule F2 V) (E : Gr V ell → Prop) :
    zoomProb ell Q W E ≤ 1 :=
  unifProb_le_one _ _

/-- A zoom window with consistent dimension constraints is nonempty, so the conditional
distribution `zoomDist` exists there.  This is `Grassmann.zoom_nonempty`. -/
theorem nonempty_grZoom {ell : ℕ} {Q W : Submodule F2 V} (hQW : Q ≤ W)
    (hQ : Module.finrank F2 Q ≤ ell) (hW : ell ≤ Module.finrank F2 W) :
    Nonempty (GrZoom V ell Q W) := by
  obtain ⟨L, hL⟩ := zoom_nonempty (ell := ell) hQW hQ hW
  exact ⟨⟨L, hL⟩⟩

/-! ## Tables with a nil element (Section 3.2.2) -/

/-- **Section 3.2.2.**  A table `F[L] ∈ Σ ∪ {nil}` over the vertices of `Gr(V,ℓ)`, valued in a
fixed alphabet `Σ`.  `none` is the paper's `nil`. -/
def Table (V : Type u) [AddCommGroup V] [Module F2 V] (ell : ℕ) (σ : Type*) : Type _ :=
  Gr V ell → Option σ

/-- **Section 3.2.2.**  A table `F[L] ∈ L^* ∪ {nil}` of *linear functionals*: a partial
assignment.  `none` is the paper's `nil`; the total case is `UniqueGames.DKKMS.Assignment`. -/
def PartialAssignment (V : Type u) [AddCommGroup V] [Module F2 V] (ell : ℕ) : Type u :=
  ∀ L : Gr V ell, Option (VertexFun L)

/-- The partial assignment underlying a total one: no entry is nil. -/
def PartialAssignment.ofTotal (F : Assignment ell V) : PartialAssignment V ell :=
  fun L => some (F L)

/-- **Section 3.2.2.**  The event of the Grassmann agreement test on an ordered pair of
subspaces: `F[L₁]|_{L₁ ∩ L₂} = F[L₂]|_{L₁ ∩ L₂}`, which by convention *fails* when either entry
is nil. -/
def AgreeOnMeet (F : PartialAssignment V ell) (L₁ L₂ : Gr V ell) : Prop :=
  (F L₁).map (resLE (inf_le_left :
      (L₁ : Submodule F2 V) ⊓ (L₂ : Submodule F2 V) ≤ (L₁ : Submodule F2 V)))
    = (F L₂).map (resLE (inf_le_right :
      (L₁ : Submodule F2 V) ⊓ (L₂ : Submodule F2 V) ≤ (L₂ : Submodule F2 V)))
  ∧ F L₁ ≠ none

omit [Finite V] [Module.Finite F2 V] in
theorem AgreeOnMeet.exists {F : PartialAssignment V ell} {L₁ L₂ : Gr V ell}
    (h : AgreeOnMeet F L₁ L₂) :
    ∃ f₁ f₂, F L₁ = some f₁ ∧ F L₂ = some f₂ ∧
      resLE (inf_le_left :
        (L₁ : Submodule F2 V) ⊓ (L₂ : Submodule F2 V) ≤ (L₁ : Submodule F2 V)) f₁
        = resLE (inf_le_right :
        (L₁ : Submodule F2 V) ⊓ (L₂ : Submodule F2 V) ≤ (L₂ : Submodule F2 V)) f₂ := by
  obtain ⟨hmap, hne⟩ := h
  obtain ⟨f₁, hf₁⟩ := Option.ne_none_iff_exists'.1 hne
  rw [hf₁, Option.map_some] at hmap
  cases hF₂ : F L₂ with
  | none => rw [hF₂, Option.map_none] at hmap; exact absurd hmap (by simp)
  | some f₂ =>
      refine ⟨f₁, f₂, hf₁, rfl, ?_⟩
      rw [hF₂, Option.map_some] at hmap
      exact Option.some_injective _ hmap

/-- **Section 3.2.2.**  The passing probability of the Grassmann agreement test on a table with
nil:
`P_{(L₁,L₂) ~ 𝒢(V,ℓ)}[ F[L₁]|_{L₁∩L₂} = F[L₂]|_{L₁∩L₂} ]`,
the event being false whenever either entry is nil. -/
def grassmannTestPass (F : PartialAssignment V ell) : ℝ :=
  unifProb (GrEdge V ell) fun e => AgreeOnMeet F e.fst e.snd

omit [Module.Finite F2 V] in
theorem grassmannTestPass_nonneg (F : PartialAssignment V ell) :
    0 ≤ grassmannTestPass F := unifProb_nonneg _ _

omit [Module.Finite F2 V] in
theorem grassmannTestPass_le_one (F : PartialAssignment V ell) :
    grassmannTestPass F ≤ 1 := unifProb_le_one _ _

/-- **Theorem 3.3.**  The passing probability of the "equality test" on a `Σ`-valued table:
`P_{(L₁,L₂) ~ 𝒢(V,ℓ)}[ F[L₁] = F[L₂] ≠ nil ]`. -/
def equalityTestPass {σ : Type*} (F : Table V ell σ) : ℝ :=
  unifProb (GrEdge V ell) fun e => F e.fst = F e.snd ∧ F e.fst ≠ none

omit [Module.Finite F2 V] in
theorem equalityTestPass_nonneg {σ : Type*} (F : Table V ell σ) :
    0 ≤ equalityTestPass F := unifProb_nonneg _ _

omit [Module.Finite F2 V] in
theorem equalityTestPass_le_one {σ : Type*} (F : Table V ell σ) :
    equalityTestPass F ≤ 1 := unifProb_le_one _ _

/-! ### Comparison with the DKKMS agreement test

`UniqueGames.DKKMS.agr = agr_{ℓ-1}` samples `L'` of dimension `ℓ-1` uniformly and then `L₁, L₂ ⊇ L'`
*independently*, so it charges the diagonal `L₁ = L₂` (which always agrees).  The paper's
`𝒢(V,ℓ)` is uniform over the *edges*, i.e. over the off-diagonal pairs of such a window.  Writing
`z` for the common size of a window `{L : L' ⊆ L}` (constant by `Grassmann.card_zoom_eq_grCard`) and
`a(L')` for the number of agreeing off-diagonal pairs above `L'`, the two quantities are

  `grassmannTestPass = (∑ a(L')) / (G·(z² - z))`,   `agr = (1/G)·∑ (a(L') + z)/z²`,

and the comparison is the termwise inequality `a/(z² - z) ≤ (a + z)/z²`, which holds because
`a ≤ z² - z`.  Every degenerate case (`z = 0`, `z = 1`, `G = 0`, `ℓ = 0`) is covered: there the
left-hand side is `0` by the empty-window convention, except at `ℓ = 0` where both sides are `1`. -/

/-- A counting formula for `unifProb`, valid on an empty type as well (both sides are then `0`). -/
theorem unifProb_eq_card_div (α : Type*) [Fintype α] (E : α → Prop) [DecidablePred E] :
    unifProb α E = ((Finset.univ.filter E).card : ℝ) / (Fintype.card α : ℝ) := by
  classical
  rcases isEmpty_or_nonempty α with hα | hα
  · have h2 : Fintype.card α = 0 := Fintype.card_eq_zero
    unfold unifProb
    rw [dif_neg (not_nonempty_iff.2 hα), h2]
    simp
  · rw [unifProb_eq_ratio]
    congr 1
    simp [Finset.sum_boole]

/-- A `Finset.filter` count, read as a `Nat.card`. -/
theorem card_filter_eq_natCard {α : Type*} [Fintype α] (r : α → Prop) [DecidablePred r] :
    (Finset.univ.filter r).card = Nat.card {a : α // r a} := by
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]

section EdgeVsAgr

open Grassmann.GrVertex Boolean Grassmann

variable {d : ℕ}

/-- The intersection of two distinct `(d+1)`-spaces has dimension at most `d`. -/
theorem finrank_inf_le_of_ne {L₁ L₂ : GrVertex (d + 1) V} (hne : L₁ ≠ L₂) :
    Module.finrank F2 ↥((L₁ : Submodule F2 V) ⊓ (L₂ : Submodule F2 V)) ≤ d := by
  by_contra hcon
  have hge : d + 1 ≤ Module.finrank F2 ↥((L₁ : Submodule F2 V) ⊓ (L₂ : Submodule F2 V)) := by
    omega
  have h1 : ((L₁ : Submodule F2 V) ⊓ (L₂ : Submodule F2 V)) = (L₁ : Submodule F2 V) :=
    Submodule.eq_of_le_of_finrank_le inf_le_left (by rw [L₁.2]; exact hge)
  have h12 : (L₁ : Submodule F2 V) ≤ (L₂ : Submodule F2 V) := h1 ▸ inf_le_right
  exact hne (GrVertex.ext (Submodule.eq_of_le_of_finrank_le h12 (by rw [L₁.2, L₂.2])))

/-- The off-diagonal pairs of `(d+1)`-spaces above a fixed `d`-space: exactly the edges of
`Gr(V, d+1)` whose meet is that space. -/
def offPairs (d : ℕ) (Lp : GrVertex d V) :
    Finset (GrVertex (d + 1) V × GrVertex (d + 1) V) :=
  ((zoom (d + 1) (Lp : Submodule F2 V) ⊤) ×ˢ
      (zoom (d + 1) (Lp : Submodule F2 V) ⊤)).filter fun p => p.1 ≠ p.2

theorem mem_offPairs {Lp : GrVertex d V} {p : GrVertex (d + 1) V × GrVertex (d + 1) V} :
    p ∈ offPairs d Lp ↔ (Lp : Submodule F2 V) ≤ (p.1 : Submodule F2 V) ∧
      (Lp : Submodule F2 V) ≤ (p.2 : Submodule F2 V) ∧ p.1 ≠ p.2 := by
  rw [offPairs, Finset.mem_filter, Finset.mem_product, mem_zoom_top, mem_zoom_top]
  tauto

/-- The meet of an off-diagonal pair above `Lp` is `Lp` itself. -/
theorem meet_eq_of_mem_offPairs {Lp : GrVertex d V}
    {p : GrVertex (d + 1) V × GrVertex (d + 1) V} (hp : p ∈ offPairs d Lp) :
    (p.1 : Submodule F2 V) ⊓ (p.2 : Submodule F2 V) = (Lp : Submodule F2 V) := by
  obtain ⟨h1, h2, hne⟩ := mem_offPairs.1 hp
  exact (Submodule.eq_of_le_of_finrank_le (le_inf h1 h2)
    (by rw [Lp.2]; exact finrank_inf_le_of_ne hne)).symm

/-- The edges of `Gr(V, d+1)` are partitioned by their meet. -/
theorem edges_eq_biUnion_offPairs :
    (Finset.univ.filter fun p : GrVertex (d + 1) V × GrVertex (d + 1) V =>
        GrVertex.Adjacent p.1 p.2)
      = (Finset.univ : Finset (GrVertex d V)).biUnion (offPairs (V := V) d) := by
  classical
  ext p
  rw [Finset.mem_filter, Finset.mem_biUnion]
  constructor
  · rintro ⟨-, hadj⟩
    have hr : Module.finrank F2 ↥((p.1 : Submodule F2 V) ⊓ (p.2 : Submodule F2 V)) = d := hadj
    refine ⟨⟨_, hr⟩, Finset.mem_univ _, mem_offPairs.2 ⟨inf_le_left, inf_le_right, ?_⟩⟩
    intro hcon
    rw [hcon, inf_idem, p.2.2] at hr
    omega
  · rintro ⟨Lp, -, hp⟩
    refine ⟨Finset.mem_univ _, ?_⟩
    show Module.finrank F2 ↥((p.1 : Submodule F2 V) ⊓ (p.2 : Submodule F2 V)) = d + 1 - 1
    rw [meet_eq_of_mem_offPairs hp, Lp.2]
    omega

theorem offPairs_pairwiseDisjoint :
    ∀ Lp ∈ (Finset.univ : Finset (GrVertex d V)), ∀ Lq ∈ (Finset.univ : Finset (GrVertex d V)),
      Lp ≠ Lq → Disjoint (offPairs (V := V) d Lp) (offPairs (V := V) d Lq) := by
  intro Lp _ Lq _ hne
  rw [Finset.disjoint_left]
  intro p hp hq
  exact hne (GrVertex.ext
    ((meet_eq_of_mem_offPairs hp).symm.trans (meet_eq_of_mem_offPairs hq)))

/-- The agreeing off-diagonal pairs above a fixed `d`-space. -/
def agrPairs (F : Assignment (d + 1) V) (Lp : GrVertex d V) :
    Finset (GrVertex (d + 1) V × GrVertex (d + 1) V) :=
  (offPairs d Lp).filter fun p => agreeOn F (Lp : Submodule F2 V) p.1 p.2 = 1

/-- `agreeOn` takes only the values `0` and `1`. -/
theorem agreeOn_eq_zero_or_one (F : Assignment ell V) (Lp : Submodule F2 V)
    (L₁ L₂ : GrVertex ell V) : agreeOn F Lp L₁ L₂ = 0 ∨ agreeOn F Lp L₁ L₂ = 1 := by
  classical
  unfold agreeOn
  split
  · split
    · exact Or.inr rfl
    · exact Or.inl rfl
  · exact Or.inl rfl

omit [Finite V] [Module.Finite F2 V] in
/-- The diagonal always agrees. -/
theorem agreeOn_self (F : Assignment ell V) {Lp : Submodule F2 V} {L : GrVertex ell V}
    (h : Lp ≤ (L : Submodule F2 V)) : agreeOn F Lp L L = 1 :=
  (agreeOn_eq_one_iff F h h).2 rfl

/-- On an *edge* the DKKMS agreement indicator at the meet is exactly the paper's
`AgreeOnMeet` predicate for the total table. -/
theorem agreeOn_meet_eq_one_iff (F : Assignment ell V) (L₁ L₂ : GrVertex ell V) :
    agreeOn F ((L₁ : Submodule F2 V) ⊓ (L₂ : Submodule F2 V)) L₁ L₂ = 1
      ↔ AgreeOnMeet (PartialAssignment.ofTotal F) L₁ L₂ := by
  rw [agreeOn_eq_one_iff F inf_le_left inf_le_right]
  unfold AgreeOnMeet PartialAssignment.ofTotal
  constructor
  · intro h
    exact ⟨by rw [Option.map_some, Option.map_some, h], by simp⟩
  · rintro ⟨h, -⟩
    rw [Option.map_some, Option.map_some] at h
    exact Option.some_injective _ h

/-- The diagonal of a square, as a `Finset` count. -/
theorem card_diagPairs {α : Type*} [DecidableEq α] (s : Finset α) :
    ((s ×ˢ s).filter fun p => p.1 = p.2).card = s.card := by
  refine Finset.card_nbij' (fun p => p.1) (fun x => (x, x)) ?_ ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at hp
    exact hp.1.1
  · intro x hx
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at hx ⊢
    exact ⟨⟨hx, hx⟩, trivial⟩
  · intro p hp
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at hp
    exact Prod.ext rfl hp.2
  · intro x _
    rfl

/-- A double `avgOn` over a nonempty finite set is the double sum divided by the square of the
size. -/
theorem avgOn_avgOn {α : Type*} [DecidableEq α] (s : Finset α) (f : α → α → ℝ)
    (hs : s.card ≠ 0) :
    Probability.avgOn s (fun x => Probability.avgOn s fun y => f x y)
      = (∑ x ∈ s, ∑ y ∈ s, f x y) / ((s.card : ℝ) * (s.card : ℝ)) := by
  classical
  unfold Probability.avgOn
  rw [dif_neg hs, Finset.sum_congr rfl (fun x _ => dif_neg hs), ← Finset.sum_div, div_div]

/-- The termwise comparison behind the edge-versus-`agr` bound: if `a + z ≤ z²` then
`a/(z² - z) ≤ (a + z)/z²`. -/
theorem agr_ratio_step {a z : ℕ} (ha : a + z ≤ z * z) :
    (a : ℝ) / ((z : ℝ) * z - z) ≤ ((a : ℝ) + z) / ((z : ℝ) * z) := by
  have hz0 : (0 : ℝ) ≤ (z : ℝ) := Nat.cast_nonneg z
  have ha0 : (0 : ℝ) ≤ (a : ℝ) := Nat.cast_nonneg a
  rcases Nat.lt_or_ge z 2 with hz | hz
  · have hzz : z = 0 ∨ z = 1 := by omega
    rcases hzz with rfl | rfl
    · simp
    · have haz : a = 0 := by omega
      subst haz
      norm_num
  · have hz2 : (2 : ℝ) ≤ (z : ℝ) := by exact_mod_cast hz
    have hden1 : (0 : ℝ) < (z : ℝ) * z - z := by nlinarith
    have hden2 : (0 : ℝ) < (z : ℝ) * z := by nlinarith
    rw [div_le_div_iff₀ hden1 hden2]
    have hcast : (a : ℝ) + z ≤ (z : ℝ) * z := by exact_mod_cast ha
    nlinarith [mul_le_mul_of_nonneg_left hcast hz0]

/-- `z ≤ z²` in `ℕ`.  Named locally to avoid shadowing the ordered-semiring `le_mul_self`. -/
theorem nat_le_mul_self (z : ℕ) : z ≤ z * z := by
  rcases Nat.eq_zero_or_pos z with rfl | h
  · omega
  · exact Nat.le_mul_of_pos_left z h

end EdgeVsAgr

/-- The DKKMS agreement probability is nonnegative (also on an empty Grassmannian, where it
is `0`). -/
theorem agr_nonneg (F : Assignment ell V) : 0 ≤ UniqueGames.DKKMS.agr F := by
  classical
  unfold UniqueGames.DKKMS.agr UniqueGames.DKKMS.agrT Probability.avg
  refine div_nonneg (Finset.sum_nonneg fun Lp _ => ?_) (Nat.cast_nonneg _)
  refine Probability.avgOn_nonneg_of_nonneg _ _ fun L₁ _ => ?_
  exact Probability.avgOn_nonneg_of_nonneg _ _ fun L₂ _ => agreeOn_nonneg _ _ _ _

/-- At `ℓ = 0` the agreement test is trivially passed: the only `0`-dimensional subspace is `⊥`. -/
theorem agr_eq_one_of_ell_zero (F : Assignment 0 V) : UniqueGames.DKKMS.agr F = 1 := by
  classical
  have hone : ∀ Lp : GrVertex 0 V, ∀ L ∈ zoom 0 (Lp : Submodule F2 V) (⊤ : Submodule F2 V),
      L = Lp := by
    intro Lp L _
    refine GrVertex.ext ?_
    have h1 : (L : Submodule F2 V) = ⊥ := Submodule.finrank_eq_zero.1 L.2
    have h2 : (Lp : Submodule F2 V) = ⊥ := Submodule.finrank_eq_zero.1 Lp.2
    rw [h1, h2]
  have hz : ∀ Lp : GrVertex 0 V,
      (zoom 0 (Lp : Submodule F2 V) (⊤ : Submodule F2 V)).Nonempty := by
    intro Lp
    exact zoom_nonempty le_top (by rw [Lp.2]) (Nat.zero_le _)
  have hinner : ∀ Lp : GrVertex 0 V,
      Probability.avgOn (zoom 0 (Lp : Submodule F2 V) ⊤) (fun L₁ =>
        Probability.avgOn (zoom 0 (Lp : Submodule F2 V) ⊤) fun L₂ =>
          agreeOn F (Lp : Submodule F2 V) L₁ L₂) = 1 := by
    intro Lp
    refine avgOn_eq_one_of_forall (hz Lp) fun L₁ hL₁ => ?_
    refine avgOn_eq_one_of_forall (hz Lp) fun L₂ hL₂ => ?_
    rw [hone Lp L₁ hL₁, hone Lp L₂ hL₂]
    exact agreeOn_self F (le_refl _)
  have hne : Nonempty (GrVertex 0 V) := ⟨⟨⊥, finrank_bot F2 V⟩⟩
  show UniqueGames.DKKMS.agrT F (0 - 1) = 1
  calc UniqueGames.DKKMS.agrT F (0 - 1)
      = Probability.avg (fun _ : GrVertex 0 V => (1 : ℝ)) := Probability.avg_eq_of_const hinner
    _ = 1 := Probability.avg_const 1

/-- The paper's Grassmann test (uniform over the *edges* of `Gr(V,ℓ)`) is DKKMS's `agr`
(`agr_{ℓ-1}`, which samples `L₁, L₂ ⊇ L'` independently and hence charges the diagonal) minus
its diagonal contribution: on a total table the two sampling schemes agree once `L₁ ≠ L₂`, since
then `L₁ ∩ L₂ = L'` exactly.  The theorem states the resulting inequality: the paper's passing
probability is at most `agr`, so upper bounds on `agr` apply to it. -/
theorem grassmannTestPass_le_agr (F : Assignment ell V) :
    grassmannTestPass (PartialAssignment.ofTotal F) ≤ UniqueGames.DKKMS.agr F := by
  classical
  match ell, F with
  | 0, F =>
      rw [agr_eq_one_of_ell_zero F]
      exact grassmannTestPass_le_one _
  | (d + 1), F =>
  -- the window above a `d`-space has a size `z` that does not depend on the `d`-space
  obtain ⟨z, hz⟩ : ∃ z, ∀ Lp : GrVertex d V,
      (zoom (d + 1) (Lp : Submodule F2 V) (⊤ : Submodule F2 V)).card = z := by
    refine ⟨grCard (Module.finrank F2 (⊤ : Submodule F2 V) - d) 1, fun Lp => ?_⟩
    rw [card_zoom_eq_grCard le_top Lp.2 (Nat.le_succ d), show d + 1 - d = 1 from by omega]
  obtain ⟨G, hG⟩ : ∃ G, Fintype.card (GrVertex d V) = G := ⟨_, rfl⟩
  obtain ⟨a, hadef⟩ : ∃ a : GrVertex d V → ℕ, ∀ Lp, a Lp = (agrPairs F Lp).card :=
    ⟨_, fun _ => rfl⟩
  -- the number of off-diagonal pairs above a `d`-space
  have hoff : ∀ Lp : GrVertex d V, (offPairs d Lp).card = z * z - z := by
    intro Lp
    have hsplit := Finset.card_filter_add_card_filter_not
      (s := (zoom (d + 1) (Lp : Submodule F2 V) ⊤) ×ˢ (zoom (d + 1) (Lp : Submodule F2 V) ⊤))
      (p := fun p => p.1 ≠ p.2)
    have hdiag : ((zoom (d + 1) (Lp : Submodule F2 V) ⊤) ×ˢ
        (zoom (d + 1) (Lp : Submodule F2 V) ⊤)).filter (fun p => ¬ p.1 ≠ p.2)
          = ((zoom (d + 1) (Lp : Submodule F2 V) ⊤) ×ˢ
              (zoom (d + 1) (Lp : Submodule F2 V) ⊤)).filter (fun p => p.1 = p.2) :=
      Finset.filter_congr fun _ _ => not_not
    rw [hdiag, card_diagPairs, Finset.card_product, hz] at hsplit
    rw [offPairs]
    omega
  have hale : ∀ Lp : GrVertex d V, a Lp + z ≤ z * z := by
    intro Lp
    have h1 : a Lp ≤ z * z - z := by
      rw [hadef Lp, ← hoff Lp, agrPairs]
      exact Finset.card_le_card (Finset.filter_subset _ _)
    have h2 : z ≤ z * z := nat_le_mul_self z
    omega
  -- the inner double sum
  have hsum : ∀ Lp : GrVertex d V,
      ∑ L₁ ∈ zoom (d + 1) (Lp : Submodule F2 V) ⊤,
        ∑ L₂ ∈ zoom (d + 1) (Lp : Submodule F2 V) ⊤,
          agreeOn F (Lp : Submodule F2 V) L₁ L₂ = ((a Lp + z : ℕ) : ℝ) := by
    intro Lp
    rw [← Finset.sum_product']
    have hbool : ∀ p ∈ (zoom (d + 1) (Lp : Submodule F2 V) ⊤) ×ˢ
          (zoom (d + 1) (Lp : Submodule F2 V) ⊤),
        agreeOn F (Lp : Submodule F2 V) p.1 p.2
          = if agreeOn F (Lp : Submodule F2 V) p.1 p.2 = 1 then (1 : ℝ) else 0 := by
      intro p _
      rcases agreeOn_eq_zero_or_one F (Lp : Submodule F2 V) p.1 p.2 with h | h <;>
        rw [h] <;> norm_num
    rw [Finset.sum_congr rfl hbool, Finset.sum_boole]
    congr 1
    have hsplit := Finset.card_filter_add_card_filter_not
      (s := ((zoom (d + 1) (Lp : Submodule F2 V) ⊤) ×ˢ
        (zoom (d + 1) (Lp : Submodule F2 V) ⊤)).filter
          fun p => agreeOn F (Lp : Submodule F2 V) p.1 p.2 = 1)
      (p := fun p => p.1 ≠ p.2)
    rw [Finset.filter_filter, Finset.filter_filter] at hsplit
    have h1 : (((zoom (d + 1) (Lp : Submodule F2 V) ⊤) ×ˢ
        (zoom (d + 1) (Lp : Submodule F2 V) ⊤)).filter
          fun p => agreeOn F (Lp : Submodule F2 V) p.1 p.2 = 1 ∧ p.1 ≠ p.2)
          = agrPairs F Lp := by
      rw [agrPairs, offPairs, Finset.filter_filter]
      exact Finset.filter_congr fun _ _ => and_comm
    have h2 : (((zoom (d + 1) (Lp : Submodule F2 V) ⊤) ×ˢ
        (zoom (d + 1) (Lp : Submodule F2 V) ⊤)).filter
          fun p => agreeOn F (Lp : Submodule F2 V) p.1 p.2 = 1 ∧ ¬ p.1 ≠ p.2)
          = ((zoom (d + 1) (Lp : Submodule F2 V) ⊤) ×ˢ
              (zoom (d + 1) (Lp : Submodule F2 V) ⊤)).filter fun p => p.1 = p.2 := by
      refine Finset.filter_congr fun p hp => ?_
      rw [Finset.mem_product] at hp
      constructor
      · rintro ⟨-, h⟩
        exact not_not.1 h
      · intro h
        have hle : (Lp : Submodule F2 V) ≤ (p.1 : Submodule F2 V) := mem_zoom_top.1 hp.1
        refine ⟨?_, by simp [h]⟩
        rw [← h]
        exact agreeOn_self F hle
    rw [h1, h2, card_diagPairs, hz] at hsplit
    rw [hadef Lp]
    omega
  -- the edge count and the agreeing-edge count
  have hdisj := offPairs_pairwiseDisjoint (V := V) (d := d)
  have hedges : Fintype.card (GrEdge V (d + 1)) = G * (z * z - z) := by
    have h1 : Fintype.card (GrEdge V (d + 1))
        = (Finset.univ.filter fun p : GrVertex (d + 1) V × GrVertex (d + 1) V =>
            GrVertex.Adjacent p.1 p.2).card := by
      rw [card_filter_eq_natCard, ← Nat.card_eq_fintype_card]
      rfl
    rw [h1, edges_eq_biUnion_offPairs, Finset.card_biUnion hdisj,
      Finset.sum_congr rfl (fun Lp _ => hoff Lp), Finset.sum_const, smul_eq_mul,
      Finset.card_univ, hG]
  have hagree : (Finset.univ.filter fun ed : GrEdge V (d + 1) =>
        AgreeOnMeet (PartialAssignment.ofTotal F) ed.fst ed.snd).card = ∑ Lp, a Lp := by
    have h1 : (Finset.univ.filter fun ed : GrEdge V (d + 1) =>
          AgreeOnMeet (PartialAssignment.ofTotal F) ed.fst ed.snd).card
        = (Finset.univ.filter fun p : GrVertex (d + 1) V × GrVertex (d + 1) V =>
            GrVertex.Adjacent p.1 p.2 ∧
              AgreeOnMeet (PartialAssignment.ofTotal F) p.1 p.2).card := by
      rw [card_filter_eq_natCard, card_filter_eq_natCard]
      exact Nat.card_congr ⟨fun x => ⟨x.1.1, x.1.2, x.2⟩, fun y => ⟨⟨y.1, y.2.1⟩, y.2.2⟩,
        fun _ => rfl, fun _ => rfl⟩
    have h2 : (Finset.univ.filter fun p : GrVertex (d + 1) V × GrVertex (d + 1) V =>
          GrVertex.Adjacent p.1 p.2 ∧
            AgreeOnMeet (PartialAssignment.ofTotal F) p.1 p.2)
        = (Finset.univ : Finset (GrVertex d V)).biUnion
            fun Lp => (offPairs d Lp).filter fun p =>
              AgreeOnMeet (PartialAssignment.ofTotal F) p.1 p.2 := by
      rw [← Finset.filter_biUnion, ← edges_eq_biUnion_offPairs, Finset.filter_filter]
    have h3 : ∀ Lp : GrVertex d V,
        ((offPairs d Lp).filter fun p =>
          AgreeOnMeet (PartialAssignment.ofTotal F) p.1 p.2) = agrPairs F Lp := by
      intro Lp
      rw [agrPairs]
      refine Finset.filter_congr fun p hp => ?_
      rw [← agreeOn_meet_eq_one_iff F p.1 p.2, meet_eq_of_mem_offPairs hp]
    rw [h1, h2, Finset.card_biUnion (fun x hx y hy hxy =>
      Finset.disjoint_filter_filter (hdisj x hx y hy hxy))]
    exact Finset.sum_congr rfl fun Lp _ => by rw [h3 Lp, hadef Lp]
  -- assemble the two sides
  have hzz : z ≤ z * z := nat_le_mul_self z
  have hlhs : grassmannTestPass (PartialAssignment.ofTotal F)
      = ((∑ Lp, a Lp : ℕ) : ℝ) / ((G : ℝ) * ((z : ℝ) * z - z)) := by
    rw [grassmannTestPass, unifProb_eq_card_div, hagree, hedges]
    congr 1
    push_cast [Nat.cast_sub hzz]
    ring
  have hrhs : UniqueGames.DKKMS.agr F
      = (∑ Lp : GrVertex d V, ((a Lp + z : ℕ) : ℝ) / ((z : ℝ) * (z : ℝ))) / (G : ℝ) := by
    show UniqueGames.DKKMS.agrT F d = _
    rw [UniqueGames.DKKMS.agrT]
    unfold Probability.avg
    rw [hG]
    congr 1
    refine Finset.sum_congr rfl fun Lp _ => ?_
    rcases Nat.eq_zero_or_pos z with hz0 | hz0
    · have hcard : (zoom (d + 1) (Lp : Submodule F2 V) ⊤).card = 0 := by rw [hz Lp, hz0]
      have h0 : Probability.avgOn (zoom (d + 1) (Lp : Submodule F2 V) ⊤) (fun L₁ =>
          Probability.avgOn (zoom (d + 1) (Lp : Submodule F2 V) ⊤) fun L₂ =>
            agreeOn F (Lp : Submodule F2 V) L₁ L₂) = 0 := by
        unfold Probability.avgOn
        rw [dif_pos hcard]
      rw [h0, hz0]
      simp
    · have hcard : (zoom (d + 1) (Lp : Submodule F2 V) ⊤).card ≠ 0 := by rw [hz Lp]; omega
      rw [avgOn_avgOn _ _ hcard, hsum Lp, hz Lp]
  rw [hlhs, hrhs]
  have hEq : ((∑ Lp, a Lp : ℕ) : ℝ) / ((G : ℝ) * ((z : ℝ) * z - z))
      = (∑ Lp : GrVertex d V, ((a Lp : ℝ) / ((z : ℝ) * z - z))) / (G : ℝ) := by
    rw [← Finset.sum_div, div_div]
    push_cast
    rw [mul_comm]
  rw [hEq]
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun Lp _ => ?_) (Nat.cast_nonneg G)
  have hstep := agr_ratio_step (hale Lp)
  push_cast at hstep ⊢
  exact hstep

end

end Hardness.FourToOne
