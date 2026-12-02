import PCP.Dinur.Spectral.MixingLemma
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Field.ZMod

/-!
# Tanner codes from spectral expanders (Sipser–Spielman, *Expander Codes*, §VI)

This file formalizes the explicit Tanner-graph construction of Sipser–Spielman,
*Expander Codes* (IEEE Trans. Inform. Theory 42(6), 1710–1722, 1996), Section VI /
Lemma 15: given a `D`-regular graph `G = (V,E)` with normalized second-eigenvalue
bound `θ < 1`, and a fixed local linear code `S ≤ 𝔽₂^D` with `dim S ≥ r·D` and
minimum distance `≥ δ·D` (`r > 1/2`, `δ > θ`), the Tanner code

`C(G,S) = {x : E → 𝔽₂ : (x_e)_{e ∋ v} ∈ S for every v ∈ V}`

has (item 1) a sparse (`O(N)`-nonzero-entry, `N = |E|`) parity-check matrix, (item 2) constant
rate `≥ 2r-1`, and (item 3) constant relative distance `≥ ((δ-θ)/(1-θ))²`.

This file works with a single fixed graph `G` and code `S`. The family over all block lengths
`N` required by `SparseParityCheckCodeFamily` (Dinur–Reingold's Lemma 2.1) is assembled in
`PCP.DinurReingold.Codes.Assembly`, which supplies the expander family with a small enough `θ`
and the local code `S`.

## Graph model

We do **not** use `PCP.Dinur.ConstraintGraph` directly as the top-level
representation: it represents edges as a `Multiset (ConstraintEdge V S)`,
which has no canonical index type, whereas the Tanner code needs to put one
`ZMod 2` code symbol on *each* edge, indexed by a `Fintype` `E` (so
`x : E → ZMod 2` typechecks as a word of length `N = Fintype.card E`). Instead
`RegularGraph V E D` below bundles `E` directly with an *ordered* incidence
equivalence `Fin D ≃ {e // incident to v}` at each vertex (needed to state the
local constraint `(x_e)_{e ∋ v} ∈ S` as an element of `Fin D → ZMod 2` in a fixed
coordinate order, as `PCP.RobustLTC.OrderedBipartiteGraph` does for Ben-Sasson–Sudan's robust
locally testable codes).

For the spectral input, `RegularGraph.toConstraintGraph` converts to a
`PCP.Dinur.ConstraintGraph V Unit` (trivial alphabet, since Tanner codes do not
need per-edge constraint relations), so that the spectral and mixing-lemma results of
`PCP.Dinur.Spectral.MixingLemma` apply. `edgeCountBetween_eq_filter_card` transports the
mixing bound from the `Multiset`-indexed `ConstraintGraph` side to the `Fintype`-indexed `E`
side.
-/

namespace PCP.DinurReingold
section
namespace TannerCode

open scoped BigOperators Matrix
open Finset

noncomputable section

variable {V E : Type*}

/-! ## The graph model -/

/-- A `D`-regular graph presented with an edge index type `E`: each edge
`e : E` has two endpoint vertices `fst e, snd e`, and for every vertex `v` an
*ordered* enumeration `incident v : Fin D ≃ {e // e touches v}` of its `D`
incident edges (bijective, so `D`-regularity is built in exactly, not just
bounded). This ordering is what lets the local Tanner constraint at `v` be
stated as membership of `(fun i => x (incident v i))` in the fixed-length code
`S ≤ Fin D → ZMod 2`. -/
structure RegularGraph (V E : Type*) [Fintype V] [Fintype E] [DecidableEq V]
    [DecidableEq E] (D : ℕ) where
  /-- The first endpoint of an edge. -/
  fst : E → V
  /-- The second endpoint of an edge. -/
  snd : E → V
  /-- No self-loops: an edge's two endpoints are distinct. -/
  fst_ne_snd : ∀ e, fst e ≠ snd e
  /-- The ordered incidence enumeration at each vertex. -/
  incident : ∀ v : V, Fin D ≃ {e // fst e = v ∨ snd e = v}

variable [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] {D : ℕ}

/-! ### Conversion to `PCP.Dinur.ConstraintGraph`

`RegularGraph` is converted to a `PCP.Dinur.ConstraintGraph V Unit` (trivial
alphabet) in order to use its spectral/mixing-lemma results
(`PCP.Dinur.Spectral.MixingLemma`). `edgeCountBetween_eq_filter_card`
is the counting identity that transports facts between the two sides. -/

/-- A counting identity relating `Multiset.count`-based `ConstraintGraph` bookkeeping to
`Finset.filter`-based counting over an edge index type: summing the count of pairs `(a, b)` over
all `b` in a `Fintype` recovers the cardinality of the sub-multiset with first coordinate `a`. -/
theorem sum_count_fst_eq_card_filter {α β : Type*} [Fintype β] [DecidableEq β]
    [DecidableEq α] (M : Multiset (α × β)) (a : α) :
    ∑ b : β, M.count (a, b) = (M.filter (fun p => p.1 = a)).card := by
  classical
  have key : ∀ b : β, M.count (a, b) = ((M.filter (fun p => p.1 = a)).map Prod.snd).count b := by
    intro b
    rw [Multiset.count_map]
    have heq2 : (M.filter (fun p : α × β => p.1 = a)).filter (fun a_1 => b = a_1.2) =
        M.filter (fun p => p = (a, b)) := by
      rw [Multiset.filter_filter]
      apply Multiset.filter_congr
      intro p _
      obtain ⟨p1, p2⟩ := p
      simp [Prod.ext_iff]
      tauto
    rw [heq2, Multiset.count_eq_card_filter_eq]
    apply congrArg
    apply Multiset.filter_congr
    intro x _
    exact eq_comm
  simp_rw [key]
  rw [← PCP.Dinur.ConstraintGraph.card_eq_sum_count_univ, Multiset.card_map]

/-- The symmetric counterpart of `sum_count_fst_eq_card_filter`, summing over the
first coordinate instead. -/
theorem sum_count_snd_eq_card_filter {α β : Type*} [Fintype α] [DecidableEq β]
    [DecidableEq α] (M : Multiset (α × β)) (b : β) :
    ∑ a : α, M.count (a, b) = (M.filter (fun p => p.2 = b)).card := by
  classical
  have key : ∀ a : α, M.count (a, b) = ((M.filter (fun p => p.2 = b)).map Prod.fst).count a := by
    intro a
    rw [Multiset.count_map]
    have heq2 : (M.filter (fun p : α × β => p.2 = b)).filter (fun a_1 => a = a_1.1) =
        M.filter (fun p => p = (a, b)) := by
      rw [Multiset.filter_filter]
      apply Multiset.filter_congr
      intro p _
      obtain ⟨p1, p2⟩ := p
      simp [Prod.ext_iff]
      tauto
    rw [heq2, Multiset.count_eq_card_filter_eq]
    apply congrArg
    apply Multiset.filter_congr
    intro x _
    exact eq_comm
  simp_rw [key]
  rw [← PCP.Dinur.ConstraintGraph.card_eq_sum_count_univ, Multiset.card_map]

namespace RegularGraph

/-- The `ConstraintGraph V Unit` (trivial alphabet) obtained by forgetting the
ordered-incidence bookkeeping of `RegularGraph` and keeping only the raw
endpoint pairs, one labelled edge per `e : E`. -/
def toConstraintGraph (G : RegularGraph V E D) : PCP.Dinur.ConstraintGraph V Unit :=
  ⟨(Finset.univ : Finset E).val.map (fun e => ⟨G.fst e, G.snd e, Finset.univ⟩)⟩

theorem underlyingMultiset_toConstraintGraph (G : RegularGraph V E D) :
    PCP.Dinur.ConstraintGraph.underlyingMultiset G.toConstraintGraph =
      (Finset.univ : Finset E).val.map (fun e => (G.fst e, G.snd e)) := by
  unfold PCP.Dinur.ConstraintGraph.underlyingMultiset toConstraintGraph
  rw [Multiset.map_map]
  rfl

/-- The `ConstraintGraph`-side directed edge count between `X Y : Finset V` equals the
`Finset.filter`-based count over the edge index type `E`. -/
theorem edgeCountBetween_eq_filter_card (G : RegularGraph V E D) (X Y : Finset V) :
    G.toConstraintGraph.edgeCountBetween X Y =
      (Finset.univ.filter (fun e : E => G.fst e ∈ X ∧ G.snd e ∈ Y)).card := by
  classical
  unfold PCP.Dinur.ConstraintGraph.edgeCountBetween
  rw [underlyingMultiset_toConstraintGraph, Multiset.filter_map, Multiset.card_map,
    ← Finset.filter_val]
  rfl

/-- The `D`-element incident-set identity, as a plain `Finset.filter` cardinality
(the Finset-side shadow of `incident v`'s bijectivity). -/
theorem card_filter_incident_eq (G : RegularGraph V E D) (v : V) :
    (Finset.univ.filter (fun e : E => G.fst e = v ∨ G.snd e = v)).card = D := by
  classical
  have himg : (Finset.univ.filter (fun e : E => G.fst e = v ∨ G.snd e = v)) =
      (Finset.univ : Finset {e : E // G.fst e = v ∨ G.snd e = v}).image Subtype.val := by
    ext e
    simp
  rw [himg, Finset.card_image_of_injective _ Subtype.val_injective, Finset.card_univ,
    ← Fintype.card_congr (G.incident v), Fintype.card_fin]

/-- The two "fibers" of `E` over a vertex `v` (edges with `fst e = v`, edges
with `snd e = v`) are disjoint (no self-loops, `fst_ne_snd`) and their union is
exactly the `D`-element incident set (`incident v`). -/
theorem card_filter_fst_add_card_filter_snd (G : RegularGraph V E D) (v : V) :
    (Finset.univ.filter (fun e : E => G.fst e = v)).card +
      (Finset.univ.filter (fun e : E => G.snd e = v)).card = D := by
  classical
  have hdisj : Disjoint (Finset.univ.filter (fun e : E => G.fst e = v))
      (Finset.univ.filter (fun e : E => G.snd e = v)) := by
    rw [Finset.disjoint_filter]
    intro e _ he1 he2
    exact G.fst_ne_snd e (he1.trans he2.symm)
  rw [← Finset.card_union_of_disjoint hdisj, ← Finset.filter_or,
    card_filter_incident_eq G v]

/-- `toConstraintGraph` is `D`-regular: each vertex's adjacency-degree sum
(the `ConstraintGraph.adjCount` row-sum) equals `D`, matching the size of the
ordered incidence equivalence. Since `fst_ne_snd` forbids self-loops, the
`adjCount` self-loop double-counting convention never triggers here. -/
theorem isRegularWithLoops (G : RegularGraph V E D) :
    G.toConstraintGraph.IsRegularWithLoops D := by
  classical
  intro v
  show ∑ j : V, G.toConstraintGraph.adjCount v j = D
  have hadj : ∀ j : V, G.toConstraintGraph.adjCount v j =
      Multiset.count (v, j) (PCP.Dinur.ConstraintGraph.underlyingMultiset G.toConstraintGraph) +
      Multiset.count (j, v) (PCP.Dinur.ConstraintGraph.underlyingMultiset G.toConstraintGraph) :=
    fun _ => rfl
  simp_rw [hadj]
  rw [Finset.sum_add_distrib]
  have h1 : ∑ j : V, Multiset.count (v, j)
      (PCP.Dinur.ConstraintGraph.underlyingMultiset G.toConstraintGraph) =
      (Finset.univ.filter (fun e : E => G.fst e = v)).card := by
    rw [underlyingMultiset_toConstraintGraph, sum_count_fst_eq_card_filter,
      Multiset.filter_map, Multiset.card_map, ← Finset.filter_val]
    rfl
  have h2 : ∑ j : V, Multiset.count (j, v)
      (PCP.Dinur.ConstraintGraph.underlyingMultiset G.toConstraintGraph) =
      (Finset.univ.filter (fun e : E => G.snd e = v)).card := by
    rw [underlyingMultiset_toConstraintGraph, sum_count_snd_eq_card_filter,
      Multiset.filter_map, Multiset.card_map, ← Finset.filter_val]
    rfl
  rw [h1, h2, card_filter_fst_add_card_filter_snd]

/-- **Handshake identity**: `|V| · D = 2|E|`, i.e. `N := |E| = D|V|/2`. -/
theorem card_mul_eq_two_mul_card (G : RegularGraph V E D) :
    Fintype.card V * D = 2 * Fintype.card E := by
  classical
  have hfst : ∑ v : V, (Finset.univ.filter (fun e : E => G.fst e = v)).card =
      Fintype.card E := by
    rw [← Finset.card_univ (α := E)]
    exact (Finset.card_eq_sum_card_fiberwise (fun e _ => Finset.mem_univ (G.fst e))).symm
  have hsnd : ∑ v : V, (Finset.univ.filter (fun e : E => G.snd e = v)).card =
      Fintype.card E := by
    rw [← Finset.card_univ (α := E)]
    exact (Finset.card_eq_sum_card_fiberwise (fun e _ => Finset.mem_univ (G.snd e))).symm
  have hsum : ∑ v : V, D = Fintype.card V * D := by
    rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
  calc Fintype.card V * D = ∑ v : V, D := hsum.symm
    _ = ∑ v : V, ((Finset.univ.filter (fun e : E => G.fst e = v)).card +
        (Finset.univ.filter (fun e : E => G.snd e = v)).card) := by
      apply Finset.sum_congr rfl
      intro v _
      exact (card_filter_fst_add_card_filter_snd G v).symm
    _ = (∑ v : V, (Finset.univ.filter (fun e : E => G.fst e = v)).card) +
        (∑ v : V, (Finset.univ.filter (fun e : E => G.snd e = v)).card) :=
      Finset.sum_add_distrib
    _ = 2 * Fintype.card E := by rw [hfst, hsnd]; ring

end RegularGraph

/-! ## The Tanner code -/

/-- `ZMod 2` is a field; needed for the linear-algebra development below. -/
local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

variable (G : RegularGraph V E D) (S : Submodule (ZMod 2) (Fin D → ZMod 2))

/-- The local restriction linear map at vertex `v`: reads off the word's values
on the `D` edges incident to `v`, in the fixed order given by `incident v`. -/
def localRestrictLM (v : V) : (E → ZMod 2) →ₗ[ZMod 2] (Fin D → ZMod 2) where
  toFun x i := x (G.incident v i).1
  map_add' _ _ := by funext i; simp
  map_smul' _ _ := by funext i; simp

@[simp] theorem localRestrictLM_apply (v : V) (x : E → ZMod 2) (i : Fin D) :
    localRestrictLM G v x i = x (G.incident v i).1 := rfl

/-- **The Tanner code** `C(G,S) = {x : E → 𝔽₂ : (x_e)_{e ∋ v} ∈ S for every v ∈ V}`
(Sipser–Spielman §VI): the local view of `x` at every vertex, read off through
`localRestrictLM`, must lie in the fixed local code `S`. -/
def tannerCode : Submodule (ZMod 2) (E → ZMod 2) :=
  ⨅ v : V, S.comap (localRestrictLM G v)

theorem mem_tannerCode {x : E → ZMod 2} :
    x ∈ tannerCode G S ↔ ∀ v : V, localRestrictLM G v x ∈ S := by
  simp [tannerCode, Submodule.mem_iInf, Submodule.mem_comap]

/-- The Tanner code, as an infimum over a `Finset`, for `Finset`-induction purposes
(`finrank_finset_inf_ge` below). -/
theorem tannerCode_eq_finsetInf :
    tannerCode G S = Finset.univ.inf (fun v => S.comap (localRestrictLM G v)) := by
  unfold tannerCode
  rw [Finset.inf_eq_iInf]
  simp

/-! ## Item 2: constant rate (pure rank-counting, no spectral input needed)

Codimension is subadditive under intersection: the codimension of `comap f S`
(for any linear map `f`) is at most the codimension of `S`, and the
codimension of a finite intersection of submodules is at most the sum of their
codimensions. Both facts are generic finite-dimensional linear algebra. -/

/-- For any linear map `f : W →ₗ U` and submodule `S ≤ U`, the codimension of
`S.comap f` in `W` is at most the codimension of `S` in `U`: the map
`W ⧸ (S.comap f) → U ⧸ S` induced by `f` (via `S.mkQ.comp f`, whose kernel is
exactly `S.comap f`) is injective, so rank-nullity gives the bound. -/
theorem finrank_comap_ge {K : Type*} [Field K] {W U : Type*} [AddCommGroup W] [Module K W]
    [AddCommGroup U] [Module K U] [FiniteDimensional K W] [FiniteDimensional K U]
    (f : W →ₗ[K] U) (T : Submodule K U) :
    Module.finrank K W ≤
      Module.finrank K (T.comap f) + (Module.finrank K U - Module.finrank K T) := by
  set φ : W →ₗ[K] U ⧸ T := T.mkQ.comp f with hφ
  have hker : LinearMap.ker φ = T.comap f := by
    rw [hφ, LinearMap.ker_comp, Submodule.ker_mkQ]
  have hrn := LinearMap.finrank_range_add_finrank_ker φ
  rw [hker] at hrn
  have hrange_le : Module.finrank K (LinearMap.range φ) ≤ Module.finrank K (U ⧸ T) :=
    Submodule.finrank_le _
  have hquot : Module.finrank K (U ⧸ T) = Module.finrank K U - Module.finrank K T := by
    have := Submodule.finrank_quotient_add_finrank T
    omega
  omega

/-- Finite-intersection codimension bound: if every `f v` has codimension at
most `k` in `W` (`N ≤ finrank (f v) + k` where `N = finrank W`), then the
`s`-indexed intersection `s.inf f` has codimension at most `s.card * k`. Proved
by `Finset` induction, combining the single-submodule bound with the Grassmann
identity `finrank (A ⊔ B) + finrank (A ⊓ B) = finrank A + finrank B` at each step. -/
theorem finrank_finset_inf_ge {K : Type*} [Field K] {W Ix : Type*} [AddCommGroup W] [Module K W]
    [FiniteDimensional K W] (f : Ix → Submodule K W) (N k : ℕ)
    (hN : Module.finrank K W = N) (hbound : ∀ v, N ≤ Module.finrank K (f v) + k) :
    ∀ s : Finset Ix, N ≤ Module.finrank K (s.inf f : Submodule K W) + s.card * k := by
  classical
  intro s
  induction s using Finset.induction with
  | empty =>
    rw [Finset.inf_empty]
    simp [finrank_top, hN]
  | insert v s hvs ih =>
    rw [Finset.inf_insert, Finset.card_insert_of_notMem hvs]
    have hgrass : Module.finrank K (f v) + Module.finrank K (s.inf f : Submodule K W) ≤
        Module.finrank K W + Module.finrank K ((f v ⊓ s.inf f : Submodule K W)) := by
      have hg := Submodule.finrank_sup_add_finrank_inf_eq (f v) (s.inf f : Submodule K W)
      have hsup : Module.finrank K ((f v ⊔ s.inf f : Submodule K W)) ≤ Module.finrank K W :=
        Submodule.finrank_le _
      omega
    have hb := hbound v
    rw [hN] at hgrass
    have hring : (s.card + 1) * k = s.card * k + k := by ring
    omega

/-- **Item 2** (rate, raw form): `|E| ≤ dim C(G,S) + |V| · (D - dim S)`, i.e. the
codimension of the Tanner code is at most `|V|` copies of `S`'s own local
codimension `D - dim S`. Pure rank-counting; no spectral hypothesis on `G`
is needed. -/
theorem finrank_tannerCode_ge :
    Fintype.card E ≤
      Module.finrank (ZMod 2) (tannerCode G S) +
        Fintype.card V * (D - Module.finrank (ZMod 2) S) := by
  have hUD : Module.finrank (ZMod 2) (Fin D → ZMod 2) = D := by
    simp
  have hbound : ∀ v : V, Fintype.card E ≤
      Module.finrank (ZMod 2) (S.comap (localRestrictLM G v)) +
        (D - Module.finrank (ZMod 2) S) := by
    intro v
    have h := finrank_comap_ge (localRestrictLM G v) S
    have hW : Module.finrank (ZMod 2) (E → ZMod 2) = Fintype.card E := by simp
    rw [hW, hUD] at h
    exact h
  have hfin := finrank_finset_inf_ge (fun v => S.comap (localRestrictLM G v))
    (Fintype.card E) (D - Module.finrank (ZMod 2) S)
    (by simp) hbound Finset.univ
  rw [Finset.card_univ] at hfin
  rw [← tannerCode_eq_finsetInf] at hfin
  exact hfin

/-! ## Item 1: sparse parity-check matrix

Existence of a parity-check matrix for `S` itself (a finite-dimensional linear
code) is ordinary linear algebra: `S` is the kernel of the linear map obtained
by composing the quotient map `S.mkQ` with a basis-induced isomorphism of the
quotient onto `Fin (D - dim S) → ZMod 2`. Placing one copy of this local matrix
at every vertex, restricted to that vertex's `D` incident-edge columns, gives
the global parity-check matrix; each row still touches only `D` columns, so the
total nonzero count is `O(|V|) = O(N)` (`D` a constant). -/

/-- **Existence of a local parity-check matrix for `S`**: `S` is exactly the
kernel of some `(D - dim S) × D` matrix over `ZMod 2`. Pure linear algebra
(a basis of the quotient `(Fin D → ZMod 2) ⧸ S`, composed with the quotient
map), no expander/graph input. -/
theorem exists_localParityCheck :
    ∃ H : Matrix (Fin (D - Module.finrank (ZMod 2) S)) (Fin D) (ZMod 2),
      LinearMap.ker (Matrix.mulVecLin H) = S := by
  classical
  set Q := (Fin D → ZMod 2) ⧸ S with hQ
  have hSk : Module.finrank (ZMod 2) Q + Module.finrank (ZMod 2) S =
      Module.finrank (ZMod 2) (Fin D → ZMod 2) := Submodule.finrank_quotient_add_finrank S
  have hD : Module.finrank (ZMod 2) (Fin D → ZMod 2) = D := by simp
  have hkQ : Module.finrank (ZMod 2) Q = D - Module.finrank (ZMod 2) S := by omega
  set b := Module.finBasisOfFinrankEq (ZMod 2) Q hkQ with hb
  set φ : (Fin D → ZMod 2) →ₗ[ZMod 2] (Fin (D - Module.finrank (ZMod 2) S) → ZMod 2) :=
    b.equivFun.toLinearMap.comp S.mkQ with hφ
  refine ⟨LinearMap.toMatrix' φ, ?_⟩
  have hmv : Matrix.mulVecLin (LinearMap.toMatrix' φ) = φ :=
    LinearMap.ext (fun v => LinearMap.toMatrix'_mulVec φ v)
  have hker : LinearMap.ker φ = S := by
    rw [hφ, LinearMap.ker_comp]
    have hbij : LinearMap.ker (b.equivFun.toLinearMap) = ⊥ := LinearEquiv.ker b.equivFun
    rw [hbij]
    exact Submodule.ker_mkQ (p := S)
  rw [hmv, hker]

/-- The reindexing identity underlying the global parity-check matrix's row
structure: a sum over all of `E`, of a value that is `0` off the `D`-element
incident set of `v` and given by `f` (reindexed through `incident v`) on it,
collapses to a plain sum over `Fin D`. -/
theorem sum_dite_incident_eq_sum_fin {M : Type*} [AddCommMonoid M] (G : RegularGraph V E D)
    (v : V) (f : {e // G.fst e = v ∨ G.snd e = v} → M) :
    ∑ e : E, (if h : G.fst e = v ∨ G.snd e = v then f ⟨e, h⟩ else 0) =
      ∑ i : Fin D, f (G.incident v i) := by
  classical
  rw [Equiv.sum_comp (G.incident v) f, Finset.sum_dite]
  simp only [Finset.sum_const_zero, add_zero]
  refine Fintype.sum_equiv (Equiv.subtypeEquivRight (fun x => by simp)) _ f (fun x => ?_)
  rw [Equiv.subtypeEquivRight_apply]

/-- **The global parity-check matrix**: at row `(v, j)` and column `e`, the
entry is the local matrix's `(j, ·)` entry at `e`'s position among `v`'s
incident edges if `e` touches `v`, and `0` otherwise. Each row has nonzero
entries only among the `D` columns incident to `v`. -/
def globalParityCheck (G : RegularGraph V E D) {k : ℕ} (H : Matrix (Fin k) (Fin D) (ZMod 2)) :
    Matrix (V × Fin k) E (ZMod 2) :=
  fun p e => if h : G.fst e = p.1 ∨ G.snd e = p.1 then H p.2 ((G.incident p.1).symm ⟨e, h⟩) else 0

/-- The `(v,j)`-row of `globalParityCheck` applied to `x` recovers the local
matrix `H` applied to `x`'s local restriction at `v`. -/
theorem globalParityCheck_mulVec {k : ℕ} (H : Matrix (Fin k) (Fin D) (ZMod 2))
    (x : E → ZMod 2) (v : V) (j : Fin k) :
    (globalParityCheck G H).mulVec x (v, j) = H.mulVec (localRestrictLM G v x) j := by
  classical
  unfold Matrix.mulVec globalParityCheck localRestrictLM
  simp only [dotProduct, LinearMap.coe_mk, AddHom.coe_mk]
  rw [show (∑ e : E, (if h : G.fst e = v ∨ G.snd e = v then
        H j ((G.incident v).symm ⟨e, h⟩) else 0) * x e) =
      ∑ e : E, (if h : G.fst e = v ∨ G.snd e = v then
        H j ((G.incident v).symm ⟨e, h⟩) * x e else 0) from
    Finset.sum_congr rfl (fun e _ => by split <;> simp)]
  rw [sum_dite_incident_eq_sum_fin G v (fun e => H j ((G.incident v).symm e) * x e.1)]
  simp

/-- **Item 1** (sparse parity-check matrix): `globalParityCheck` has exactly
`C(G,S)` as its kernel, so it is a parity-check matrix for the Tanner code. Its number of
nonzero entries is `O(N)` (bounded by `D` times the number of rows `|V| · (D - dim S)`, since
every row is supported on the `D` edges incident to its vertex; see
`card_nonzero_globalParityCheck_le`). -/
theorem tannerCode_eq_ker_globalParityCheck {k : ℕ} (H : Matrix (Fin k) (Fin D) (ZMod 2))
    (hH : LinearMap.ker (Matrix.mulVecLin H) = S) :
    tannerCode G S = LinearMap.ker (Matrix.mulVecLin (globalParityCheck G H)) := by
  ext x
  rw [mem_tannerCode, LinearMap.mem_ker]
  constructor
  · intro hx
    funext p
    obtain ⟨v, j⟩ := p
    show (globalParityCheck G H).mulVec x (v, j) = 0
    rw [globalParityCheck_mulVec]
    have hmem : localRestrictLM G v x ∈ LinearMap.ker (Matrix.mulVecLin H) := hH ▸ hx v
    have hzero : Matrix.mulVecLin H (localRestrictLM G v x) = 0 := hmem
    exact congrFun hzero j
  · intro hx v
    rw [← hH, LinearMap.mem_ker]
    funext j
    have hj : (Matrix.mulVecLin (globalParityCheck G H)) x (v, j) = 0 := by
      rw [hx]; rfl
    show Matrix.mulVecLin H (localRestrictLM G v x) j = 0
    rw [show (Matrix.mulVecLin H (localRestrictLM G v x) j) =
        H.mulVec (localRestrictLM G v x) j from rfl, ← globalParityCheck_mulVec]
    exact hj

/-- **Fubini for `Finset.filter` on a product type**: the cardinality of a
filtered product `A × B` splits as a sum of per-first-coordinate row counts. -/
theorem card_filter_prod_eq_sum_fiber {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A]
    [DecidableEq B] (P : A × B → Prop) [DecidablePred P] :
    (Finset.univ.filter P).card = ∑ j : A, (Finset.univ.filter fun ℓ : B => P (j, ℓ)).card := by
  simp_rw [Finset.card_filter]
  rw [Fintype.sum_prod_type]

/-- **Item 1**, the sparsity bound itself: `globalParityCheck` has at most
`D * (numChecks)` nonzero entries, where `numChecks = |V| * k`; each row (fixed
`(v,j)`) is nonzero only at the `≤ D` columns incident to `v`. -/
theorem card_nonzero_globalParityCheck_le {k : ℕ} (H : Matrix (Fin k) (Fin D) (ZMod 2)) :
    (Finset.univ.filter fun p : (V × Fin k) × E =>
      globalParityCheck G H p.1 p.2 ≠ 0).card ≤ D * (Fintype.card V * k) := by
  classical
  have hrow : ∀ p : V × Fin k, (Finset.univ.filter fun e : E =>
      globalParityCheck G H p e ≠ 0).card ≤ D := by
    intro p
    have hsub : (Finset.univ.filter fun e : E => globalParityCheck G H p e ≠ 0) ⊆
        Finset.univ.filter (fun e : E => G.fst e = p.1 ∨ G.snd e = p.1) := by
      intro e he
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
      by_contra hcon
      apply he
      unfold globalParityCheck
      rw [dite_eq_right hcon]
    calc (Finset.univ.filter fun e : E => globalParityCheck G H p e ≠ 0).card
        ≤ (Finset.univ.filter (fun e : E => G.fst e = p.1 ∨ G.snd e = p.1)).card :=
          Finset.card_le_card hsub
      _ = D := RegularGraph.card_filter_incident_eq G p.1
  calc (Finset.univ.filter fun p : (V × Fin k) × E => globalParityCheck G H p.1 p.2 ≠ 0).card
      = ∑ p : V × Fin k, (Finset.univ.filter fun e : E =>
          globalParityCheck G H p e ≠ 0).card :=
        card_filter_prod_eq_sum_fiber (fun p : (V × Fin k) × E => globalParityCheck G H p.1 p.2 ≠ 0)
    _ ≤ ∑ _p : V × Fin k, D := Finset.sum_le_sum (fun p _ => hrow p)
    _ = D * (Fintype.card V * k) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, smul_eq_mul]
        ring

/-! ## Item 3: constant relative distance

The only substantive coding-theory step. First, the
**induced-edge bound** `e_G(U) ≤ (Dn/2)(α² + θα(1-α))` (`α = |U|/n`), derived as
a *sharp* corollary of the spectral eigenbasis machinery of
`PCP.Dinur.Spectral.MixingLemma` (`bilinForm_eq_eigen_sum`,
`edgeCount_eq_bilinForm`, `norm_sq_indicatorVec`), specialized to the
*self-intersection* case `X = Y = U`, where the perpendicular-component norm is
computed *exactly* via Parseval (`‖𝟙_U‖² = |U|`, so the non-top eigen-coordinates
sum to exactly `|U|(1-α)`) rather than merely bounded via Bessel's inequality as
the generic two-set `expanderMixing_bilinForm_of_spectralGap` does. This sharper
self-intersection identity is what recovers Sipser–Spielman's exact `α(1-α)`
factor (the generic mixing lemma alone only gives the weaker `θα`). Second, an
elementary double-counting argument: a nonzero codeword's support `F` has both
endpoints of every edge inside the vertex set `U` it touches, and every `v ∈ U`
contributes `≥ δD` incident `F`-edges, forcing `U` (hence `F`) to be large
whenever `θ < δ`. -/

open scoped RealInnerProductSpace in
/-- **The induced-edge bound**, general form (Sipser–Spielman's spectral lemma): for a spectral
witness of a `ConstraintGraph` (the same `i₀`/`hi₀`/`hev₀`/`hgap` data
`MixingLemma.expanderMixing_of_spectralGap` takes), the *self-intersection*
edge count `e_G(U,U) = e_G(U)` satisfies the sharp bound with the `(1-α)`
correction factor. Proved directly from the eigenbasis expansion
(`bilinForm_eq_eigen_sum`) using *exact* Parseval (not Bessel) since `X = Y`.

The top-eigenvector hypothesis `hi₀` is stated **up to sign**: mathlib's
`Matrix.IsHermitian.eigenvectorBasis` is `Classical.choice`-derived, so even when
the top eigenspace is one-dimensional nothing pins down whether the chosen unit
eigenvector is `+(√|V|)⁻¹ • 𝟙` or `-(√|V|)⁻¹ • 𝟙` (see
`PCP.Dinur.ConstraintGraph.scale_eq_or_eq_neg_of_eigenvectorBasis_eq_smul`).  The
proof is insensitive to the sign: the top coordinate `a i₀` enters only through
`a i₀ ^ 2`. -/
theorem inducedEdge_le {V S : Type*} [Fintype V] [DecidableEq V]
    (G : PCP.Dinur.ConstraintGraph V S) (d : ℕ) (lam : ℝ)
    (i₀ : V)
    (hi₀ : (G.isHermitian_adjCountMatrix.eigenvectorBasis i₀ : EuclideanSpace ℝ V)
        = (Real.sqrt (Fintype.card V))⁻¹ •
          PCP.Dinur.ConstraintGraph.indicatorVec (Finset.univ : Finset V)
      ∨ (G.isHermitian_adjCountMatrix.eigenvectorBasis i₀ : EuclideanSpace ℝ V)
        = -((Real.sqrt (Fintype.card V))⁻¹ •
          PCP.Dinur.ConstraintGraph.indicatorVec (Finset.univ : Finset V)))
    (hev₀ : G.eigenvalues i₀ = (d : ℝ))
    (hgap : ∀ i : V, i ≠ i₀ → |G.eigenvalues i| ≤ lam)
    (U : Finset V) :
    2 * (G.edgeCountBetween U U : ℝ) ≤
      (d : ℝ) * U.card ^ 2 / (Fintype.card V) +
        lam * U.card * (1 - (U.card : ℝ) / Fintype.card V) := by
  classical
  set hA := G.isHermitian_adjCountMatrix
  set b := hA.eigenvectorBasis with hb
  set n := Fintype.card V with hn
  set a : V → ℝ := fun i => ⟪PCP.Dinur.ConstraintGraph.indicatorVec U,
      (b i : EuclideanSpace ℝ V)⟫ with ha
  have hcardpos : (0 : ℝ) ≤ (n : ℝ) := by positivity
  -- The top coordinate is `±|U|/√n`; only its square is ever used below.
  have ha0 : a i₀ = (U.card : ℝ) / Real.sqrt n ∨ a i₀ = -((U.card : ℝ) / Real.sqrt n) := by
    rcases hi₀ with h | h
    · left
      simp only [ha, h, inner_smul_right, PCP.Dinur.ConstraintGraph.inner_indicatorVec]
      rw [Finset.inter_univ, div_eq_inv_mul]
    · right
      simp only [ha, h, inner_neg_right, inner_smul_right,
        PCP.Dinur.ConstraintGraph.inner_indicatorVec]
      rw [Finset.inter_univ, div_eq_inv_mul]
  have ha0sq : a i₀ ^ 2 = (U.card : ℝ) ^ 2 / n := by
    have hsq : a i₀ ^ 2 = ((U.card : ℝ) / Real.sqrt n) ^ 2 := by
      rcases ha0 with h | h
      · rw [h]
      · rw [h]; ring
    rw [hsq, div_pow, Real.sq_sqrt hcardpos]
  have hbil : ⟪PCP.Dinur.ConstraintGraph.indicatorVec U,
        (WithLp.equiv 2 (V → ℝ)).symm (G.adjCountMatrix *ᵥ
          (WithLp.equiv 2 (V → ℝ)) (PCP.Dinur.ConstraintGraph.indicatorVec U))⟫ =
      ∑ i, G.eigenvalues i * a i * a i := by
    rw [PCP.Dinur.ConstraintGraph.bilinForm_eq_eigen_sum]
    apply Finset.sum_congr rfl
    intro i _
    have hsymm : ⟪(b i : EuclideanSpace ℝ V),
        PCP.Dinur.ConstraintGraph.indicatorVec U⟫ = a i := by
      rw [ha]; exact real_inner_comm _ _
    rw [hsymm]
  have hbileq : ⟪PCP.Dinur.ConstraintGraph.indicatorVec U,
        (WithLp.equiv 2 (V → ℝ)).symm (G.adjCountMatrix *ᵥ
          (WithLp.equiv 2 (V → ℝ)) (PCP.Dinur.ConstraintGraph.indicatorVec U))⟫ =
        2 * (G.edgeCountBetween U U : ℝ) := by
    have := PCP.Dinur.ConstraintGraph.edgeCount_eq_bilinForm G U U
    linarith [this]
  have hsplit : (∑ i, G.eigenvalues i * a i * a i) =
      G.eigenvalues i₀ * a i₀ * a i₀ +
      ∑ i ∈ Finset.univ.erase i₀, G.eigenvalues i * a i * a i := by
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i₀)]
    ring
  have hmain : G.eigenvalues i₀ * a i₀ * a i₀ = (d : ℝ) * U.card ^ 2 / n := by
    have h : a i₀ * a i₀ = (U.card : ℝ) ^ 2 / n := by rw [← ha0sq]; ring
    rw [hev₀, mul_assoc, h]
    ring
  have hfull : (∑ i : V, a i ^ 2) =
      ‖PCP.Dinur.ConstraintGraph.indicatorVec U‖ ^ 2 := by
    simp only [ha]
    have := b.sum_sq_inner_left (PCP.Dinur.ConstraintGraph.indicatorVec U)
    simpa using this
  have herased : (∑ i ∈ Finset.univ.erase i₀, a i ^ 2) = (U.card : ℝ) - a i₀ ^ 2 := by
    have hh := Finset.sum_erase_add Finset.univ (fun i => a i ^ 2) (Finset.mem_univ i₀)
    rw [hfull, PCP.Dinur.ConstraintGraph.norm_sq_indicatorVec] at hh
    linarith [hh]
  have herr : |∑ i ∈ Finset.univ.erase i₀, G.eigenvalues i * a i * a i| ≤
      lam * ∑ i ∈ Finset.univ.erase i₀, a i ^ 2 := by
    calc |∑ i ∈ Finset.univ.erase i₀, G.eigenvalues i * a i * a i|
        ≤ ∑ i ∈ Finset.univ.erase i₀, |G.eigenvalues i * a i * a i| :=
          Finset.abs_sum_le_sum_abs _ _
      _ = ∑ i ∈ Finset.univ.erase i₀, |G.eigenvalues i| * a i ^ 2 := by
          apply Finset.sum_congr rfl
          intro i _
          rw [show G.eigenvalues i * a i * a i = G.eigenvalues i * (a i) ^ 2 by ring, abs_mul,
            abs_of_nonneg (sq_nonneg (a i))]
      _ ≤ ∑ i ∈ Finset.univ.erase i₀, lam * a i ^ 2 := by
          apply Finset.sum_le_sum
          intro i hi
          exact mul_le_mul_of_nonneg_right (hgap i (Finset.ne_of_mem_erase hi)) (sq_nonneg _)
      _ = lam * ∑ i ∈ Finset.univ.erase i₀, a i ^ 2 := by rw [Finset.mul_sum]
  rw [← hbileq, hbil, hsplit, hmain]
  have hrem_le : ∑ i ∈ Finset.univ.erase i₀, G.eigenvalues i * a i * a i ≤
      lam * ((U.card : ℝ) - a i₀ ^ 2) := by
    have hh2 := (abs_le.mp herr).2
    rw [herased] at hh2
    exact hh2
  rw [ha0sq] at hrem_le
  have hgoal : (d : ℝ) * U.card ^ 2 / n +
      ∑ i ∈ Finset.univ.erase i₀, G.eigenvalues i * a i * a i ≤
      (d : ℝ) * U.card ^ 2 / n + lam * ((U.card : ℝ) - (U.card : ℝ) ^ 2 / n) := by
    linarith [hrem_le]
  refine hgoal.trans_eq ?_
  by_cases hn0 : (n : ℝ) = 0
  · simp [hn0]
  · field_simp

/-- **Spectral witness**: the hypothesis data of Sipser–Spielman's theorem ("let `G` be
`D`-regular with normalized spectral bound `θ`"), in the shape
`MixingLemma.expanderMixing_of_spectralGap` takes. It is a hypothesis of the theorems below; the
expander construction in `PCP.DinurReingold.Codes.Assembly` supplies it. It plays the role
that `PCP.Dinur.ConstraintGraph.Expander` plays in `PCP.DinurReingold.NeighborHitter`. -/
structure SpectralWitness (G : RegularGraph V E D) (θ : ℝ) where
  /-- The distinguished top-eigenvalue index (the all-ones eigenvector). -/
  i₀ : V
  /-- The top eigenvector is the normalized all-ones vector, **up to sign**:
  mathlib's `eigenvectorBasis` is `Classical.choice`-derived, so its sign on a
  one-dimensional eigenspace is undetermined (see
  `PCP.Dinur.ConstraintGraph.scale_eq_or_eq_neg_of_eigenvectorBasis_eq_smul`).
  `inducedEdge_le` uses only the *square* of the top eigen-coordinate. -/
  hi₀ : (G.toConstraintGraph.isHermitian_adjCountMatrix.eigenvectorBasis i₀ :
        EuclideanSpace ℝ V) =
      (Real.sqrt (Fintype.card V))⁻¹ •
        PCP.Dinur.ConstraintGraph.indicatorVec (Finset.univ : Finset V)
    ∨ (G.toConstraintGraph.isHermitian_adjCountMatrix.eigenvectorBasis i₀ :
        EuclideanSpace ℝ V) =
      -((Real.sqrt (Fintype.card V))⁻¹ •
        PCP.Dinur.ConstraintGraph.indicatorVec (Finset.univ : Finset V))
  /-- The top eigenvalue is `D` (the regularity degree). -/
  hev₀ : G.toConstraintGraph.eigenvalues i₀ = (D : ℝ)
  /-- Every other eigenvalue is bounded by `θ·D` in absolute value (the
  **normalized** spectral bound `θ`). -/
  hgap : ∀ i : V, i ≠ i₀ → |G.toConstraintGraph.eigenvalues i| ≤ θ * D

variable (G : RegularGraph V E D)

/-- The induced-edge bound, transported to the `E`-indexed `Finset.filter`
formulation: `2 e_G(U) ≤ D|U|²/n + θD|U|(1-α)` with `α = |U|/n`. -/
theorem inducedEdgeCount_le {θ : ℝ} (W : SpectralWitness G θ) (U : Finset V) :
    2 * ((Finset.univ.filter (fun e : E => G.fst e ∈ U ∧ G.snd e ∈ U)).card : ℝ) ≤
      (D : ℝ) * U.card ^ 2 / Fintype.card V +
        (θ * D) * U.card * (1 - (U.card : ℝ) / Fintype.card V) := by
  rw [← RegularGraph.edgeCountBetween_eq_filter_card]
  exact inducedEdge_le G.toConstraintGraph D (θ * D) W.i₀ W.hi₀ W.hev₀ W.hgap U

/-- The support of a word: the edges where it is nonzero. -/
def support (x : E → ZMod 2) : Finset E := Finset.univ.filter (fun e => x e ≠ 0)

/-- The Hamming weight of a word over `Fin D`: the number of nonzero entries. -/
def weight (z : Fin D → ZMod 2) : ℕ := Finset.univ.filter (fun i => z i ≠ 0) |>.card

/-- The vertices at which `x`'s local restriction is nonzero. -/
def touched (x : E → ZMod 2) : Finset V :=
  Finset.univ.filter (fun v => localRestrictLM G v x ≠ 0)

/-- `weight (localRestrictLM G v x)` equals the number of `x`-support edges
incident to `v`: reindexing `x`'s nonzero incident coordinates through
`incident v`, as in `sum_dite_incident_eq_sum_fin`. -/
theorem weight_localRestrictLM_eq (v : V) (x : E → ZMod 2) :
    weight (localRestrictLM G v x) =
      ((support x).filter (fun e => G.fst e = v ∨ G.snd e = v)).card := by
  classical
  unfold weight
  refine Finset.card_bij' (fun a _ => (G.incident v a).1)
    (fun b hb => (G.incident v).symm ⟨b, by
      simp only [Finset.mem_filter] at hb; exact hb.2⟩) ?_ ?_ ?_ ?_
  · intro a ha
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
    simp only [Finset.mem_filter, support, Finset.mem_univ, true_and]
    refine ⟨?_, (G.incident v a).2⟩
    rw [localRestrictLM_apply] at ha
    exact ha
  · intro b hb
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [localRestrictLM_apply]
    rw [Equiv.apply_symm_apply]
    simp only [Finset.mem_filter, support, Finset.mem_univ, true_and] at hb
    exact hb.1
  · intro a _
    apply (G.incident v).symm_apply_eq.mpr
    rfl
  · intro b hb
    rw [Equiv.apply_symm_apply]

/-- **Double counting**: for any `F ⊆ E`, summing over all vertices the number
of `F`-edges incident to each vertex counts every edge of `F` exactly twice
(once at each of its two distinct endpoints). The subset-`F` generalization of
the handshake identity `card_mul_eq_two_mul_card`. -/
theorem sum_card_filter_incident_eq_two_mul (F : Finset E) :
    ∑ v : V, (F.filter (fun e => G.fst e = v ∨ G.snd e = v)).card = 2 * F.card := by
  classical
  have hfst : ∑ v : V, (F.filter (fun e => G.fst e = v)).card = F.card := by
    rw [← Finset.card_eq_sum_card_fiberwise (fun e _ => Finset.mem_univ (G.fst e))]
  have hsnd : ∑ v : V, (F.filter (fun e => G.snd e = v)).card = F.card := by
    rw [← Finset.card_eq_sum_card_fiberwise (fun e _ => Finset.mem_univ (G.snd e))]
  have hsplit : ∀ v : V, (F.filter (fun e => G.fst e = v ∨ G.snd e = v)).card =
      (F.filter (fun e => G.fst e = v)).card + (F.filter (fun e => G.snd e = v)).card := by
    intro v
    have hdisj : Disjoint (F.filter (fun e => G.fst e = v)) (F.filter (fun e => G.snd e = v)) := by
      rw [Finset.disjoint_filter]
      intro e _ he1 he2
      exact G.fst_ne_snd e (he1.trans he2.symm)
    rw [Finset.filter_or, Finset.card_union_of_disjoint hdisj]
  simp_rw [hsplit]
  rw [Finset.sum_add_distrib, hfst, hsnd]
  ring

/-- Every `x`-support edge has both endpoints "touched" by `x` (a nonzero local
restriction, witnessed by that very edge). -/
theorem endpoints_mem_touched {x : E → ZMod 2} {e : E} (he : e ∈ support x) :
    G.fst e ∈ touched G x ∧ G.snd e ∈ touched G x := by
  classical
  simp only [support, Finset.mem_filter, Finset.mem_univ, true_and] at he
  have hne : ∀ v : V, (G.fst e = v ∨ G.snd e = v) → v ∈ touched G x := by
    intro v hv
    simp only [touched, Finset.mem_filter, Finset.mem_univ, true_and]
    intro hz
    have hi : ∃ i : Fin D, (G.incident v i).1 = e := ⟨(G.incident v).symm ⟨e, hv⟩, by simp⟩
    obtain ⟨i, hi⟩ := hi
    have := congrFun hz i
    rw [localRestrictLM_apply, hi] at this
    exact he this
  exact ⟨hne (G.fst e) (Or.inl rfl), hne (G.snd e) (Or.inr rfl)⟩

/-- `support x` is contained in the set of edges induced on `touched G x`. -/
theorem support_subset_induced (x : E → ZMod 2) :
    support x ⊆ Finset.univ.filter (fun e : E => G.fst e ∈ touched G x ∧ G.snd e ∈ touched G x) := by
  intro e he
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact endpoints_mem_touched G he

/-- If `x`'s local restriction at `v` vanishes, `v` contributes no `x`-support
edges incident to it. -/
theorem weight_eq_zero_of_not_touched {x : E → ZMod 2} {v : V} (hv : v ∉ touched G x) :
    weight (localRestrictLM G v x) = 0 := by
  classical
  simp only [touched, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hv
  unfold weight
  rw [hv]
  simp

/-- **Double counting, weighted form**: summing the local weight over all
vertices gives exactly `2 * (support x).card`, and (since off-`touched G x`
vertices contribute `0`) this sum equals the sum restricted to `touched G x`. -/
theorem sum_weight_localRestrictLM_eq (x : E → ZMod 2) :
    ∑ v ∈ touched G x, weight (localRestrictLM G v x) = 2 * (support x).card := by
  classical
  have hall : ∑ v : V, weight (localRestrictLM G v x) = 2 * (support x).card := by
    simp_rw [weight_localRestrictLM_eq]
    exact sum_card_filter_incident_eq_two_mul G (support x)
  rw [← hall]
  apply Finset.sum_subset (Finset.subset_univ _)
  intro v _ hv
  exact weight_eq_zero_of_not_touched G hv

/-- A word of weight `0` is the zero word. -/
theorem weight_eq_zero_iff (z : Fin D → ZMod 2) : weight z = 0 ↔ z = 0 := by
  classical
  unfold weight
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  constructor
  · intro h; funext i; have := h (Finset.mem_univ i); simpa using this
  · intro h i _; simp [h]

/-- If `x ≠ 0` then `touched G x` is nonempty: some edge of `x`'s support
witnesses that its endpoint is touched. -/
theorem touched_nonempty_of_ne_zero {x : E → ZMod 2} (hx : x ≠ 0) :
    (touched G x).Nonempty := by
  classical
  by_contra hempty
  rw [Finset.not_nonempty_iff_eq_empty] at hempty
  apply hx
  funext e
  have hv : G.fst e ∉ touched G x := by rw [hempty]; exact Finset.notMem_empty _
  have hz : localRestrictLM G (G.fst e) x = 0 := by
    have := weight_eq_zero_of_not_touched G hv
    exact (weight_eq_zero_iff _).mp this
  have hi : (G.incident (G.fst e) ((G.incident (G.fst e)).symm ⟨e, Or.inl rfl⟩)).1 = e := by
    simp
  have := congrFun hz ((G.incident (G.fst e)).symm ⟨e, Or.inl rfl⟩)
  rw [localRestrictLM_apply, hi] at this
  simpa using this

set_option maxHeartbeats 1000000 in
/-- **Item 3** (constant relative distance, Sipser–Spielman Lemma 15): given a spectral
witness at normalized bound `θ` (`0 ≤ θ < 1`) and a local code `S` with relative minimum distance
`≥ δ` (`0 ≤ δ ≤ 1`, `θ < δ`), every nonzero Tanner codeword has relative weight
`≥ ((δ-θ)/(1-θ))²`. Proved by combining the sharp induced-edge bound
(`inducedEdgeCount_le`) with the elementary double-counting argument: the
vertex set `U` touched by a nonzero codeword's support has density
`α = |U|/|V| ≥ (δ-θ)/(1-θ) =: β`, and the codeword's relative weight is
`≥ αδ ≥ β² ` (using `δ ≥ β`, which holds since `δ ≤ 1`). -/
theorem tannerCode_distance_ge {θ δ : ℝ} (hD : 0 < D) (hθ0 : 0 ≤ θ) (hθ1 : θ < 1)
    (hδ1 : δ ≤ 1) (hθδ : θ < δ) (W : SpectralWitness G θ)
    (S : Submodule (ZMod 2) (Fin D → ZMod 2))
    (hSdist : ∀ z ∈ S, z ≠ 0 → δ * D ≤ (weight z : ℝ))
    {x : E → ZMod 2} (hx : x ∈ tannerCode G S) (hxne : x ≠ 0) :
    ((δ - θ) / (1 - θ)) ^ 2 * Fintype.card E ≤ (support x).card := by
  classical
  set U := touched G x with hUdef
  set F := support x with hFdef
  have hUne : U.Nonempty := touched_nonempty_of_ne_zero G hxne
  have hVne : (0 : ℝ) < Fintype.card V := by
    have : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨hUne.choose⟩
    exact_mod_cast this
  set n : ℝ := (Fintype.card V : ℝ) with hn
  set N : ℝ := (Fintype.card E : ℝ) with hNdef
  -- Step: each v ∈ U has local weight ≥ δD.
  have hlocal : ∀ v ∈ U, δ * D ≤ (weight (localRestrictLM G v x) : ℝ) := by
    intro v hv
    have hvne : localRestrictLM G v x ≠ 0 := by
      rw [hUdef, touched, Finset.mem_filter] at hv
      exact hv.2
    have hvmem : localRestrictLM G v x ∈ S := (mem_tannerCode G S).mp hx v
    exact hSdist _ hvmem hvne
  -- Step: sum of local weights over U is 2|F|.
  have hsum : (∑ v ∈ U, (weight (localRestrictLM G v x) : ℝ)) = 2 * (F.card : ℝ) := by
    have := sum_weight_localRestrictLM_eq G x
    have hcast : ((∑ v ∈ U, weight (localRestrictLM G v x) : ℕ) : ℝ) = ((2 * F.card : ℕ) : ℝ) := by
      exact_mod_cast this
    push_cast at hcast
    convert hcast using 2
  -- Step: |U|·δD ≤ 2|F|.
  have hstep1 : (U.card : ℝ) * (δ * D) ≤ 2 * (F.card : ℝ) := by
    rw [← hsum]
    calc (U.card : ℝ) * (δ * D) = ∑ _v ∈ U, δ * D := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ v ∈ U, (weight (localRestrictLM G v x) : ℝ) := Finset.sum_le_sum hlocal
  -- Step: |F| ≤ e_G(U).
  have hstep2 : (F.card : ℝ) ≤
      ((Finset.univ.filter (fun e : E => G.fst e ∈ U ∧ G.snd e ∈ U)).card : ℝ) := by
    exact_mod_cast Finset.card_le_card (support_subset_induced G x)
  -- Step: the induced-edge bound at U.
  have hstep3 := inducedEdgeCount_le G W U
  -- Combine: |U|·δD ≤ D|U|²/n + θD|U|(1-|U|/n).
  have hcombine : (U.card : ℝ) * (δ * D) ≤
      (D : ℝ) * (U.card : ℝ) ^ 2 / n + (θ * D) * (U.card : ℝ) * (1 - (U.card : ℝ) / n) := by
    have h2 : 2 * (F.card : ℝ) ≤
        2 * ((Finset.univ.filter (fun e : E => G.fst e ∈ U ∧ G.snd e ∈ U)).card : ℝ) := by
      linarith [hstep2]
    calc (U.card : ℝ) * (δ * D) ≤ 2 * (F.card : ℝ) := hstep1
      _ ≤ 2 * ((Finset.univ.filter (fun e : E => G.fst e ∈ U ∧ G.snd e ∈ U)).card : ℝ) := h2
      _ ≤ _ := hstep3
  -- Algebra: derive `((δ-θ)/(1-θ))² * N ≤ F.card` from `hcombine`/`hstep1`/the handshake.
  have hUcard_pos : (0 : ℝ) < (U.card : ℝ) := by exact_mod_cast hUne.card_pos
  have hDpos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD
  have hnD : n * (D : ℝ) = 2 * N := by
    have := RegularGraph.card_mul_eq_two_mul_card G
    have hcast : ((Fintype.card V * D : ℕ) : ℝ) = ((2 * Fintype.card E : ℕ) : ℝ) := by
      exact_mod_cast this
    push_cast at hcast
    rw [hn, hNdef]
    linarith [hcast]
  set β : ℝ := (δ - θ) / (1 - θ) with hβdef
  have h1mθ : 0 < 1 - θ := by linarith
  have hβnonneg : 0 ≤ β := by
    rw [hβdef]; apply div_nonneg <;> linarith
  have hβled : β ≤ δ := by
    rw [hβdef, div_le_iff₀ h1mθ]
    nlinarith [hδ1]
  have hcombine_poly : (U.card : ℝ) * (δ * D) * n ≤
      D * (U.card : ℝ) ^ 2 + θ * D * (U.card : ℝ) * (n - (U.card : ℝ)) := by
    have h1 : (D * (U.card : ℝ) ^ 2 / n) * n = D * (U.card : ℝ) ^ 2 := by
      field_simp
    have h2 : ((θ * D) * (U.card : ℝ) * (1 - (U.card : ℝ) / n)) * n =
        θ * D * (U.card : ℝ) * (n - (U.card : ℝ)) := by
      field_simp
    nlinarith [mul_le_mul_of_nonneg_right hcombine hVne.le, h1, h2]
  have hDUpos : 0 < D * (U.card : ℝ) := mul_pos hDpos hUcard_pos
  have hcombine_poly2 : (D * (U.card : ℝ)) * (δ * n) ≤
      (D * (U.card : ℝ)) * ((U.card : ℝ) + θ * n - θ * (U.card : ℝ)) := by
    nlinarith [hcombine_poly]
  have hcancel : δ * n ≤ (U.card : ℝ) + θ * n - θ * (U.card : ℝ) :=
    le_of_mul_le_mul_left hcombine_poly2 hDUpos
  have hkey : (δ - θ) * n ≤ (U.card : ℝ) * (1 - θ) := by nlinarith [hcancel]
  have hUge : β * n ≤ (U.card : ℝ) := by
    rw [hβdef, div_mul_eq_mul_div, div_le_iff₀ h1mθ]
    linarith [hkey]
  have step_a : β ^ 2 * n ≤ β * (U.card : ℝ) := by
    have := mul_le_mul_of_nonneg_left hUge hβnonneg
    nlinarith [this]
  have step_b : β * (U.card : ℝ) ≤ δ * (U.card : ℝ) :=
    mul_le_mul_of_nonneg_right hβled hUcard_pos.le
  have step_ab : β ^ 2 * n ≤ δ * (U.card : ℝ) := le_trans step_a step_b
  have hfinal : β ^ 2 * (n * D) ≤ (U.card : ℝ) * (δ * D) := by
    have := mul_le_mul_of_nonneg_right step_ab hDpos.le
    nlinarith [this]
  rw [hnD] at hfinal
  nlinarith [hfinal, hstep1]

end
end TannerCode
end
end PCP.DinurReingold
