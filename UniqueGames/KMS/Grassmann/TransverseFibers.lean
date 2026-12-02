import UniqueGames.DKKMS.TestSide.Modularity
import UniqueGames.DKKMS.AgreementTest.WindowGrassmann
import Mathlib.Tactic
import Grassmann.Graph.Vertex
import Grassmann.HGraph.BasisInvariant
import Probability.Average.Lemmas
import Probability.Average.Sigma

/-!
# Uniform fibers of the transverse trace map

This file formalizes the finite linear-algebra step used in the KMS appendix:
after fixing complementary spaces `W` and `H` of `V`, a `q`-space `Q` with `Q ⊓ H = ⊥` is
determined by its trace in `W` (its projection along `H`) and one linear graph map from that
trace to `H`. The trace map alone is not injective; the bijection pairs the trace with the graph
map, and the averaging statements follow because every fiber of the trace has the same size.

## Main results

* `graphEquiv`: transverse `q`-spaces correspond to pairs `(K, g)` with `K` a `q`-space of `W`
  and `g : K →ₗ H`.
* `graphEquiv_containment_iff`: containment of transverse spaces in these coordinates.
* `avgOn_transverseZoom_trace_eq`: averaging over transverse `ell`-spaces containing `Q` the
  trace in `W` is the same as averaging over the zoom-in on the trace of `Q` inside `W`.
* `avg_trace_eq_avg`: the trace of a uniform transverse `q`-space is a uniform `q`-space of `W`.
-/

noncomputable section

namespace UniqueGames.KMS
namespace TransverseFibers

open scoped BigOperators


open DKKMS
open Boolean Grassmann

universe u

variable {V : Type u} [AddCommGroup V] [Module F2 V]

/-- The `q`-dimensional subspaces `Q` of `V` transverse to `H`, i.e. with `Q ⊓ H = ⊥`. -/
def transverseSpace (q : ℕ) (H : Submodule F2 V) : Type u :=
  {Q : GrVertex q V // (Q : Submodule F2 V) ⊓ H = ⊥}

instance transverseSpace_finite [Finite V] (q : ℕ) (H : Submodule F2 V) :
    Finite (transverseSpace q H) := by
  apply Finite.of_injective (fun Q : transverseSpace q H => Q.1)
  intro Q Q' hQQ'
  exact Subtype.ext hQQ'

noncomputable instance transverseSpace_fintype [Finite V] (q : ℕ)
    (H : Submodule F2 V) : Fintype (transverseSpace q H) :=
  Fintype.ofFinite _

/-- The preimage of `Q` in `W × H` under the isomorphism `W × H ≃ V` given by `IsCompl W H`. -/
def pullback (W H : Submodule F2 V) (h : IsCompl W H)
    {q} (Q : transverseSpace q H) : Submodule F2 (W × H) :=
  Submodule.comap (Submodule.prodEquivOfIsCompl W H h).toLinearMap Q.1

theorem pullback_map_eq (W H : Submodule F2 V) (h : IsCompl W H)
    {q} (Q : transverseSpace q H) :
    (pullback W H h Q).map
        (Submodule.prodEquivOfIsCompl W H h).toLinearMap =
      (Q.1 : Submodule F2 V) := by
  change Submodule.map
      (Submodule.prodEquivOfIsCompl W H h).toLinearMap
      (Submodule.comap
        (Submodule.prodEquivOfIsCompl W H h).toLinearMap
        (Q.1 : Submodule F2 V)) = (Q.1 : Submodule F2 V)
  rw [Submodule.map_comap_eq_of_le]
  exact (show (Q.1 : Submodule F2 V) ≤
      (Submodule.prodEquivOfIsCompl W H h).toLinearMap.range by
    rw [(Submodule.prodEquivOfIsCompl W H h).range]
    exact le_top)

theorem pullback_finrank (W H : Submodule F2 V) (h : IsCompl W H)
    {q} (Q : transverseSpace q H) :
    Module.finrank F2 (pullback W H h Q) = q := by
  calc
    Module.finrank F2 (pullback W H h Q) =
        Module.finrank F2 ((pullback W H h Q).map
          (Submodule.prodEquivOfIsCompl W H h).toLinearMap) := by
      rw [LinearEquiv.finrank_map_eq]
    _ = Module.finrank F2 (Q.1 : Submodule F2 V) := by
      rw [pullback_map_eq W H h Q]
    _ = q := Q.1.2

/-- The first-coordinate projection from `pullback W H h Q` to `W`. -/
def projection (W H : Submodule F2 V) (h : IsCompl W H)
    {q} (Q : transverseSpace q H) : pullback W H h Q →ₗ[F2] W :=
  (LinearMap.fst F2 W H).comp (pullback W H h Q).subtype

/-- The trace of `Q` in `W`: its projection to `W` along `H`. -/
def trace (W H : Submodule F2 V) (h : IsCompl W H)
    {q} (Q : transverseSpace q H) : Submodule F2 W :=
  LinearMap.range (projection W H h Q)

theorem projection_injective (W H : Submodule F2 V) (h : IsCompl W H)
    {q} (Q : transverseSpace q H) :
    Function.Injective (projection W H h Q) := by
  let e := Submodule.prodEquivOfIsCompl W H h
  let f := projection W H h Q
  intro p p' hpp'
  apply Subtype.ext
  have hfirst : p.1.1 = p'.1.1 := by
    simpa [f, projection] using hpp'
  have hp : e p.1 ∈ (Q.1 : Submodule F2 V) := p.2
  have hp' : e p'.1 ∈ (Q.1 : Submodule F2 V) := p'.2
  have hQdiff : e (p.1 - p'.1) ∈ (Q.1 : Submodule F2 V) := by
    have hmem := Q.1.1.sub_mem hp hp'
    simpa only [map_sub] using hmem
  have heq : e (p.1 - p'.1) = (p.1.2 - p'.1.2 : H) := by
    change ((p.1.1 - p'.1.1 : W) : V) +
      ((p.1.2 - p'.1.2 : H) : V) = (p.1.2 - p'.1.2 : H)
    rw [hfirst]
    simp
  have hHdiff : e (p.1 - p'.1) ∈ (H : Submodule F2 V) := by
    rw [heq]
    exact H.sub_mem p.1.2.2 p'.1.2.2
  have hzero : e (p.1 - p'.1) = 0 := by
    have hbot : e (p.1 - p'.1) ∈ (⊥ : Submodule F2 V) := by
      rw [← Q.2]
      exact ⟨hQdiff, hHdiff⟩
    exact (Submodule.mem_bot F2).1 hbot
  have hdiff : p.1 - p'.1 = 0 := by
    apply e.injective
    simpa using hzero
  exact sub_eq_zero.mp hdiff

/-- The trace of a transverse `q`-space, as a `q`-dimensional subspace of `W` (the projection is
injective by `projection_injective`). -/
def traceVertex (W H : Submodule F2 V) (h : IsCompl W H)
    {q} (Q : transverseSpace q H) : GrVertex q W :=
  let e := LinearEquiv.ofInjective (projection W H h Q)
    (projection_injective W H h Q)
  ⟨trace W H h Q, (e.finrank_eq.symm).trans (pullback_finrank W H h Q)⟩

/-- The part of a subspace `P ≤ W × H` whose first coordinate lies in `K ≤ W`, as a subspace of
`K × H`. -/
def restrictedPullback (W H : Submodule F2 V) (K : Submodule F2 W)
    (P : Submodule F2 (W × H)) : Submodule F2 (K × H) :=
  Submodule.comap
    (K.subtype.prodMap (LinearMap.id : H →ₗ[F2] H)) P

/-- The first-coordinate projection from `restrictedPullback W H K P` to `K`. -/
def restrictedProjection (W H : Submodule F2 V) (K : Submodule F2 W)
    (P : Submodule F2 (W × H)) :
    restrictedPullback W H K P →ₗ[F2] K :=
  (LinearMap.fst F2 K H).comp
    (restrictedPullback W H K P).subtype

theorem restrictedProjection_bijective (W H : Submodule F2 V) (h : IsCompl W H)
    {q} (Q : transverseSpace q H) :
    let P := pullback W H h Q
    let K := trace W H h Q
    Function.Bijective (restrictedProjection W H K P) := by
  dsimp
  let P := pullback W H h Q
  let K := trace W H h Q
  let g := restrictedProjection W H K P
  constructor
  · intro p p' hpp'
    have hfirst : p.1.1 = p'.1.1 := by
      simpa [g, restrictedProjection] using hpp'
    let p0 : P := ⟨(p.1.1.1, p.1.2), p.2⟩
    let p0' : P := ⟨(p'.1.1.1, p'.1.2), p'.2⟩
    have hp0 : p0 = p0' := by
      apply projection_injective W H h Q
      simpa [p0, p0', projection] using congrArg Subtype.val hfirst
    apply Subtype.ext
    apply Prod.ext
    · exact hfirst
    · exact congrArg (fun z : W × H => z.2) (congrArg Subtype.val hp0)
  · intro k
    rcases k.2 with ⟨p, hp⟩
    let r : K × H := (k, p.1.2)
    have hr : r ∈ restrictedPullback W H K P := by
      change (k.1, p.1.2) ∈ P
      have hk : k.1 = p.1.1 := by
        simpa [g, restrictedProjection, projection] using hp.symm
      rw [hk]
      exact p.2
    refine ⟨⟨r, hr⟩, ?_⟩
    change k = k
    rfl

theorem restrictedPullback_map_eq (W H : Submodule F2 V)
    (P : Submodule F2 (W × H)) :
    let f := (LinearMap.fst F2 W H).comp P.subtype
    let K := LinearMap.range f
    Submodule.map (K.subtype.prodMap (LinearMap.id : H →ₗ[F2] H))
        (restrictedPullback W H K P) = P := by
  dsimp
  let f := (LinearMap.fst F2 W H).comp P.subtype
  let K := LinearMap.range f
  let i := K.subtype.prodMap (LinearMap.id : H →ₗ[F2] H)
  apply le_antisymm
  · rintro z ⟨r, hr, rfl⟩
    exact hr
  · intro p hp
    let pP : P := ⟨p, hp⟩
    let k : K := ⟨f pP, ⟨pP, rfl⟩⟩
    let r : K × H := (k, p.2)
    have hk : k.1 = p.1 := by
      simp [k, f, pP]
    have hr : r ∈ restrictedPullback W H K P := by
      change (k.1, p.2) ∈ P
      rw [hk]
      exact hp
    refine ⟨r, hr, ?_⟩
    apply Prod.ext
    · exact hk
    · rfl

/-- The linear map `trace Q →ₗ H` whose graph is the pullback of `Q` (`graphMap_spec`): `Q` is
the set of `w + graphMap Q w` for `w` in its trace. -/
noncomputable def graphMap (W H : Submodule F2 V) (h : IsCompl W H)
    {q} (Q : transverseSpace q H) :
    (trace W H h Q) →ₗ[F2] H :=
  Classical.choose (Submodule.exists_eq_graph (G :=
    restrictedPullback W H (trace W H h Q) (pullback W H h Q)) (by
      simpa [restrictedProjection, Function.comp_def] using
        restrictedProjection_bijective W H h Q))

theorem graphMap_spec (W H : Submodule F2 V) (h : IsCompl W H)
    {q} (Q : transverseSpace q H) :
    restrictedPullback W H (trace W H h Q) (pullback W H h Q) =
      LinearMap.graph (graphMap W H h Q) :=
  Classical.choose_spec (Submodule.exists_eq_graph (G :=
    restrictedPullback W H (trace W H h Q) (pullback W H h Q)) (by
      simpa [restrictedProjection, Function.comp_def] using
        restrictedProjection_bijective W H h Q))

/-- The map `K →ₗ V`, `x ↦ x + g x`, parametrizing the graph of `g : K →ₗ H`. -/
def graphLift (W H : Submodule F2 V) (h : IsCompl W H)
    (K : Submodule F2 W) (g : K →ₗ[F2] H) : K →ₗ[F2] V :=
  let e := Submodule.prodEquivOfIsCompl W H h
  let i := K.subtype.prodMap (LinearMap.id : H →ₗ[F2] H)
  e.toLinearMap.comp (i.comp (LinearMap.id.prod g))

theorem graphLift_injective (W H : Submodule F2 V) (h : IsCompl W H)
    (K : Submodule F2 W) (g : K →ₗ[F2] H) :
    Function.Injective (graphLift W H h K g) := by
  let e := Submodule.prodEquivOfIsCompl W H h
  intro x y hxy
  apply Subtype.ext
  have hsymm := congrArg (fun z => (e.symm z).1) hxy
  simpa [graphLift, e] using hsymm

theorem graphLift_transverse (W H : Submodule F2 V) (h : IsCompl W H)
    (K : Submodule F2 W) (g : K →ₗ[F2] H) :
    LinearMap.range (graphLift W H h K g) ⊓ H = ⊥ := by
  let e := Submodule.prodEquivOfIsCompl W H h
  apply le_antisymm
  · intro z hz
    rcases hz.1 with ⟨x, hx⟩
    have hx' : e (x, g x) = z := by
      simpa [graphLift, e] using hx
    have hsymm := congrArg (fun y => (e.symm y).1) hx'
    have hright :=
      Submodule.prodEquivOfIsCompl_symm_apply_right W H h ⟨z, hz.2⟩
    have hfirstW : (x.1 : W) = 0 := by
      calc
        (x.1 : W) = (e.symm z).1 := by
          simpa [e] using hsymm
        _ = 0 := by rw [hright]
    have hfirst : x = 0 := by
      apply Subtype.ext
      exact hfirstW
    have hz0 : z = 0 := by
      rw [← hx']
      simp [e, hfirst]
    exact (Submodule.mem_bot F2).2 hz0
  · exact bot_le

/-- The graph of `g : K →ₗ H` as a `q`-dimensional subspace of `V`, for `K` a `q`-space of `W`. -/
def graphVertex (W H : Submodule F2 V) (h : IsCompl W H)
    {q} (K : GrVertex q W) (g : (K : Submodule F2 W) →ₗ[F2] H) :
    GrVertex q V :=
  let e := LinearEquiv.ofInjective
    (graphLift W H h (K : Submodule F2 W) g)
    (graphLift_injective W H h (K : Submodule F2 W) g)
  ⟨LinearMap.range (graphLift W H h (K : Submodule F2 W) g),
    (e.finrank_eq.symm).trans K.2⟩

/-- The preimage of `graphVertex W H h K g` in `W × H`. -/
def graphPullback (W H : Submodule F2 V) (h : IsCompl W H)
    {q} (K : GrVertex q W) (g : (K : Submodule F2 W) →ₗ[F2] H) :
    Submodule F2 (W × H) :=
  Submodule.comap
    (Submodule.prodEquivOfIsCompl W H h).toLinearMap
    (graphVertex W H h K g : Submodule F2 V)

/-- The first-coordinate projection from `graphPullback W H h K g` to `W`. -/
def graphProjection (W H : Submodule F2 V) (h : IsCompl W H)
    {q} (K : GrVertex q W) (g : (K : Submodule F2 W) →ₗ[F2] H) :
    graphPullback W H h K g →ₗ[F2] W :=
  (LinearMap.fst F2 W H).comp (graphPullback W H h K g).subtype

theorem graphTrace_eq (W H : Submodule F2 V) (h : IsCompl W H)
    {q} (K : GrVertex q W) (g : (K : Submodule F2 W) →ₗ[F2] H) :
    LinearMap.range (graphProjection W H h K g) = (K : Submodule F2 W) := by
  let e := Submodule.prodEquivOfIsCompl W H h
  let L := graphVertex W H h K g
  let P := graphPullback W H h K g
  let f := graphProjection W H h K g
  apply le_antisymm
  · rintro z ⟨p, hpz⟩
    have hp : e p.1 ∈ (L : Submodule F2 V) := p.2
    rcases hp with ⟨x, hx⟩
    have hfirst := congrArg (fun y => (e.symm y).1) hx
    have hfirst' : (x.1 : W) = p.1.1 := by
      simpa [graphLift, e, L] using hfirst
    have hfpK : f p ∈ (K : Submodule F2 W) := by
      change p.1.1 ∈ (K : Submodule F2 W)
      rw [← hfirst']
      exact x.2
    exact hpz ▸ hfpK
  · intro z hz
    let x : ↥(K.1) := ⟨z, hz⟩
    have hxval : (x : W) = z := by
      dsimp [x]
    let p : W × H := (z, g x)
    have hp : p ∈ P := by
      change e p ∈ (L : Submodule F2 V)
      refine ⟨x, ?_⟩
      simp [graphLift, e, p, hxval]
    refine ⟨⟨p, hp⟩, ?_⟩
    simp only [graphProjection, LinearMap.comp_apply, LinearMap.fst_apply,
      Submodule.subtype_apply, p]

theorem trace_le_of_pullback_le_graphPullback
    (W H : Submodule F2 V) (h : IsCompl W H)
    {q ell : ℕ} (Q : transverseSpace q H)
    (K : GrVertex ell W) (g : (K : Submodule F2 W) →ₗ[F2] H)
    (hsub : pullback W H h Q ≤ graphPullback W H h K g) :
    (trace W H h Q : Submodule F2 W) ≤ (K : Submodule F2 W) := by
  intro x hx
  have hx' : x ∈ LinearMap.range (graphProjection W H h K g) := by
    rcases hx with ⟨p, hp⟩
    refine ⟨⟨p.1, hsub p.2⟩, ?_⟩
    exact hp
  rw [graphTrace_eq (q := ell) W H h K g] at hx'
  exact hx'

theorem pullback_le_graphPullback_iff
    (W H : Submodule F2 V) (h : IsCompl W H)
    {q ell : ℕ} (Q : transverseSpace q H)
    (K : GrVertex ell W) (g : (K : Submodule F2 W) →ₗ[F2] H)
    (hK : (trace W H h Q : Submodule F2 W) ≤ (K : Submodule F2 W)) :
    pullback W H h Q ≤ graphPullback W H h K g ↔
      g.comp (Submodule.inclusion hK) = graphMap W H h Q := by
  let KQ : Submodule F2 W := trace W H h Q
  let gQ : KQ →ₗ[F2] H := graphMap W H h Q
  let e := Submodule.prodEquivOfIsCompl W H h
  constructor
  · intro hsub
    apply LinearMap.ext
    intro x
    let xK : ↥(K : Submodule F2 W) := Submodule.inclusion hK x
    have hxP : ((x : W), gQ x) ∈ pullback W H h Q := by
      have hxG : (x, gQ x) ∈
          restrictedPullback W H KQ (pullback W H h Q) := by
        rw [graphMap_spec W H h Q]
        exact (LinearMap.mem_graph_iff gQ (x, gQ x)).2 rfl
      change (KQ.subtype.prodMap (LinearMap.id : H →ₗ[F2] H))
          (x, gQ x) ∈ pullback W H h Q at hxG
      exact hxG
    have hxL : ((x : W), gQ x) ∈ graphPullback W H h K g := hsub hxP
    change e ((x : W), gQ x) ∈
        (graphVertex W H h K g : Submodule F2 V) at hxL
    rcases hxL with ⟨y, hy⟩
    have hfirst : (y : W) = x := by
      have hy' := congrArg (fun z => (e.symm z).1) hy
      simpa [graphLift, e] using hy'
    have hsecond : g y = gQ x := by
      have hy' := congrArg (fun z => (e.symm z).2) hy
      simpa [graphLift, e] using hy'
    have hyK : y = xK := by
      apply Subtype.ext
      simpa [xK] using hfirst
    simpa [hyK] using hsecond
  · intro hg z hz
    change e z ∈ (graphVertex W H h K g : Submodule F2 V)
    have hztrace : z.1 ∈ KQ := by
      have : z.1 ∈ trace W H h Q := by
        refine ⟨⟨z, hz⟩, ?_⟩
        rfl
      exact this
    let x : KQ := ⟨z.1, hztrace⟩
    have hxG : (x, gQ x) ∈
        restrictedPullback W H KQ (pullback W H h Q) := by
      rw [graphMap_spec W H h Q]
      exact (LinearMap.mem_graph_iff gQ (x, gQ x)).2 rfl
    have hxP : ((x : W), gQ x) ∈ pullback W H h Q := by
      change (KQ.subtype.prodMap (LinearMap.id : H →ₗ[F2] H))
          (x, gQ x) ∈ pullback W H h Q at hxG
      exact hxG
    have hz_eq : z = ((x : W), gQ x) := by
      apply Prod.ext
      · rfl
      · have hzG : (x, z.2) ∈
            restrictedPullback W H KQ (pullback W H h Q) := by
          change (KQ.subtype.prodMap (LinearMap.id : H →ₗ[F2] H))
              (x, z.2) ∈ pullback W H h Q
          exact hz
        rw [graphMap_spec W H h Q] at hzG
        exact (LinearMap.mem_graph_iff gQ (x, z.2)).1 hzG
    rw [hz_eq]
    let xK : ↥(K : Submodule F2 W) := Submodule.inclusion hK x
    have hxeq : g xK = gQ x := by
      exact DFunLike.congr_fun hg x
    refine ⟨xK, ?_⟩
    change e ((xK : W), g xK) = e ((x : W), gQ x)
    rw [hxeq]
    congr 1

theorem graphVertex_containment_iff
    (W H : Submodule F2 V) (h : IsCompl W H)
    {q ell : ℕ} (Q : transverseSpace q H)
    (K : GrVertex ell W) (g : (K : Submodule F2 W) →ₗ[F2] H) :
    (Q.1 : Submodule F2 V) ≤ (graphVertex W H h K g : Submodule F2 V) ↔
      ∃ hK : (trace W H h Q : Submodule F2 W) ≤ (K : Submodule F2 W),
        g.comp (Submodule.inclusion hK) = graphMap W H h Q := by
  let e := Submodule.prodEquivOfIsCompl W H h
  constructor
  · intro hQL
    have hpull : pullback W H h Q ≤ graphPullback W H h K g := by
      intro z hz
      exact Submodule.mem_comap.2 (hQL (Submodule.mem_comap.1 hz))
    have hK : (trace W H h Q : Submodule F2 W) ≤ K :=
      trace_le_of_pullback_le_graphPullback W H h Q K g hpull
    exact ⟨hK, (pullback_le_graphPullback_iff W H h Q K g hK).1 hpull⟩
  · rintro ⟨hK, hg⟩ x hx
    have hpull : pullback W H h Q ≤ graphPullback W H h K g :=
      (pullback_le_graphPullback_iff W H h Q K g hK).2 hg
    let z := e.symm x
    have hz : z ∈ pullback W H h Q := by
      change e z ∈ (Q.1 : Submodule F2 V)
      simpa [z] using hx
    have hz' : z ∈ graphPullback W H h K g := hpull hz
    change e z ∈ (graphVertex W H h K g : Submodule F2 V) at hz'
    simpa [z] using hz'

/-- The trace in `W` of an arbitrary subspace `L` of `V`: the projection of `L` to `W` along `H`. -/
def ambientTrace (W H : Submodule F2 V) (h : IsCompl W H)
    (L : Submodule F2 V) : Submodule F2 W :=
  LinearMap.range ((LinearMap.fst F2 W H).comp
    (Submodule.comap (Submodule.prodEquivOfIsCompl W H h).toLinearMap L).subtype)

theorem map_eq_range_graphLift (W H : Submodule F2 V) (h : IsCompl W H)
    (P : Submodule F2 (W × H)) (K : Submodule F2 W)
    (G : Submodule F2 (K × H)) (g : K →ₗ[F2] H)
    (hP : Submodule.map
        (K.subtype.prodMap (LinearMap.id : H →ₗ[F2] H)) G = P)
    (hG : G = LinearMap.graph g) :
    Submodule.map (Submodule.prodEquivOfIsCompl W H h).toLinearMap P =
      LinearMap.range (graphLift W H h K g) := by
  let e := Submodule.prodEquivOfIsCompl W H h
  let i := K.subtype.prodMap (LinearMap.id : H →ₗ[F2] H)
  let f := LinearMap.id.prod g
  rw [← hP, hG, LinearMap.graph_eq_range_prod]
  rw [← LinearMap.range_comp f i]
  rw [← LinearMap.range_comp (i.comp f) e.toLinearMap]
  rfl

theorem graphVertex_eq_of_pullback_graph
    (W H : Submodule F2 V) (h : IsCompl W H)
    {q : ℕ} (Q : GrVertex q V) (P : Submodule F2 (W × H))
    (K : GrVertex q W) (g : (K : Submodule F2 W) →ₗ[F2] H)
    (G : Submodule F2 (↥(K.1) × H))
    (hP : Submodule.map
        (K.1.subtype.prodMap (LinearMap.id : H →ₗ[F2] H)) G = P)
    (hG : G = LinearMap.graph g)
    (hQ : Submodule.map
        (Submodule.prodEquivOfIsCompl W H h).toLinearMap P =
      (Q : Submodule F2 V)) :
    graphVertex W H h K g = Q := by
  apply GrVertex.ext
  change LinearMap.range (graphLift W H h (K : Submodule F2 W) g) =
    (Q : Submodule F2 V)
  rw [← map_eq_range_graphLift W H h P (K.1) G g hP hG]
  exact hQ

theorem graphTrace_eq_ambient (W H : Submodule F2 V) (h : IsCompl W H)
    {q} (K : GrVertex q W) (g : (K : Submodule F2 W) →ₗ[F2] H) :
    ambientTrace W H h (graphVertex W H h K g : Submodule F2 V) =
      (K : Submodule F2 W) := by
  exact graphTrace_eq W H h K g

theorem graphRange_sup_eq_map_trace (W H : Submodule F2 V) (h : IsCompl W H)
    (K : Submodule F2 W) (g : K →ₗ[F2] H) :
    LinearMap.range (graphLift W H h K g) ⊔ H =
      K.map W.subtype ⊔ H := by
  apply le_antisymm
  · intro z hz
    rcases (Submodule.mem_sup).1 hz with ⟨x, hx, y, hy, hxy⟩
    rcases (LinearMap.mem_range).1 hx with ⟨k, hk⟩
    apply (Submodule.mem_sup).2
    refine ⟨W.subtype k, ?_, (g k : V) + y, ?_, ?_⟩
    · exact Submodule.mem_map_of_mem k.2
    · exact H.add_mem (g k).2 hy
    · rw [← hxy, ← hk]
      simp [graphLift]
      rw [add_assoc]
  · intro z hz
    rcases (Submodule.mem_sup).1 hz with ⟨x, hx, y, hy, hxy⟩
    rcases (Submodule.mem_map).1 hx with ⟨k, hk, hK⟩
    let k' : K := ⟨k, hk⟩
    apply (Submodule.mem_sup).2
    refine ⟨graphLift W H h K g k', ?_, (g k' : V) + y, ?_, ?_⟩
    · exact (LinearMap.mem_range).2 ⟨k', rfl⟩
    · exact H.add_mem (g k').2 hy
    · rw [← hxy, ← hK]
      simp [graphLift]
      rw [add_assoc (↑↑k' : V) ((g k' : H) : V) (((g k' : H) : V) + y)]
      rw [← add_assoc ((g k' : H) : V) ((g k' : H) : V) y]
      rw [add_self_eq_zero_of_f2, zero_add]

theorem trace_map_eq_sup_inf (W H : Submodule F2 V) (h : IsCompl W H)
    {q : ℕ} (Q : transverseSpace q H) :
    (trace W H h Q).map W.subtype =
      ((Q.1 : Submodule F2 V) ⊔ H) ⊓ W := by
  let k : Submodule F2 W := trace W H h Q
  let p : Submodule F2 (W × H) := pullback W H h Q
  let gdata : Submodule F2 (k × H) := restrictedPullback W H k p
  let g : k →ₗ[F2] H := graphMap W H h Q
  have hp : Submodule.map
      (k.subtype.prodMap (LinearMap.id : H →ₗ[F2] H)) gdata = p := by
    dsimp [gdata, k, p]
    exact restrictedPullback_map_eq W H (pullback W H h Q)
  have hg : gdata = LinearMap.graph g := by
    dsimp [gdata, g, k, p]
    exact graphMap_spec W H h Q
  have hmap : Submodule.map
      (Submodule.prodEquivOfIsCompl W H h).toLinearMap p =
        LinearMap.range (graphLift W H h k g) :=
    map_eq_range_graphLift W H h p k gdata g hp hg
  have hrange : LinearMap.range (graphLift W H h k g) =
      (Q.1 : Submodule F2 V) := by
    calc
      LinearMap.range (graphLift W H h k g) =
          Submodule.map
            (Submodule.prodEquivOfIsCompl W H h).toLinearMap p := hmap.symm
      _ = (Q.1 : Submodule F2 V) := pullback_map_eq W H h Q
  have hsup : LinearMap.range (graphLift W H h k g) ⊔ H =
      k.map W.subtype ⊔ H :=
    graphRange_sup_eq_map_trace W H h k g
  have hkleW : k.map W.subtype ≤ W := Submodule.map_subtype_le _ _
  have hWHlek : W ⊓ H ≤ k.map W.subtype := by
    rw [h.inf_eq_bot]
    exact bot_le
  change k.map W.subtype = _
  calc
    k.map W.subtype = (k.map W.subtype ⊔ H) ⊓ W :=
      (DKKMS.inf_sup_eq_self hWHlek hkleW).symm
    _ = (LinearMap.range (graphLift W H h k g) ⊔ H) ⊓ W := by
      rw [hsup]
    _ = ((Q.1 : Submodule F2 V) ⊔ H) ⊓ W := by
      rw [hrange]

theorem graphVertex_injective_of_trace (W H : Submodule F2 V) (h : IsCompl W H)
    {q : ℕ} (htrace : ∀ (K : GrVertex q W)
      (g : (K : Submodule F2 W) →ₗ[F2] H),
      ambientTrace W H h (graphVertex W H h K g : Submodule F2 V) =
        (K : Submodule F2 W)) : Function.Injective
      (fun s : Σ K : GrVertex q W, (K : Submodule F2 W) →ₗ[F2] H =>
        graphVertex W H h s.1 s.2) := by
  rintro ⟨K, g⟩ ⟨K', g'⟩ hEq
  have hsub :
      (graphVertex W H h K g : Submodule F2 V) =
        (graphVertex W H h K' g' : Submodule F2 V) :=
    congrArg (fun L : GrVertex q V => (L : Submodule F2 V)) hEq
  have hKsub : (K : Submodule F2 W) = (K' : Submodule F2 W) := by
    calc
      (K : Submodule F2 W) = ambientTrace W H h
          (graphVertex W H h K g : Submodule F2 V) :=
        (htrace K g).symm
      _ = ambientTrace W H h
          (graphVertex W H h K' g' : Submodule F2 V) := by
        rw [hsub]
      _ = (K' : Submodule F2 W) := htrace K' g'
  have hK : K = K' := GrVertex.ext hKsub
  subst K'
  have hg : g = g' := by
    apply LinearMap.ext
    intro x
    let e := Submodule.prodEquivOfIsCompl W H h
    have hx : graphLift W H h (K : Submodule F2 W) g x ∈
        (graphVertex W H h K g' : Submodule F2 V) := by
      rw [← hsub]
      exact ⟨x, rfl⟩
    rcases hx with ⟨y, hy⟩
    have hs := congrArg e.symm hy
    have hfirst := congrArg Prod.fst hs
    have hsecond := congrArg Prod.snd hs
    have hyx : y = x := by
      apply Subtype.ext
      simpa [graphLift, e] using hfirst
    have hval : g' y = g x := by
      simpa [graphLift, e] using hsecond
    have hval' : g' x = g x := by
      simpa [hyx] using hval
    exact hval'.symm
  exact Sigma.ext rfl (heq_of_eq hg)

theorem graphVertex_injective (W H : Submodule F2 V) (h : IsCompl W H)
    {q : ℕ} : Function.Injective
      (fun s : Σ K : GrVertex q W, (K : Submodule F2 W) →ₗ[F2] H =>
        graphVertex W H h s.1 s.2) := by
  exact graphVertex_injective_of_trace W H h
    (fun K g => graphTrace_eq_ambient W H h K g)

/-- The coordinates `(trace, graphMap)` of a transverse `q`-space. -/
def graphData (W H : Submodule F2 V) (h : IsCompl W H)
    {q} (Q : transverseSpace q H) :
    Σ K : GrVertex q W, (K : Submodule F2 W) →ₗ[F2] H :=
  ⟨traceVertex W H h Q, graphMap W H h Q⟩

/-- The transverse `q`-space with coordinates `(K, g)`: the graph of `g` over `K`. -/
def graphBackward (W H : Submodule F2 V) (h : IsCompl W H)
    {q : ℕ} (s : Σ K : GrVertex q W, (K : Submodule F2 W) →ₗ[F2] H) :
    transverseSpace q H :=
  ⟨graphVertex W H h s.1 s.2, by
    change LinearMap.range (graphLift W H h
        (s.1 : Submodule F2 W) s.2) ⊓ H = ⊥
    exact graphLift_transverse W H h (s.1 : Submodule F2 W) s.2⟩

theorem graphBackward_left_inv (W H : Submodule F2 V) (h : IsCompl W H)
    {q} (Q : transverseSpace q H) :
    graphBackward W H h (graphData W H h Q) = Q := by
  apply Subtype.ext
  exact graphVertex_eq_of_pullback_graph W H h Q.1
    (pullback W H h Q)
    (traceVertex W H h Q) (graphMap W H h Q)
    (restrictedPullback W H (trace W H h Q) (pullback W H h Q))
    (by
      change Submodule.map
        ((trace W H h Q).subtype.prodMap (LinearMap.id : H →ₗ[F2] H))
        (restrictedPullback W H (trace W H h Q) (pullback W H h Q)) =
        pullback W H h Q
      exact restrictedPullback_map_eq W H (pullback W H h Q))
    (graphMap_spec W H h Q)
    (pullback_map_eq W H h Q)

theorem graphBackward_injective (W H : Submodule F2 V) (h : IsCompl W H)
    {q : ℕ} : Function.Injective (graphBackward (q := q) W H h) := by
  intro s s' hss'
  have hgraph0 := congrArg
    (fun z : transverseSpace q H => z.1) hss'
  have hgraph : graphVertex W H h s.1 s.2 =
      graphVertex W H h s'.1 s'.2 := by
    simpa [graphBackward] using hgraph0
  exact (graphVertex_injective (q := q) W H h) hgraph

/-- `graphBackward` as an equivalence between pairs `(K, g)` and transverse `q`-spaces. -/
noncomputable def graphBackwardEquiv (W H : Submodule F2 V) (h : IsCompl W H)
    {q : ℕ} :
      (Σ K : GrVertex q W, (K : Submodule F2 W) →ₗ[F2] H) ≃
        transverseSpace q H :=
  (Equiv.ofBijective (graphBackward (q := q) W H h)
    ⟨graphBackward_injective (q := q) W H h, by
      intro Q
      exact ⟨graphData W H h Q,
        graphBackward_left_inv (q := q) W H h Q⟩⟩)

/-- The equivalence between transverse `q`-spaces and pairs `(K, g)` of a `q`-space `K` of `W`
and a linear map `g : K →ₗ H`; its inverse is `graphBackward`. -/
noncomputable def graphEquiv (W H : Submodule F2 V) (h : IsCompl W H)
    {q : ℕ} : transverseSpace q H ≃
      (Σ K : GrVertex q W, (K : Submodule F2 W) →ₗ[F2] H) :=
  (graphBackwardEquiv W H h).symm

/-- In graph coordinates, `Q ≤ L` holds iff the trace of `Q` lies in the trace of `L` and the
graph map of `L` restricts to that of `Q`. -/
theorem graphEquiv_containment_iff
    (W H : Submodule F2 V) (h : IsCompl W H)
    {q ell : ℕ} (Q : transverseSpace q H) (L : transverseSpace ell H) :
    (Q.1 : Submodule F2 V) ≤ L.1 ↔
      ∃ hK : (trace W H h Q : Submodule F2 W) ≤
          ((graphEquiv W H h L).1 : Submodule F2 W),
        (graphEquiv W H h L).2.comp (Submodule.inclusion hK) =
          graphMap W H h Q := by
  let K : GrVertex ell W := (graphEquiv W H h L).1
  let g : (K : Submodule F2 W) →ₗ[F2] H := (graphEquiv W H h L).2
  let e := Submodule.prodEquivOfIsCompl W H h
  have hback : graphBackward W H h (graphEquiv W H h L) = L := by
    change graphBackwardEquiv W H h
      ((graphBackwardEquiv W H h).symm L) = L
    exact (graphBackwardEquiv W H h).apply_symm_apply L
  have hgraph : graphVertex W H h K g = L.1 := by
    have hval := congrArg (fun z : transverseSpace ell H => z.1) hback
    simpa [K, g, graphBackward] using hval
  constructor
  · intro hQL
    have hpull : pullback W H h Q ≤ graphPullback W H h K g := by
      intro z hz
      change e z ∈ (graphVertex W H h K g : Submodule F2 V)
      rw [hgraph]
      exact (Submodule.mem_comap.2 ((Submodule.mem_comap.1 hz) |> hQL))
    have hK : (trace W H h Q : Submodule F2 W) ≤ K :=
      trace_le_of_pullback_le_graphPullback W H h Q K g hpull
    refine ⟨hK, ?_⟩
    exact (pullback_le_graphPullback_iff W H h Q K g hK).1 hpull
  · rintro ⟨hK, hg⟩
    have hpull : pullback W H h Q ≤ graphPullback W H h K g :=
      (pullback_le_graphPullback_iff W H h Q K g hK).2 hg
    intro x hx
    let z := e.symm x
    have hz : z ∈ pullback W H h Q := by
      change e z ∈ (Q.1 : Submodule F2 V)
      simpa [z] using hx
    have hz' : z ∈ graphPullback W H h K g := hpull hz
    change e z ∈ (graphVertex W H h K g : Submodule F2 V) at hz'
    rw [hgraph] at hz'
    simpa [z] using hz'

/-- Linear maps `K →ₗ H` extending a fixed `f : KQ →ₗ H`, for `KQ ≤ K` of dimensions `q ≤ ell`,
number `|H| ^ (ell - q)`. -/
theorem extensionMap_fiber_card
    [Finite V] [Module.Finite F2 V]
    (W H : Submodule F2 V)
    {q ell : ℕ} (KQ K : Submodule F2 W) (hK : KQ ≤ K)
    (hQrank : Module.finrank F2 KQ = q)
    (hKrank : Module.finrank F2 K = ell)
    (f : KQ →ₗ[F2] H) :
    Nat.card {g : K →ₗ[F2] H //
      g.comp (Submodule.inclusion hK) = f} =
      Nat.card H ^ (ell - q) := by
  let : Fintype V := Fintype.ofFinite V
  let : Fintype W := Fintype.ofFinite W
  let : Fintype H := Fintype.ofFinite H
  let : Fintype KQ := Fintype.ofFinite KQ
  let : Fintype K := Fintype.ofFinite K
  let : Fintype (K → H) := Fintype.ofFinite _
  let : Fintype (KQ → H) := Fintype.ofFinite _
  let : Fintype (K →ₗ[F2] H) := Fintype.ofInjective
    (fun f : K →ₗ[F2] H => (f : K → H)) (by
      intro f g hfg
      exact DFunLike.ext f g (fun x => congrFun hfg x))
  let : Fintype (KQ →ₗ[F2] H) := Fintype.ofInjective
    (fun f : KQ →ₗ[F2] H => (f : KQ → H)) (by
      intro f g hfg
      exact DFunLike.ext f g (fun x => congrFun hfg x))
  let r : (K →ₗ[F2] H) →ₗ[F2] (KQ →ₗ[F2] H) :=
    { toFun := fun g => g.comp (Submodule.inclusion hK)
      map_add' := by
        intro g₁ g₂
        ext x
        simp
      map_smul' := by
        intro c g
        ext x
        simp }
  have hrange : Function.Surjective r := by
    intro f
    obtain ⟨G, hG⟩ := LinearMap.exists_extend f
    refine ⟨G.comp K.subtype, ?_⟩
    apply LinearMap.ext
    intro x
    change G ((K.subtype.comp (Submodule.inclusion hK)) x) = f x
    rw [show K.subtype.comp (Submodule.inclusion hK) = KQ.subtype by
      apply LinearMap.ext
      intro x
      rfl]
    exact DFunLike.congr_fun hG x
  have hrange_top : r.range = ⊤ :=
    LinearMap.range_eq_top_of_surjective r hrange
  let : Fintype r.ker := Fintype.ofInjective
    (fun f : r.ker => (f : K →ₗ[F2] H)) (by
      intro f g hfg
      exact Subtype.ext hfg)
  let fiber := {g : K →ₗ[F2] H //
    g.comp (Submodule.inclusion hK) = f}
  have hdom : Module.finrank F2 (K →ₗ[F2] H) =
      ell * Module.finrank F2 H := by
    rw [Module.finrank_linearMap, hKrank]
  have hcod : Module.finrank F2 (KQ →ₗ[F2] H) =
      q * Module.finrank F2 H := by
    rw [Module.finrank_linearMap, hQrank]
  have hkernel : Module.finrank F2 r.ker =
      (ell - q) * Module.finrank F2 H := by
    have hrank := LinearMap.finrank_range_add_finrank_ker r
    rw [hrange_top, finrank_top, hdom, hcod] at hrank
    rw [Nat.sub_mul]
    omega
  have hcardker : Fintype.card r.ker =
      Fintype.card F2 ^ Module.finrank F2 r.ker :=
    Module.card_eq_pow_finrank (K := F2) (V := r.ker)
  have hcardH : Fintype.card H =
      Fintype.card F2 ^ Module.finrank F2 H :=
    Module.card_eq_pow_finrank
  have hcardF2 : Fintype.card F2 = 2 := by decide
  have hfiber : Nat.card fiber = Fintype.card r.ker := by
    let ar := r.toAddMonoidHom
    have har : Function.Surjective ar := hrange
    let e := AddMonoidHom.fiberEquivKerOfSurjective har f
    have e' : fiber ≃ r.ker :=
      e.trans (Equiv.subtypeEquivRight (by
        intro g
        rfl))
    exact (Nat.card_congr e').trans Nat.card_eq_fintype_card
  change Nat.card fiber = Nat.card H ^ (ell - q)
  rw [hfiber, Nat.card_eq_fintype_card,
    hcardker, hkernel, hcardH, hcardF2]
  have hmul : (ell - q) * Module.finrank F2 H =
      Module.finrank F2 H * (ell - q) := Nat.mul_comm _ _
  rw [hmul, pow_mul]

open Boolean Grassmann
open Classical in
/-- For a transverse `q`-space `Q` and `q ≤ ell ≤ dim W`, the average of `φ` over the traces of
the transverse `ell`-spaces containing `Q` equals the average of `φ` over the `ell`-spaces of `W`
containing the trace of `Q`. -/
theorem avgOn_transverseZoom_trace_eq
    [Finite V] [Module.Finite F2 V]
    (W H : Submodule F2 V) (h : IsCompl W H)
    {q ell : ℕ} (Q : transverseSpace q H)
    (hqell : q ≤ ell) (hellW : ell ≤ Module.finrank F2 W)
    (φ : GrVertex ell W → ℝ) :
    Probability.avgOn
        ((Finset.univ : Finset (transverseSpace ell H)).filter fun L =>
          (Q.1 : Submodule F2 V) ≤ L.1)
        (fun L => φ (traceVertex W H h L)) =
      Probability.avgOn
        (zoom ell (traceVertex W H h Q : Submodule F2 W)
          (⊤ : Submodule F2 W)) φ := by
  let : Fintype V := Fintype.ofFinite V
  let : Fintype W := Fintype.ofInjective (fun x : W => (x : V)) (by
    intro x y hxy
    exact Subtype.ext hxy)
  let : Fintype H := Fintype.ofInjective (fun x : H => (x : V)) (by
    intro x y hxy
    exact Subtype.ext hxy)
  let : Fintype (GrVertex ell W) := Fintype.ofFinite _
  let : Fintype (GrVertex q W) := Fintype.ofFinite _
  let : Fintype (transverseSpace ell H) := Fintype.ofFinite _
  let : ∀ K : GrVertex ell W, Fintype (K.1 → H) := fun K =>
    Fintype.ofFinite _
  let : ∀ K : GrVertex ell W,
      Fintype ((K : Submodule F2 W) →ₗ[F2] H) :=
    fun K => Fintype.ofInjective
      (fun f : K.1 →ₗ[F2] H => (f : K.1 → H)) (by
        intro f g hfg
        exact DFunLike.ext f g (fun x => congrFun hfg x))
  let KQ : Submodule F2 W := trace W H h Q
  let gQ : KQ →ₗ[F2] H := graphMap W H h Q
  let T : Finset (transverseSpace ell H) :=
    (Finset.univ : Finset (transverseSpace ell H)).filter fun L =>
      (Q.1 : Submodule F2 V) ≤ L.1
  let S : Finset (GrVertex ell W) :=
    zoom ell KQ (⊤ : Submodule F2 W)
  let A := {L : transverseSpace ell H // (Q.1 : Submodule F2 V) ≤ L.1}
  let SigmaType :=
    Σ K : GrVertex ell W, (K : Submodule F2 W) →ₗ[F2] H
  let SigmaT := {s : SigmaType //
    (Q.1 : Submodule F2 V) ≤ graphVertex W H h s.1 s.2}
  let Base := {K : GrVertex ell W // KQ ≤ (K : Submodule F2 W)}
  let Fiber : Base → Type _ := fun K =>
    {g : (K.1 : Submodule F2 W) →ₗ[F2] H //
      g.comp (Submodule.inclusion K.2) = gQ}
  let SigmaExt := Σ K : Base, Fiber K
  let : Fintype A := Fintype.ofFinite _
  let : Fintype SigmaType := Fintype.ofFinite _
  let : Fintype SigmaT := Fintype.ofFinite _
  let : Fintype Base := Fintype.ofFinite _
  let : ∀ K : Base, Fintype (Fiber K) := fun K =>
    Fintype.ofInjective (fun g : Fiber K => (g.1)) (by
      intro f g hfg
      exact Subtype.ext hfg)
  let : ∀ K : Base, Nonempty (Fiber K) := fun K => by
    obtain ⟨G, hG⟩ := LinearMap.exists_extend gQ
    refine ⟨⟨G.comp (K.1 : Submodule F2 W).subtype, ?_⟩⟩
    apply LinearMap.ext
    intro x
    change G (((K.1 : Submodule F2 W).subtype.comp
      (Submodule.inclusion K.2)) x) = gQ x
    rw [show (K.1 : Submodule F2 W).subtype.comp
        (Submodule.inclusion K.2) = KQ.subtype by
      apply LinearMap.ext
      intro x
      rfl]
    exact DFunLike.congr_fun hG x
  have hKQrank : Module.finrank F2 KQ = q := by
    dsimp [KQ]
    exact (traceVertex W H h Q).2
  have hBase : Nonempty Base := by
    have htop : ell ≤ Module.finrank F2 (⊤ : Submodule F2 W) := by
      simpa [finrank_top] using hellW
    obtain ⟨K, hK⟩ := zoom_nonempty (Q := KQ)
      (W := (⊤ : Submodule F2 W)) le_top
      (by simpa [hKQrank] using hqell) htop
    exact ⟨⟨K, (mem_zoom.1 hK).1⟩⟩
  let fiberCard : ℕ := Nat.card H ^ (ell - q)
  have hcardFiber : ∀ K : Base, Fintype.card (Fiber K) = fiberCard := by
    intro K
    have hcard := extensionMap_fiber_card W H KQ (K.1 : Submodule F2 W)
      K.2 hKQrank K.1.2 gQ
    simpa [Fiber, fiberCard, Nat.card_eq_fintype_card] using hcard
  have hfiberPos : 0 < fiberCard := by
    dsimp [fiberCard]
    exact pow_pos (Nat.card_pos) _
  have hgraphEquiv : ∀ L : transverseSpace ell H,
      graphVertex W H h (graphEquiv W H h L).1 (graphEquiv W H h L).2 = L.1 := by
    intro L
    have hback : graphBackward W H h (graphEquiv W H h L) = L := by
      change graphBackwardEquiv W H h
        ((graphBackwardEquiv W H h).symm L) = L
      exact (graphBackwardEquiv W H h).apply_symm_apply L
    have hval := congrArg (fun z : transverseSpace ell H => z.1) hback
    simpa [graphBackward] using hval
  have htrace : ∀ L : transverseSpace ell H,
      (graphEquiv W H h L).1 = traceVertex W H h L := by
    intro L
    have hback : graphBackward W H h (graphEquiv W H h L) = L := by
      change graphBackwardEquiv W H h
        ((graphBackwardEquiv W H h).symm L) = L
      exact (graphBackwardEquiv W H h).apply_symm_apply L
    have hdata : graphEquiv W H h L = graphData W H h L := by
      apply (graphBackward_injective (q := ell) W H h)
      exact hback.trans (graphBackward_left_inv W H h L).symm
    exact congrArg (fun s => s.1) hdata
  let eT : A ≃ {L : transverseSpace ell H // L ∈ T} :=
    { toFun := fun L => ⟨L.1, by
          simp [T, L.2]⟩
      invFun := fun L => ⟨L.1, by
        have hL : L.1 ∈
            ((Finset.univ : Finset (transverseSpace ell H)).filter fun L =>
              (Q.1 : Submodule F2 V) ≤ L.1) := by
          simp [T]
        exact (Finset.mem_filter.1 hL).2⟩
      left_inv := by
        intro L
        rfl
      right_inv := by
        intro L
        rfl }
  let eG : A ≃ SigmaT :=
    Equiv.subtypeEquiv (graphEquiv W H h) (fun L => by
      change (Q.1 : Submodule F2 V) ≤ L.1 ↔
        (Q.1 : Submodule F2 V) ≤
          graphVertex W H h (graphEquiv W H h L).1
            (graphEquiv W H h L).2
      rw [hgraphEquiv L])
  let eST : SigmaT ≃ SigmaExt :=
    { toFun := fun s => by
        let hdata :=
          (graphVertex_containment_iff W H h Q s.1.1 s.1.2).1 s.2
        let hK := Classical.choose hdata
        exact ⟨⟨s.1.1, by simpa [KQ] using hK⟩,
          ⟨s.1.2, by simpa [gQ] using (Classical.choose_spec hdata)⟩⟩
      invFun := fun s =>
        ⟨⟨s.1.1, s.2.1⟩,
          (graphVertex_containment_iff W H h Q s.1.1 s.2.1).2
            ⟨by simpa [KQ] using s.1.2, by simpa [gQ] using s.2.2⟩⟩
      left_inv := by
        rintro ⟨⟨_, _⟩, _⟩
        rfl
      right_inv := by
        rintro ⟨⟨_, _⟩, ⟨_, _⟩⟩
        rfl }
  let eBase : Base ≃ {K : GrVertex ell W // K ∈ S} :=
    { toFun := fun K => ⟨K.1, by
          exact mem_zoom.2 ⟨K.2, le_top⟩⟩
      invFun := fun K => ⟨K.1, (mem_zoom.1 K.2).1⟩
      left_inv := by
        intro K
        rfl
      right_inv := by
        intro K
        rfl }
  have hTavg :
      Probability.avgOn T (fun L => φ (traceVertex W H h L)) =
        Probability.avg (fun L : A => φ (traceVertex W H h L.1)) := by
    symm
    simpa [eT, T] using
      (avg_eq_avgOn_of_equiv eT (fun L => φ (traceVertex W H h L)))
  have hGavg :
      Probability.avg (fun L : A => φ (traceVertex W H h L.1)) =
        Probability.avg (fun s : SigmaT => φ s.1.1) := by
    calc
      Probability.avg (fun L : A => φ (traceVertex W H h L.1)) =
          Probability.avg (fun L : A => φ (graphEquiv W H h L.1).1) := by
        apply congrArg Probability.avg
        funext L
        rw [htrace L.1]
      _ = Probability.avg (fun s : SigmaT => φ s.1.1) := by
        have he := avg_comp_equiv eG (fun s : SigmaT => φ s.1.1)
        calc
          Probability.avg (fun L : A => φ (graphEquiv W H h L.1).1) =
              Probability.avg (fun L : A => φ (eG L).1.1) := by
            apply congrArg Probability.avg
            funext L
            rfl
          _ = Probability.avg (fun s : SigmaT => φ s.1.1) := he
  have hSTavg :
      Probability.avg (fun s : SigmaT => φ s.1.1) =
        Probability.avg (fun s : SigmaExt => φ s.1.1) := by
    simpa [eST] using
      (avg_comp_equiv eST (fun s : SigmaExt => φ s.1.1))
  have hExtavg :
      Probability.avg (fun s : SigmaExt => φ s.1.1) =
        Probability.avg (fun K : Base =>
          Probability.avg (fun _ : Fiber K => φ K.1)) := by
    simpa [SigmaExt] using
      (Probability.avg_sigma_eq_avg_avg_of_card_eq fiberCard hcardFiber hfiberPos
        (fun K g => φ K.1))
  have hInner :
      Probability.avg (fun K : Base => Probability.avg (fun _ : Fiber K => φ K.1)) =
        Probability.avg (fun K : Base => φ K.1) := by
    apply congrArg Probability.avg
    funext K
    exact Probability.avg_const _
  have hBaseavg :
      Probability.avg (fun K : Base => φ K.1) = Probability.avgOn S φ := by
    calc
      Probability.avg (fun K : Base => φ K.1) =
          Probability.avg (fun K : Base => φ (eBase K).1) := by
        apply congrArg Probability.avg
        funext K
        rfl
      _ = Probability.avgOn S φ := by
        simpa [eBase, S] using (avg_eq_avgOn_of_equiv eBase φ)
  calc
    Probability.avgOn
          ((Finset.univ : Finset (transverseSpace ell H)).filter fun L =>
            (Q.1 : Submodule F2 V) ≤ L.1)
        (fun L => φ (traceVertex W H h L)) =
        Probability.avgOn T (fun L => φ (traceVertex W H h L)) := by
          rfl
    _ = Probability.avg (fun L : A => φ (traceVertex W H h L.1)) := hTavg
    _ = Probability.avg (fun s : SigmaT => φ s.1.1) := hGavg
    _ = Probability.avg (fun s : SigmaExt => φ s.1.1) := hSTavg
    _ = Probability.avg (fun K : Base =>
          Probability.avg (fun _ : Fiber K => φ K.1)) := hExtavg
    _ = Probability.avg (fun K : Base => φ K.1) := hInner
    _ = Probability.avgOn S φ := hBaseavg

/-- The trace of a uniformly random transverse `q`-space is a uniformly random `q`-space of `W`:
averaging `φ ∘ traceVertex` over `transverseSpace q H` gives the average of `φ`, provided `W`
has a `q`-dimensional subspace. -/
theorem avg_trace_eq_avg
    {V : Type u} [AddCommGroup V] [Module F2 V] [Finite V]
    [Module.Finite F2 V]
    (W H : Submodule F2 V) (h : IsCompl W H)
    {q} (hK : Nonempty (GrVertex q W))
    (φ : GrVertex q W → ℝ) :
    Probability.avg (fun Q : transverseSpace q H =>
      φ (traceVertex W H h Q)) = Probability.avg φ := by
  classical
  let : Fintype V := Fintype.ofFinite V
  let : Fintype W := Fintype.ofInjective (fun x : W => (x : V)) (by
    intro x y hxy
    exact Subtype.ext hxy)
  let : Fintype H := Fintype.ofInjective (fun x : H => (x : V)) (by
    intro x y hxy
    exact Subtype.ext hxy)
  let : Fintype (GrVertex q V) := Fintype.ofFinite _
  let : Fintype (GrVertex q W) := Fintype.ofFinite _
  let : Nonempty (GrVertex q W) := hK
  let : ∀ K : GrVertex q W, Fintype ((K : Submodule F2 W) →ₗ[F2] H) :=
    fun K => Fintype.ofInjective
      (fun f : K.1 →ₗ[F2] H => (f : K.1 → H))
      DFunLike.coe_injective
  let : ∀ K : GrVertex q W,
      Nonempty ((K : Submodule F2 W) →ₗ[F2] H) := fun _ => ⟨0⟩
  have hcard : ∀ K : GrVertex q W,
      Fintype.card ((K : Submodule F2 W) →ₗ[F2] H) = Fintype.card H ^ q := by
    intro K
    let b := Module.finBasis F2 K.1
    let e : ((K : Submodule F2 W) →ₗ[F2] H) ≃
        (Fin (Module.finrank F2 K.1) → H) :=
      (b.constr F2 (M' := H)).toEquiv.symm
    have hc := Fintype.card_congr e
    simpa [K.2, Fintype.card_fun, Fintype.card_fin] using hc
  calc
    Probability.avg (fun Q : transverseSpace q H =>
        φ (traceVertex W H h Q)) =
        Probability.avg (fun s : Σ K : GrVertex q W,
          (K : Submodule F2 W) →ₗ[F2] H => φ s.1) := by
      have htrace : ∀ Q : transverseSpace q H,
          (graphEquiv W H h Q).1 = traceVertex W H h Q := by
        intro Q
        have hback : graphBackward (q := q) W H h
            (graphEquiv W H h Q) = Q := by
          change graphBackwardEquiv W H h
              ((graphBackwardEquiv W H h).symm Q) = Q
          exact (graphBackwardEquiv W H h).apply_symm_apply Q
        have hdata : graphEquiv W H h Q = graphData W H h Q :=
          (graphBackward_injective (q := q) W H h)
            (hback.trans (graphBackward_left_inv W H h Q).symm)
        exact congrArg Sigma.fst hdata
      have he := avg_comp_equiv (graphEquiv W H h)
        (fun s : Σ K : GrVertex q W,
          (K : Submodule F2 W) →ₗ[F2] H => φ s.1)
      calc
        Probability.avg (fun Q : transverseSpace q H =>
            φ (traceVertex W H h Q)) =
            Probability.avg (fun Q : transverseSpace q H =>
              φ ((graphEquiv W H h Q).1)) := by
          apply congrArg Probability.avg
          funext Q
          rw [htrace Q]
        _ = Probability.avg (fun s : Σ K : GrVertex q W,
            (K : Submodule F2 W) →ₗ[F2] H => φ s.1) := he
    _ = Probability.avg (fun K : GrVertex q W =>
        Probability.avg (fun _ : (K : Submodule F2 W) →ₗ[F2] H => φ K)) := by
      exact Probability.avg_sigma_eq_avg_avg_of_card_eq
        (Fintype.card H ^ q) hcard (by positivity)
        (fun K _ => φ K)
    _ = Probability.avg φ := by
      apply congrArg Probability.avg
      funext K
      exact Probability.avg_const (φ K)

end TransverseFibers
end UniqueGames.KMS
