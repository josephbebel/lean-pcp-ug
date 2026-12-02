import Expanders.ZigZag.Base.AffinePlane
import Expanders.ZigZag.Connectivity

/-!
# Connectivity and non-bipartiteness of the affine-plane base expander

This file proves the two structural facts about the affine-plane graph `AP_q =
affinePlane F` (§5.1 of Reingold–Vadhan–Wigderson (RVW), "Entropy waves, the zig-zag graph
product, and new constant-degree expanders") that the zig-zag iteration needs from
its base graph, in addition to the spectral bound `lambda2_affinePlane_le` proved in
`Expanders.ZigZag.Base.AffinePlane`:

* `affinePlane_isIrreducible` — strong dart-connectivity (the converted adjacency matrix is
  irreducible);
* `affinePlane_sqConnPreserved` — the parity / non-bipartiteness property `SqConnPreserved`
  (every dart-walk lifts to a square walk).

## The line picture

The dart-neighbours of `(a,b)` are exactly the points of the line
`L_{a,b} = {(c, a·c − b) : c ∈ F}` (`apRotPair_fst_eq`, `cmapEquiv` is a bijection of the
first coordinate).  We record this as `dartAdj_affinePlane_iff`:
`DartAdj (affinePlane F) (a,b) (c,d) ↔ d = a·c − b`.

Connectivity then follows from elementary affine geometry: two vertices `(a,b)`, `(a',b')`
with `a ≠ a'` have lines that meet in a single common point (a common dart-neighbour),
giving a 2-step dart-walk; when `a = a'` we pass through a vertex of slope `a + 1`.

Non-bipartiteness is supplied by the self-loop at `(0,0)` (the label `t = 0` fixes it),
which is a length-1 odd closed walk reachable from every vertex by connectivity.
-/

open scoped BigOperators

namespace Expanders.ZigZag

section AffinePlaneConn

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

local notation "q" => Fintype.card F

/-! ## The dart-adjacency of the affine plane is the line relation -/

/-- **Dart-adjacency of `AP_q` is the line membership relation.**
`DartAdj (affinePlane F) (a,b) (c,d)` holds iff `(c,d)` lies on the line
`L_{a,b} = {(x,y) : y = a·x − b}`, i.e. iff `d = a·c − b`. -/
theorem dartAdj_affinePlane_iff (a b c d : F) :
    DartAdj (affinePlane (F := F)) (a, b) (c, d) ↔ d = a * c - b := by
  constructor
  · rintro ⟨i, hi⟩
    rw [affinePlane_rot_fst, apRotPair_fst_eq] at hi
    rw [Prod.mk.injEq] at hi
    obtain ⟨hc, hd⟩ := hi
    rw [← hc, ← hd]
  · intro hd
    -- pick the field label `t` with `cmap a t = c`, then `i = equivFin t`
    refine ⟨Fintype.equivFin F ((cmapEquiv a).symm c), ?_⟩
    rw [affinePlane_rot_fst, Equiv.symm_apply_apply, apRotPair_fst_eq]
    have hcm : cmap a ((cmapEquiv a).symm c) = c := by
      rw [← cmapEquiv_apply]; exact (cmapEquiv a).apply_symm_apply c
    rw [hcm, Prod.mk.injEq]
    exact ⟨rfl, by rw [hd]⟩

/-- `(a,b)` is dart-adjacent to every point on its own line `L_{a,b}`. -/
theorem dartAdj_affinePlane_line (a b c : F) :
    DartAdj (affinePlane (F := F)) (a, b) (c, a * c - b) :=
  (dartAdj_affinePlane_iff a b c (a * c - b)).mpr rfl

/-! ## The self-loop at `(0,0)` -/

/-- **Self-loop at the origin.**  The vertex `(0,0)` has a dart-self-loop: the line
`L_{0,0} = {(x, 0)}` passes through `(0,0)` (label `t = 0` fixes `(0,0)`). -/
theorem affinePlane_selfLoop_origin :
    DartAdj (affinePlane (F := F)) (0, 0) (0, 0) := by
  have h := dartAdj_affinePlane_line (F := F) 0 0 0
  simpa using h

/-- **`AP_q` has a self-loop at the origin** (existence form). -/
theorem affinePlane_selfLoop :
    ∃ v : F × F, DartAdj (affinePlane (F := F)) v v :=
  ⟨(0, 0), affinePlane_selfLoop_origin⟩

/-! ## Strong connectivity via the line geometry -/

/-- **Common neighbour when the slopes differ.**  If `a ≠ a'`, the lines `L_{a,b}` and
`L_{a',b'}` meet in exactly one point, the common dart-neighbour
`c = (b − b')/(a − a')`, `d = a·c − b`.  This yields a 2-step dart-walk
`(a,b) → (c,d) → (a',b')`. -/
theorem dartReaches_affinePlane_of_slope_ne {a b a' b' : F} (haa : a ≠ a') :
    DartReaches (affinePlane (F := F)) (a, b) (a', b') := by
  -- solve `a·c − b = a'·c − b'`, i.e. `(a − a')·c = b − b'`.
  have hane : a - a' ≠ 0 := sub_ne_zero.mpr haa
  set c : F := (b - b') / (a - a') with hc
  set d : F := a * c - b with hd
  -- the common point lies on both lines
  have h1 : DartAdj (affinePlane (F := F)) (a, b) (c, d) :=
    (dartAdj_affinePlane_iff a b c d).mpr rfl
  have hd' : d = a' * c - b' := by
    -- `(a − a')·c = b − b'` ⟹ `a·c − b = a'·c − b'`
    have hkey : (a - a') * c = b - b' := by
      rw [hc]; field_simp
    rw [hd]; linear_combination hkey
  have h2 : DartAdj (affinePlane (F := F)) (c, d) (a', b') := by
    rw [dartAdj_affinePlane_iff]
    -- `(c,d)` is adjacent to `(a',b')` iff `b' = c·a' − d`, which follows from `d = a'·c − b'`.
    rw [hd']; ring
  exact Relation.TransGen.trans (Relation.TransGen.single h1) (Relation.TransGen.single h2)

/-- **Strong dart-connectivity of `AP_q`.**  Any vertex reaches any other: if the slopes
differ, a single common neighbour gives a 2-step walk; if the slopes agree, the walk passes
through a vertex of a different slope (`a + 1`). -/
theorem affinePlane_dartReaches (v w : F × F) :
    DartReaches (affinePlane (F := F)) v w := by
  obtain ⟨a, b⟩ := v
  obtain ⟨a', b'⟩ := w
  by_cases haa : a = a'
  · -- same slope: detour through a vertex of slope `a + 1`.
    subst haa
    have hne1 : a ≠ a + 1 := by
      intro h
      have : (1 : F) = 0 := by linear_combination -h
      exact one_ne_zero this
    -- `(a,b) → (a+1, 0) → (a,b')`
    have step1 : DartReaches (affinePlane (F := F)) (a, b) (a + 1, 0) :=
      dartReaches_affinePlane_of_slope_ne hne1
    have step2 : DartReaches (affinePlane (F := F)) (a + 1, 0) (a, b') :=
      dartReaches_affinePlane_of_slope_ne (Ne.symm hne1)
    exact Relation.TransGen.trans step1 step2
  · exact dartReaches_affinePlane_of_slope_ne haa

/-! ## Irreducibility and `SqConnPreserved` -/

/-- **Irreducibility of the converted affine-plane graph.**  From strong dart-connectivity
(`affinePlane_dartReaches`) via `isIrreducible_iff_dartReaches`. -/
theorem affinePlane_isIrreducible [Nonempty F] :
    (toConstraintGraph (affinePlane (F := F))).adjCountMatrix.IsIrreducible := by
  rw [isIrreducible_iff_dartReaches]
  exact affinePlane_dartReaches

/-- **Lifting a `G`-walk into a self-loop to a `sq G`-walk.**  If `x` reaches `v₀` in `G` and
`v₀` carries a `G`-self-loop, then `x` reaches `v₀` in `sq G`.  By `dartReaches_sq_parity`, a
`G`-walk is either a `sq G`-walk (even length) or a `sq G`-walk-or-stay `x → m` followed by one
edge `m → v₀` (odd length); in the odd case that edge and the self-loop `v₀ → v₀` form a single
`sq G`-edge `m → v₀`.  This holds for every `RotationGraph`; it is used for the affine-plane
base graph. -/
theorem sqReaches_to_selfLoop {V : Type*} [Fintype V] [DecidableEq V] {D : ℕ}
    (G : RotationGraph V D) {x v₀ : V}
    (hloop : DartAdj G v₀ v₀) (hx : DartReaches G x v₀) :
    DartReaches (sq G) x v₀ := by
  rcases dartReaches_sq_parity G hx with hsq | ⟨m, hm, hmv⟩
  · exact hsq
  · -- pending edge `m → v₀`; pair it with the self-loop `v₀ → v₀` into a `sq`-edge `m → v₀`.
    have hsqStep : DartAdj (sq G) m v₀ := (dartAdj_sq_iff G m v₀).mpr ⟨v₀, hmv, hloop⟩
    rcases hm with rfl | hwalk
    · exact Relation.TransGen.single hsqStep
    · exact Relation.TransGen.tail hwalk hsqStep

/-- **`AP_q` satisfies the parity / non-bipartiteness property `SqConnPreserved`.**
Every dart-walk lifts to a square walk: the self-loop at the origin
(`affinePlane_selfLoop_origin`) is an odd closed walk reachable from every vertex by
connectivity, which removes the parity obstruction via `sqReaches_of_reaches_oddLoop`.
The two even halves of the odd loop are the `sq`-walks `b → (0,0)` and `(0,0) → b`, built by
`sqReaches_to_selfLoop` (using the origin self-loop) and `dartReaches_sq_symm`. -/
theorem affinePlane_sqConnPreserved :
    SqConnPreserved (affinePlane (F := F)) := by
  intro a b hab
  refine sqReaches_of_reaches_oddLoop (affinePlane (F := F)) hab ?_
  -- the odd closed walk at `b`: `b →(sq) (0,0) →(edge) (0,0) →(sq) b`.
  have hb0 : DartReaches (sq (affinePlane (F := F))) b (0, 0) :=
    sqReaches_to_selfLoop (affinePlane (F := F)) affinePlane_selfLoop_origin
      (affinePlane_dartReaches b (0, 0))
  exact ⟨(0, 0), (0, 0), hb0, affinePlane_selfLoop_origin,
    dartReaches_sq_symm (affinePlane (F := F)) hb0⟩

end AffinePlaneConn

end Expanders.ZigZag
