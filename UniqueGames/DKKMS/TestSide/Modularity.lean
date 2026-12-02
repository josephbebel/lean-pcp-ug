import UniqueGames.DKKMS.AgreementTest.Occurrence

/-!
# The test-side lemma, step (c): passing from `W` to `W ⊔ H`

The last counting ingredient of `maximal_respects_sideCondition`, the test-side lemma of Section
3.5 of Dinur–Khot–Kindler–Minzer–Safra (DKKMS), "Towards a proof of the 2-to-1 Games
Conjecture?".  Once `g` agrees with the side condition on `H' = W ⊓ H`, the argument forms the
extension `g̃` on `W̃ = W ⊔ H` and shows that `(g̃, W̃)` occurs.  This contradicts maximality,
since `W < W̃` whenever `H ≰ W`.

There are two ingredients, of different kinds.

**Lattice.**  A subspace between `H` and `W̃` is recovered from its trace on `W`:
`(Y ⊓ W) ⊔ H = Y` (`sup_inf_eq_self`).  This is the modular law of the submodule lattice.  It makes
the classes inside `W` and the classes inside `W ⊔ H` the same index set.

**Invariance.**  On a class, the function that invariance supplies is the `(H,h)`-extension of the
table's value (`classFun_eq_extend`).  This transfers agreement: if `F[L] = g|_L` for one member
`L` of a class disjoint from `H`, then `F[L'] = g̃|_{L'}` for every member `L'`, because both sides
are the unique linear function on `L ⊔ H` restricting to `g` on `L` and to `h` on `H`.

So the good set upstairs is a union of whole classes, and no member-by-member correspondence
between the two windows is needed.  The two windows still have to be compared in size: in
`le_agrWith_sup` the window grows by at most `2^{s(ℓ-q+1)}` and the good set by at least
`2^{s(ℓ-q)}`, so the shares differ by a factor `2^s`.

The file also constructs the glued function on `W ⊔ H` from functions on `W` and on `H` that agree
on `W ⊓ H` (`exists_glue`).
-/

noncomputable section

namespace UniqueGames.DKKMS
open Grassmann

open Boolean Grassmann Boolean Grassmann

universe u

variable {V : Type u} [AddCommGroup V] [Module F2 V] [Finite V] [Module.Finite F2 V]
variable {ell : ℕ}

/-! ## The modular law -/

omit [Finite V] [Module.Finite F2 V] in
/-- A subspace between `H` and `W ⊔ H` is recovered from its trace on `W`: `(Y ⊓ W) ⊔ H = Y`. -/
theorem sup_inf_eq_self {H W Y : Submodule F2 V} (hHY : H ≤ Y) (hYWH : Y ≤ W ⊔ H) :
    (Y ⊓ W) ⊔ H = Y := by
  have hmod : (H ⊔ W) ⊓ Y = H ⊔ (W ⊓ Y) := sup_inf_assoc_of_le W hHY
  have htop : (H ⊔ W) ⊓ Y = Y := inf_eq_right.2 (le_trans hYWH (le_of_eq (sup_comm W H)))
  rw [htop] at hmod
  rw [inf_comm, sup_comm]
  exact hmod.symm

omit [Finite V] [Module.Finite F2 V] in
/-- A subspace `Y` with `W ⊓ H ≤ Y ≤ W` is recovered from the class it spans: `(Y ⊔ H) ⊓ W = Y`. -/
theorem inf_sup_eq_self {H W Y : Submodule F2 V} (hHY : W ⊓ H ≤ Y) (hYW : Y ≤ W) :
    (Y ⊔ H) ⊓ W = Y := by
  have hmod : (Y ⊔ H) ⊓ W = Y ⊔ (H ⊓ W) := sup_inf_assoc_of_le H hYW
  rw [hmod, inf_comm]
  exact sup_eq_left.2 hHY

omit [Finite V] [Module.Finite F2 V] in
/-- The trace of a class on `W` meets `H` in `W ⊓ H`, independently of the class. -/
theorem inf_inf_eq {H W Y : Submodule F2 V} (hHY : H ≤ Y) :
    (Y ⊓ W) ⊓ H = W ⊓ H := by
  rw [inf_assoc, inf_comm W H, ← inf_assoc, inf_eq_right.2 hHY]

omit [Finite V] in
/-- For `H ≤ Y ≤ W ⊔ H`, `dim Y + dim (W ⊓ H) = dim (Y ⊓ W) + dim H`. -/
theorem finrank_class {H W Y : Submodule F2 V} (hHY : H ≤ Y) (hYWH : Y ≤ W ⊔ H) :
    Module.finrank F2 Y + Module.finrank F2 (W ⊓ H : Submodule F2 V)
      = Module.finrank F2 (Y ⊓ W : Submodule F2 V) + Module.finrank F2 H := by
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq (Y ⊓ W) H
  rw [sup_inf_eq_self hHY hYWH, inf_inf_eq hHY] at hsum
  exact hsum

/-! ## `W < W ⊔ H`

The contradiction with maximality needs the containment to be strict, which holds exactly when
`H ≰ W`.
-/

omit [Finite V] [Module.Finite F2 V] in
theorem lt_sup_of_not_le {H W : Submodule F2 V} (h : ¬ H ≤ W) : W < W ⊔ H :=
  lt_of_le_of_ne le_sup_left fun heq => h (le_trans le_sup_right (le_of_eq heq.symm))

omit [Finite V] in
/-- If `H ≰ W`, then `dim W < dim (W ⊔ H)`. -/
theorem finrank_lt_of_not_le {H W : Submodule F2 V} (h : ¬ H ≤ W) :
    Module.finrank F2 W < Module.finrank F2 (W ⊔ H : Submodule F2 V) :=
  Submodule.finrank_lt_finrank_of_lt (lt_sup_of_not_le h)

/-! ## Gluing along a shared trace

`extend` builds a function on `L ⊔ H` only when `L ⊓ H = ⊥`.  The conclusion of the test-side
lemma needs a function on `W ⊔ H`, where `W ⊓ H` is in general nonzero.  This is the subspace
`H' = W ⊓ H` of the first half of the argument, which makes `g` and `h` agree there so that the
glued function exists.

The construction splits off a complement `C` of `W ⊓ H` inside `H`.  Then `W ⊓ C = ⊥` and
`W ⊔ C = W ⊔ H`, so `extend` applies.
-/

omit [Finite V] [Module.Finite F2 V] in
/-- There is a complement `C` of `W ⊓ H` inside `H`: `C ≤ H`, `(W ⊓ H) ⊔ C = H` and
`(W ⊓ H) ⊓ C = ⊥`. -/
theorem exists_compl_inf {W H : Submodule F2 V} :
    ∃ C : Submodule F2 V, C ≤ H ∧ (W ⊓ H) ⊔ C = H ∧ (W ⊓ H) ⊓ C = ⊥ := by
  obtain ⟨D, hD⟩ := Submodule.exists_isCompl (Submodule.comap H.subtype (W ⊓ H))
  have hmap : (Submodule.comap H.subtype (W ⊓ H)).map H.subtype = W ⊓ H := by
    rw [Submodule.map_comap_eq, Submodule.range_subtype]
    exact inf_eq_right.2 inf_le_right
  refine ⟨D.map H.subtype, Submodule.map_subtype_le _ _, ?_, ?_⟩
  · have h := congrArg (fun S => Submodule.map H.subtype S) hD.sup_eq_top
    simp only [Submodule.map_sup, Submodule.map_top, Submodule.range_subtype] at h
    rw [hmap] at h
    exact h
  · rw [Submodule.eq_bot_iff]
    rintro x ⟨hxWH, d, hd, rfl⟩
    have hmem : d ∈ (Submodule.comap H.subtype (W ⊓ H) ⊓ D) := ⟨hxWH, hd⟩
    rw [hD.inf_eq_bot] at hmem
    rw [(Submodule.mem_bot F2).1 hmem]
    simp

omit [Finite V] [Module.Finite F2 V] in
/-- A complement `C` of `W ⊓ H` inside `H` satisfies `W ⊓ C = ⊥` and `W ⊔ C = W ⊔ H`. -/
theorem inf_eq_bot_and_sup_eq {W H C : Submodule F2 V} (hCH : C ≤ H)
    (hsplit : (W ⊓ H) ⊔ C = H) (hdisj : (W ⊓ H) ⊓ C = ⊥) :
    W ⊓ C = ⊥ ∧ W ⊔ C = W ⊔ H := by
  constructor
  · refine le_antisymm ?_ bot_le
    refine le_trans (le_inf (le_inf inf_le_left (le_trans inf_le_right hCH)) inf_le_right) ?_
    exact le_of_eq hdisj
  · refine le_antisymm (sup_le le_sup_left (le_trans hCH le_sup_right)) ?_
    refine sup_le le_sup_left ?_
    rw [← hsplit]
    exact sup_le (le_trans inf_le_left le_sup_left) le_sup_right

omit [Finite V] [Module.Finite F2 V] in
/-- Gluing along a shared trace.  Linear functions `f` on `W` and `h` on `H` that agree on `W ⊓ H`
are the restrictions of a single linear function on `W ⊔ H`.

Unlike `extend`, this does not need `W ⊓ H = ⊥`. -/
theorem exists_glue {W H : Submodule F2 V} (f : LocalFun W) (h : LocalFun H)
    (hagree : resLE (inf_le_left : W ⊓ H ≤ W) f = resLE (inf_le_right : W ⊓ H ≤ H) h) :
    ∃ g : LocalFun (W ⊔ H), resLE (le_sup_left : W ≤ W ⊔ H) g = f ∧
      resLE (le_sup_right : H ≤ W ⊔ H) g = h := by
  obtain ⟨C, hCH, hsplit, hdisjC⟩ := exists_compl_inf (W := W) (H := H)
  obtain ⟨hWC, hsup⟩ := inf_eq_bot_and_sup_eq hCH hsplit hdisjC
  set E := extend hWC f (resLE hCH h) with hE
  refine ⟨resLE (le_of_eq hsup.symm) E, ?_, ?_⟩
  · have hEW : resLE (le_sup_left : W ≤ W ⊔ C) E = f := extend_restrict_left hWC f _
    exact hEW
  · ext x
    -- decompose `x ∈ H` as `a + c` with `a ∈ W ⊓ H` and `c ∈ C`
    have hxH : (x : V) ∈ ((W ⊓ H) ⊔ C : Submodule F2 V) := by
      rw [hsplit]; exact x.2
    obtain ⟨a, ha, c, hc, hac⟩ := Submodule.mem_sup.1 hxH
    have haW : a ∈ W := (Submodule.mem_inf.1 ha).1
    have haH : a ∈ H := (Submodule.mem_inf.1 ha).2
    have hcH : c ∈ H := hCH hc
    have haWC : a ∈ (W ⊔ C : Submodule F2 V) := (le_sup_left : W ≤ W ⊔ C) haW
    have hcWC : c ∈ (W ⊔ C : Submodule F2 V) := (le_sup_right : C ≤ W ⊔ C) hc
    have hxWC : (x : V) ∈ (W ⊔ C : Submodule F2 V) :=
      (le_of_eq hsup.symm) ((le_sup_right : H ≤ W ⊔ H) x.2)
    -- both sides split additively
    have hEa : E ⟨a, haWC⟩ = f ⟨a, haW⟩ :=
      congrArg (fun u : LocalFun W => u ⟨a, haW⟩) (extend_restrict_left hWC f (resLE hCH h))
    have hEc : E ⟨c, hcWC⟩ = h ⟨c, hcH⟩ :=
      congrArg (fun u : LocalFun C => u ⟨c, hc⟩) (extend_restrict_right hWC f (resLE hCH h))
    have hfa : f ⟨a, haW⟩ = h ⟨a, haH⟩ :=
      congrArg (fun u : LocalFun (W ⊓ H : Submodule F2 V) =>
        u ⟨a, Submodule.mem_inf.2 ⟨haW, haH⟩⟩) hagree
    have hxeqC : (⟨(x : V), hxWC⟩ : ↥(W ⊔ C)) = ⟨a, haWC⟩ + ⟨c, hcWC⟩ := by
      apply Subtype.ext
      simpa using hac.symm
    have hxeqH : x = (⟨a, haH⟩ : ↥H) + ⟨c, hcH⟩ := by
      apply Subtype.ext
      simpa using hac.symm
    show E ⟨(x : V), hxWC⟩ = h x
    rw [hxeqC, map_add, hEa, hEc, hxeqH, map_add, hfa]

/-! ## The class function is the extension

This transfers agreement from `W` to `W ⊔ H`.  `IsInvariant` provides some function on the class
computing `F`; `eq_extend` identifies it, because a linear function on `L ⊔ H` is determined by its
restrictions to `L` and to `H` when those meet trivially.
-/

omit [Finite V] [Module.Finite F2 V] in
/-- If `F` is `(H,h)`-invariant and `L ⊓ H = ⊥`, then for every `L'` in the class `L ⊔ H`, `F L'` is
the restriction of the extension `extend hdisj (F L) h`. -/
theorem classFun_eq_extend {F : Assignment ell V} {sc : SideCondition V}
    (hinv : IsInvariant F sc) {L : GrVertex ell V}
    (hdisj : (L : Submodule F2 V) ⊓ sc.H = ⊥) :
    ∀ (L' : GrVertex ell V)
      (hL' : (L' : Submodule F2 V) ⊔ sc.H = (L : Submodule F2 V) ⊔ sc.H),
      F L' = resLE (hL' ▸ (le_sup_left : (L' : Submodule F2 V) ≤
        (L' : Submodule F2 V) ⊔ sc.H)) (extend hdisj (F L) sc.h) := by
  obtain ⟨f, hfH, hfall⟩ := hinv L hdisj
  have hfL : resLE (le_sup_left : (L : Submodule F2 V) ≤ (L : Submodule F2 V) ⊔ sc.H) f = F L :=
    (hfall L rfl).symm
  have hf : f = extend hdisj (F L) sc.h := eq_extend hdisj (F L) sc.h f hfL hfH
  intro L' hL'
  rw [← hf]
  exact hfall L' hL'

omit [Finite V] [Module.Finite F2 V] in
/-- Agreement transfers across a class.  If `F` is `(H,h)`-invariant, `L ⊓ H = ⊥` and `F L = g`,
then `F L'` is the restriction of `extend hdisj g h` for every `L'` with `L' ⊔ H = L ⊔ H`. -/
theorem agree_of_agree_of_class {F : Assignment ell V} {sc : SideCondition V}
    (hinv : IsInvariant F sc) {L : GrVertex ell V}
    (hdisj : (L : Submodule F2 V) ⊓ sc.H = ⊥) {g : LocalFun (L : Submodule F2 V)}
    (hFL : F L = g) :
    ∀ (L' : GrVertex ell V)
      (hL' : (L' : Submodule F2 V) ⊔ sc.H = (L : Submodule F2 V) ⊔ sc.H),
      F L' = resLE (hL' ▸ (le_sup_left : (L' : Submodule F2 V) ≤
        (L' : Submodule F2 V) ⊔ sc.H)) (extend hdisj g sc.h) := by
  intro L' hL'
  rw [← hFL]
  exact classFun_eq_extend hinv hdisj L' hL'

end UniqueGames.DKKMS
