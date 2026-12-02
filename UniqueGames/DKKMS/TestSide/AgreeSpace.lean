import UniqueGames.DKKMS.TestSide.Modularity

/-!
# The agreement subspace

The first half of the test-side lemma of Section 3.5 of DKKMS (`exists_ell0_agree_on_inf`,
assembled in `maximal_respects_sideCondition`) runs like this.  Fix a class `Y = L₀ ⊔ H` on which
the table matches `g`.  Invariance says the table is computed on all of `Y` by a single function
`f` (`classFun_eq_extend`), so a window member `L' ≤ W` of that class matches `g` exactly when
`g` and `f` agree on `L'`.

The members where they agree are therefore the members inside

    agreeSpace g f  =  {x ∈ W ⊓ Y : g x = f x},

and this file builds that subspace and its four properties.  It is the `K` that
`card_mul_pow_le_of_shearOrbit` takes as input: if `g` disagrees with the side condition
anywhere on `W ⊓ H`, then some `v ∈ W ⊓ H` lies *outside* `agreeSpace`, and step (b) of the
lemma then bounds the agreeing members by a `2^{q-ℓ}` share.

`f` restricts to `h` on `H`, so a disagreement between `g` and `h` on `W ⊓ H` is exactly a
disagreement between `g` and `f` there — which is why the witness `v` is available.
-/

noncomputable section

namespace UniqueGames.DKKMS
open Grassmann

open Boolean Grassmann Boolean Grassmann

universe u

variable {V : Type u} [AddCommGroup V] [Module F2 V] [Finite V] [Module.Finite F2 V]
variable {ell : ℕ}

/-- **The subspace of `W ⊓ Y` on which `g` and `f` agree.** -/
def agreeSpace {W Y : Submodule F2 V} (g : LocalFun W) (f : LocalFun Y) : Submodule F2 V :=
  (LinearMap.ker (resLE (inf_le_left : W ⊓ Y ≤ W) g - resLE (inf_le_right : W ⊓ Y ≤ Y) f)).map
    (W ⊓ Y : Submodule F2 V).subtype

omit [Finite V] [Module.Finite F2 V] in
theorem mem_agreeSpace {W Y : Submodule F2 V} {g : LocalFun W} {f : LocalFun Y} {x : V} :
    x ∈ agreeSpace g f ↔ ∃ hxW : x ∈ W, ∃ hxY : x ∈ Y, g ⟨x, hxW⟩ = f ⟨x, hxY⟩ := by
  constructor
  · rintro ⟨y, hy, rfl⟩
    have hyW : (y : V) ∈ W := (Submodule.mem_inf.1 y.2).1
    have hyY : (y : V) ∈ Y := (Submodule.mem_inf.1 y.2).2
    refine ⟨hyW, hyY, ?_⟩
    have := (LinearMap.mem_ker).1 hy
    rw [LinearMap.sub_apply, resLE_apply, resLE_apply, sub_eq_zero] at this
    exact this
  · rintro ⟨hxW, hxY, hxg⟩
    refine ⟨⟨x, Submodule.mem_inf.2 ⟨hxW, hxY⟩⟩, ?_, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.sub_apply, resLE_apply, resLE_apply,
      sub_eq_zero]
    exact hxg

omit [Finite V] [Module.Finite F2 V] in
theorem agreeSpace_le_left {W Y : Submodule F2 V} (g : LocalFun W) (f : LocalFun Y) :
    agreeSpace g f ≤ W := by
  intro x hx
  obtain ⟨hxW, -, -⟩ := mem_agreeSpace.1 hx
  exact hxW

omit [Finite V] [Module.Finite F2 V] in
theorem agreeSpace_le_right {W Y : Submodule F2 V} (g : LocalFun W) (f : LocalFun Y) :
    agreeSpace g f ≤ Y := by
  intro x hx
  obtain ⟨-, hxY, -⟩ := mem_agreeSpace.1 hx
  exact hxY

omit [Finite V] [Module.Finite F2 V] in
/-- **A subspace on which the two functions agree lies inside `agreeSpace`.** -/
theorem le_agreeSpace {W Y L : Submodule F2 V} {g : LocalFun W} {f : LocalFun Y}
    (hLW : L ≤ W) (hLY : L ≤ Y)
    (hagree : ∀ (x : V) (hxW : x ∈ W) (hxY : x ∈ Y), x ∈ L → g ⟨x, hxW⟩ = f ⟨x, hxY⟩) :
    L ≤ agreeSpace g f :=
  fun x hx => mem_agreeSpace.2 ⟨hLW hx, hLY hx, hagree x (hLW hx) (hLY hx) hx⟩

omit [Finite V] [Module.Finite F2 V] in
/-- **A point of disagreement lies outside `agreeSpace`.**  This is the `v ∉ K` that step (b)
needs. -/
theorem not_mem_agreeSpace {W Y : Submodule F2 V} {g : LocalFun W} {f : LocalFun Y} {v : V}
    (hvW : v ∈ W) (hvY : v ∈ Y) (hne : g ⟨v, hvW⟩ ≠ f ⟨v, hvY⟩) :
    v ∉ agreeSpace g f := by
  intro hv
  obtain ⟨hvW', hvY', hEq⟩ := mem_agreeSpace.1 hv
  exact hne hEq

/-! ## Where the witness comes from

The class function restricts to `h` on `H`, so `g ≠ h` somewhere on `W ⊓ H` gives `g ≠ f` there.
-/

omit [Finite V] [Module.Finite F2 V] in
/-- **A disagreement with the side condition is a disagreement with the class function.** -/
theorem not_mem_agreeSpace_of_ne_sideCondition {W Y : Submodule F2 V} {sc : SideCondition V}
    {g : LocalFun W} {f : LocalFun Y} (hHY : sc.H ≤ Y)
    (hfH : resLE hHY f = sc.h) {v : V} (hvW : v ∈ W) (hvH : v ∈ sc.H)
    (hne : g ⟨v, hvW⟩ ≠ sc.h ⟨v, hvH⟩) :
    v ∉ agreeSpace g f := by
  refine not_mem_agreeSpace hvW (hHY hvH) ?_
  have hfv : f ⟨v, hHY hvH⟩ = sc.h ⟨v, hvH⟩ :=
    congrArg (fun u : LocalFun sc.H => u ⟨v, hvH⟩) hfH
  rw [hfv]
  exact hne

/-! ## The agreeing window members

Putting invariance together with the above: on a class, the members matching `g` are exactly
those inside `agreeSpace`.
-/

omit [Finite V] [Module.Finite F2 V] in
/-- **An agreeing member of the class lies in `agreeSpace`.**

`hL₀` records that the class function is the `(H,h)`-extension of the table's value at the
reference member `L₀`; `classFun_eq_extend` supplies it. -/
theorem le_agreeSpace_of_agrees {F : Assignment ell V} {sc : SideCondition V}
    (hinv : IsInvariant F sc) {L₀ : GrVertex ell V}
    (hdisj : (L₀ : Submodule F2 V) ⊓ sc.H = ⊥)
    {W : Submodule F2 V} (g : LocalFun W)
    {L' : GrVertex ell V} (hL'W : (L' : Submodule F2 V) ≤ W)
    (hL' : (L' : Submodule F2 V) ⊔ sc.H = (L₀ : Submodule F2 V) ⊔ sc.H)
    (hagr : F L' = resLE hL'W g) :
    (L' : Submodule F2 V) ≤ agreeSpace g (extend hdisj (F L₀) sc.h) := by
  have hclass := classFun_eq_extend hinv hdisj L' hL'
  have hL'Y : (L' : Submodule F2 V) ≤ (L₀ : Submodule F2 V) ⊔ sc.H :=
    hL' ▸ (le_sup_left : (L' : Submodule F2 V) ≤ (L' : Submodule F2 V) ⊔ sc.H)
  refine le_agreeSpace hL'W hL'Y ?_
  intro x hxW hxY hxL'
  -- both sides equal `F L' ⟨x, hxL'⟩`
  have h1 : F L' ⟨x, hxL'⟩ = g ⟨x, hxW⟩ :=
    congrArg (fun u : LocalFun (L' : Submodule F2 V) => u ⟨x, hxL'⟩) hagr
  have h2 : F L' ⟨x, hxL'⟩ = extend hdisj (F L₀) sc.h ⟨x, hxY⟩ :=
    congrArg (fun u : LocalFun (L' : Submodule F2 V) => u ⟨x, hxL'⟩) hclass
  rw [← h1, h2]

/-! ## The hyperplane depends only on the class

`card_mul_pow_le_of_shearOrbit_class` couples its pieces through exactly one hypothesis:
`K L = K L'` whenever `L` and `L'` share a class.  Taking
`K L := agreeSpace g (the extension of the table's value at L)`, that is the statement below.

It holds because the class function is *unique*: `eq_extend` pins a linear function on `L ⊔ H` by
its restrictions to `L` and to `H`, and `classFun_eq_extend` says the extension built at `L`
already computes the table at every member of the class.
-/

omit [Finite V] [Module.Finite F2 V] in
/-- **The class function built at one member is the one built at any other.**  Stated with the
transport `resLE (le_of_eq hcl)`, which is an equivalence since the two spaces are equal. -/
theorem extend_eq_of_class {F : Assignment ell V} {sc : SideCondition V}
    (hinv : IsInvariant F sc) {L L' : GrVertex ell V}
    (hdisj : (L : Submodule F2 V) ⊓ sc.H = ⊥) (hdisj' : (L' : Submodule F2 V) ⊓ sc.H = ⊥)
    (hcl : (L' : Submodule F2 V) ⊔ sc.H = (L : Submodule F2 V) ⊔ sc.H) :
    resLE (le_of_eq hcl) (extend hdisj (F L) sc.h) = extend hdisj' (F L') sc.h := by
  refine eq_extend hdisj' (F L') sc.h _ ?_ ?_
  · exact (classFun_eq_extend hinv hdisj L' hcl).symm
  · exact extend_restrict_right hdisj (F L) sc.h

omit [Finite V] [Module.Finite F2 V] in
/-- **The agreement subspace depends on the member only through its class.**  This is
`card_mul_pow_le_of_shearOrbit_class`'s `hKclass`. -/
theorem agreeSpace_extend_eq_of_class {F : Assignment ell V} {sc : SideCondition V}
    (hinv : IsInvariant F sc) {L L' : GrVertex ell V}
    (hdisj : (L : Submodule F2 V) ⊓ sc.H = ⊥) (hdisj' : (L' : Submodule F2 V) ⊓ sc.H = ⊥)
    (hcl : (L' : Submodule F2 V) ⊔ sc.H = (L : Submodule F2 V) ⊔ sc.H)
    {W : Submodule F2 V} (g : LocalFun W) :
    agreeSpace g (extend hdisj' (F L') sc.h) = agreeSpace g (extend hdisj (F L) sc.h) := by
  have hE := extend_eq_of_class hinv hdisj hdisj' hcl
  ext x
  rw [mem_agreeSpace, mem_agreeSpace]
  constructor
  · rintro ⟨hxW, hxY', hx⟩
    refine ⟨hxW, (le_of_eq hcl) hxY', ?_⟩
    rw [hx, ← hE, resLE_apply]
  · rintro ⟨hxW, hxY, hx⟩
    have hxY' : x ∈ ((L' : Submodule F2 V) ⊔ sc.H) := by rw [hcl]; exact hxY
    refine ⟨hxW, hxY', ?_⟩
    rw [hx, ← hE, resLE_apply]

end UniqueGames.DKKMS
