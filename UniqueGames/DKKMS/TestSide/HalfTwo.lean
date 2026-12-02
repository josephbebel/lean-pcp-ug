import UniqueGames.DKKMS.TestSide.HalfOne
import Grassmann.Counting.Containment

/-!
# The test-side lemma, second half: agreement passes to the zoom-out

The second half of the test-side lemma of Section 3.5 of Dinur–Khot–Kindler–Minzer–Safra
(DKKMS), "Towards a proof of the 2-to-1 Games Conjecture?", shows that the glued pair
`(g', W ⊔ H)` occurs.  The key fact is `agreesWith_sup_of_agreesWith`: if the table matches `g`
on one window member `L ≤ W` disjoint from `H`, it matches `g'` on every member of `L`'s class
`L ⊔ H`, including the members not contained in `W`.

So the agreeing members of the larger window form a union of whole classes.  The reason is
uniqueness: `g'` restricted to `L ⊔ H` restricts to `g` on `L` and to `h` on `H`, so by
`eq_extend` it is the class function, which by `classFun_eq_extend` computes the table on the
whole class.

The rest of the file is a count.  Growing the window from `W` to `W ⊔ H` one dimension at a time
(`card_classMembers_iter`) multiplies the agreeing members disjoint from `H` by
`2^{s(ℓ-q)}`, `s = dim (W ⊔ H) - dim W` (`card_agree_sup_ge`), while the window grows by at most
`2^{s(ℓ-q+1)}`.  Hence `le_agrWith_sup`: the agreement rate drops by at most a factor `2^s`, after
subtracting the share of members meeting `H`.
-/

noncomputable section

namespace UniqueGames.DKKMS
open Grassmann

open Boolean Grassmann Boolean Grassmann

universe u

variable {V : Type u} [AddCommGroup V] [Module F2 V] [Finite V] [Module.Finite F2 V]
variable {ell : ℕ}

omit [Finite V] [Module.Finite F2 V] in
/-- If `g'` on `W ⊔ H` restricts to `g` on `W` and to `h` on `H`, and `F L` is the restriction of
`g` for a member `L ≤ W` with `L ⊓ H = ⊥`, then `g'` restricted to `L ⊔ H` is the class function
`extend hLH (F L) h`. -/
theorem resLE_glue_eq_extend {F : Assignment ell V} {sc : SideCondition V}
    {W : Submodule F2 V} {g : LocalFun W} {g' : LocalFun (W ⊔ sc.H)}
    (hg'W : resLE (le_sup_left : W ≤ W ⊔ sc.H) g' = g)
    (hg'H : resLE (le_sup_right : sc.H ≤ W ⊔ sc.H) g' = sc.h)
    {L : GrVertex ell V} (hLW : (L : Submodule F2 V) ≤ W)
    (hLH : (L : Submodule F2 V) ⊓ sc.H = ⊥) (hFL : F L = resLE hLW g)
    (hsub : (L : Submodule F2 V) ⊔ sc.H ≤ W ⊔ sc.H) :
    resLE hsub g' = extend hLH (F L) sc.h := by
  refine eq_extend hLH (F L) sc.h _ ?_ ?_
  · rw [hFL, ← hg'W]
    rfl
  · rw [← hg'H]
    rfl

open Boolean Grassmann
omit [Finite V] [Module.Finite F2 V] in
open Classical in
/-- Agreement passes across a class to the zoom-out.  Let `F` be `(H, h)`-invariant and `g'` on
`W ⊔ H` restrict to `g` on `W` and to `h` on `H`.  If `F` agrees with `g` on a member `L ≤ W`
with `L ⊓ H = ⊥`, then `F` agrees with `g'` on every `L'` with `L' ⊔ H = L ⊔ H`. -/
theorem agreesWith_sup_of_agreesWith {F : Assignment ell V} {sc : SideCondition V}
    (hinv : IsInvariant F sc) {W : Submodule F2 V} {g : LocalFun W}
    {g' : LocalFun (W ⊔ sc.H)}
    (hg'W : resLE (le_sup_left : W ≤ W ⊔ sc.H) g' = g)
    (hg'H : resLE (le_sup_right : sc.H ≤ W ⊔ sc.H) g' = sc.h)
    {L : GrVertex ell V} (hLW : (L : Submodule F2 V) ≤ W)
    (hLH : (L : Submodule F2 V) ⊓ sc.H = ⊥)
    (hagr : agreesWith F ⟨W, g⟩ L = 1)
    {L' : GrVertex ell V}
    (hcl : (L' : Submodule F2 V) ⊔ sc.H = (L : Submodule F2 V) ⊔ sc.H) :
    agreesWith F ⟨W ⊔ sc.H, g'⟩ L' = 1 := by
  classical
  have hFL : F L = resLE hLW g := eq_resLE_of_agreesWith hLW hagr
  have hsub : (L : Submodule F2 V) ⊔ sc.H ≤ W ⊔ sc.H :=
    sup_le (le_trans hLW le_sup_left) le_sup_right
  have hL'sub : (L' : Submodule F2 V) ≤ W ⊔ sc.H :=
    le_trans (le_trans (le_sup_left : (L' : Submodule F2 V) ≤ (L' : Submodule F2 V) ⊔ sc.H)
      (le_of_eq hcl)) hsub
  have hclass := classFun_eq_extend hinv hLH L' hcl
  have hglue := resLE_glue_eq_extend hg'W hg'H hLW hLH hFL hsub
  have hkey : F L' = resLE hL'sub (⟨W ⊔ sc.H, g'⟩ : Pair V).g := by
    rw [hclass, ← hglue]
    rfl
  rw [agreesWith, dite_eq_left hL'sub, ite_eq_left hkey]

/-! ## Growing the window by one dimension

The class ratio `2^{s(ℓ-q)}` is obtained one dimension at a time, without any theory of linear
maps `V/Q → C`.  Each step is a rank-one shear: adjoining a single `v ∈ H \ W_j` multiplies the
number of class members in the window by `2^{ℓ-q}` (`card_shearOrbit`), and the orbits are
disjoint by `eq_of_map_shear_eq` with `K := W_j`, which applies because `v ∉ W_j`.

`UniqueGames.DKKMS.TestSide.ShearLin` develops shears along a whole subspace, which would move a
member by all of `C` at once; it is not used here.
-/

open Boolean Grassmann
open Classical in
/-- One dimension of the zoom-out.  Let `v ∈ H \ W_j` and let every member of `T` contain `Q`, lie
in `W_j` and meet `H` trivially.  If `S` contains every `M` with `Q ≤ M ≤ W_j ⊔ ⟨v⟩`,
`M ⊓ H = ⊥` and `M ⊔ H = L ⊔ H` for some `L ∈ T`, then `|T| · 2^{ℓ-q} ≤ |S|`.

The hypothesis `hS` receives the member `L` and the class equation, so that it can be discharged
by `agreesWith_sup_of_agreesWith`. -/
theorem card_class_step {q : ℕ} {v : V} {Q Wj H : Submodule F2 V}
    (hvH : v ∈ H) (hvWj : v ∉ Wj) (hQ : Module.finrank F2 Q = q)
    (T S : Finset (GrVertex ell V))
    (hT : ∀ L ∈ T, Q ≤ (L : Submodule F2 V) ∧ (L : Submodule F2 V) ≤ Wj ∧
      (L : Submodule F2 V) ⊓ H = ⊥)
    (hS : ∀ (M L : GrVertex ell V), L ∈ T → Q ≤ (M : Submodule F2 V) →
      (M : Submodule F2 V) ≤ Wj ⊔ Submodule.span F2 {v} → (M : Submodule F2 V) ⊓ H = ⊥ →
      (M : Submodule F2 V) ⊔ H = (L : Submodule F2 V) ⊔ H → M ∈ S) :
    T.card * 2 ^ (ell - q) ≤ S.card := by
  classical
  set A := Q ⊔ Submodule.span F2 {v} with hA
  have hvA : v ∈ A :=
    (le_sup_right : Submodule.span F2 {v} ≤ Q ⊔ Submodule.span F2 {v})
      (Submodule.mem_span_singleton_self v)
  have hv0 : v ≠ 0 := fun h => hvWj (h ▸ Wj.zero_mem)
  have hnotmem : ∀ M : Submodule F2 V, M ⊓ H = ⊥ → v ∉ M := by
    intro M hM hv
    have : v ∈ (M ⊓ H : Submodule F2 V) := Submodule.mem_inf.2 ⟨hv, hvH⟩
    rw [hM] at this
    exact hv0 ((Submodule.mem_bot F2).1 this)
  set orb : GrVertex ell V → Finset (Submodule F2 V) :=
    fun L => shearOrbit v A (L : Submodule F2 V) with horb
  -- distinct members of the smaller window have disjoint orbits, since `v ∉ W_j`
  have hdisj : ∀ L ∈ T, ∀ L' ∈ T, L ≠ L' → Disjoint (orb L) (orb L') := by
    intro L hL L' hL' hne
    rw [Finset.disjoint_left]
    intro M hM hM'
    obtain ⟨ψ, -, hψM⟩ := mem_shearOrbit.1 hM
    obtain ⟨ψ', -, hψM'⟩ := mem_shearOrbit.1 hM'
    refine hne (grVertex_coe_injective ?_)
    exact (eq_of_map_shear_eq hvWj (hT L hL).2.1 (hT L' hL').2.1 (hψM.trans hψM'.symm)).1
  have hterm : ∀ L ∈ T, (orb L).card = 2 ^ (ell - q) := by
    intro L hL
    obtain ⟨hQL, -, hLH⟩ := hT L hL
    exact card_shearOrbit hQL (hnotmem _ hLH) hQ L.2
  -- every shear lands in `S`
  have hsub : ∀ L ∈ T, orb L ⊆ S.image fun M : GrVertex ell V => (M : Submodule F2 V) := by
    intro L hL M hM
    obtain ⟨hQL, hLWj, hLH⟩ := hT L hL
    obtain ⟨ψ, hψ, rfl⟩ := mem_shearOrbit.1 hM
    have hvψ : ψ v = 0 := mem_annih.1 hψ v hvA
    have hψQ : ψ ∈ annih Q := annih_mono le_sup_left hψ
    have hvbig : v ∈ (Wj ⊔ Submodule.span F2 {v} : Submodule F2 V) :=
      (le_sup_right : Submodule.span F2 {v} ≤ _) (Submodule.mem_span_singleton_self v)
    have h1 : Q ≤ (L : Submodule F2 V).map (shear v ψ) := le_map_shear_of_annih hψQ hQL
    have h2 : (L : Submodule F2 V).map (shear v ψ) ≤ Wj ⊔ Submodule.span F2 {v} :=
      map_shear_le hvbig (le_trans hLWj le_sup_left)
    have h3 : Module.finrank F2 ((L : Submodule F2 V).map (shear v ψ)) = ell := by
      rw [finrank_map_shear hvψ]; exact L.2
    have h4 : (L : Submodule F2 V).map (shear v ψ) ⊓ H = ⊥ :=
      map_shear_inf_eq_bot hvψ hvH hLH
    have h5 : (L : Submodule F2 V).map (shear v ψ) ⊔ H = (L : Submodule F2 V) ⊔ H :=
      map_shear_sup_eq hvψ hvH
    exact Finset.mem_image.2
      ⟨⟨_, h3⟩, hS ⟨_, h3⟩ L hL h1 h2 h4 h5, rfl⟩
  have hcard : (T.biUnion orb).card = ∑ L ∈ T, (orb L).card := Finset.card_biUnion hdisj
  have hScard : (S.image fun M : GrVertex ell V => (M : Submodule F2 V)).card = S.card :=
    Finset.card_image_of_injective _ grVertex_coe_injective
  calc T.card * 2 ^ (ell - q) = ∑ L ∈ T, (orb L).card := by
        rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul]
    _ = (T.biUnion orb).card := hcard.symm
    _ ≤ (S.image fun M : GrVertex ell V => (M : Submodule F2 V)).card :=
        Finset.card_le_card (Finset.biUnion_subset.2 hsub)
    _ = S.card := hScard

/-! ## Iterating along a complement

`card_class_step` grows the window by one dimension.  To iterate it, the counted family must have
the same form at every step; this is `classMembers`, the members of `Zoom[Q,U]` disjoint from `H`
that share a class with a member of `T`.
-/

open Boolean Grassmann
open Classical in
/-- The members of `Zoom[Q,U]` disjoint from `H` lying in the class of a member of `T`. -/
def classMembers (Q H U : Submodule F2 V) (T : Finset (GrVertex ell V)) :
    Finset (GrVertex ell V) :=
  (zoom ell Q U).filter fun M : GrVertex ell V => (M : Submodule F2 V) ⊓ H = ⊥ ∧
    ∃ L ∈ T, (M : Submodule F2 V) ⊔ H = (L : Submodule F2 V) ⊔ H

open Boolean Grassmann
omit [Module.Finite F2 V] in
open Classical in
theorem mem_classMembers {Q H U : Submodule F2 V} {T : Finset (GrVertex ell V)}
    {M : GrVertex ell V} :
    M ∈ classMembers Q H U T ↔ M ∈ zoom ell Q U ∧ (M : Submodule F2 V) ⊓ H = ⊥ ∧
      ∃ L ∈ T, (M : Submodule F2 V) ⊔ H = (L : Submodule F2 V) ⊔ H := by
  simp [classMembers]

open Boolean Grassmann
open Classical in
/-- One step of the iteration: for `v ∈ H \ U`, adjoining `v` to `U` multiplies the class members
by at least `2^{ℓ-q}`. -/
theorem card_classMembers_step {q : ℕ} {Q H U : Submodule F2 V} {v : V}
    (T : Finset (GrVertex ell V)) (hvH : v ∈ H) (hvU : v ∉ U)
    (hQ : Module.finrank F2 Q = q) :
    (classMembers Q H U T).card * 2 ^ (ell - q)
      ≤ (classMembers Q H (U ⊔ Submodule.span F2 {v}) T).card := by
  classical
  refine card_class_step hvH hvU hQ _ _ ?_ ?_
  · intro L hL
    obtain ⟨hLz, hLH, -⟩ := mem_classMembers.1 hL
    exact ⟨(mem_zoom.1 hLz).1, (mem_zoom.1 hLz).2, hLH⟩
  · intro M L hL hQM hMU hMH hcl
    obtain ⟨-, -, L₀, hL₀T, hL₀⟩ := mem_classMembers.1 hL
    exact mem_classMembers.2 ⟨mem_zoom.2 ⟨hQM, hMU⟩, hMH, L₀, hL₀T, by rw [hcl, hL₀]⟩

/-! ## The complement chain

`C` meets `W` trivially, so a vector of `C` outside a subspace `C' ≤ C` is outside `W ⊔ C'`; this
is the hypothesis `v ∉ W_j` of `card_class_step`.
-/

omit [Finite V] [Module.Finite F2 V] in
/-- If `W ⊓ C = ⊥` and `C' ≤ C`, a vector of `C` outside `C'` is outside `W ⊔ C'`. -/
theorem not_mem_sup_of_not_mem {W C C' : Submodule F2 V} (hWC : W ⊓ C = ⊥) (hC'C : C' ≤ C)
    {v : V} (hvC : v ∈ C) (hvC' : v ∉ C') : v ∉ W ⊔ C' := by
  intro hv
  obtain ⟨w, hw, c, hc, hwc⟩ := Submodule.mem_sup.1 hv
  -- `w = v + c ∈ W ⊓ C = ⊥`
  have hwC : w ∈ C := by
    have : v + c ∈ C := C.add_mem hvC (hC'C hc)
    have hw' : w = v + c := by
      have h1 : w + c + c = v + c := by rw [hwc]
      rw [add_assoc, add_self_eq_zero_F2, add_zero] at h1
      exact h1
    rw [hw']
    exact this
  have hw0 : w = 0 := by
    have : w ∈ (W ⊓ C : Submodule F2 V) := Submodule.mem_inf.2 ⟨hw, hwC⟩
    rw [hWC] at this
    exact this
  rw [hw0, zero_add] at hwc
  exact hvC' (hwc ▸ hc)

omit [Finite V] in
/-- A nonzero `v ∈ C` has a complement `C' ≤ C` of its line in `C`: `C' ⊔ ⟨v⟩ = C`, `v ∉ C'` and
`dim C' + 1 = dim C`. -/
theorem exists_compl_line {C : Submodule F2 V} {v : V} (hv : v ∈ C) (hv0 : v ≠ 0) :
    ∃ C' : Submodule F2 V, C' ≤ C ∧ C' ⊔ Submodule.span F2 {v} = C ∧ v ∉ C' ∧
      Module.finrank F2 C' + 1 = Module.finrank F2 C := by
  obtain ⟨C', hC'C, hsplit, hdisj⟩ :=
    exists_compl_inf (W := Submodule.span F2 {v}) (H := C)
  have hspan : (Submodule.span F2 {v} ⊓ C : Submodule F2 V) = Submodule.span F2 {v} :=
    inf_eq_left.2 (by rwa [Submodule.span_singleton_le_iff_mem])
  rw [hspan] at hsplit hdisj
  have hvC' : v ∉ C' := by
    intro hvC'
    have : v ∈ (Submodule.span F2 {v} ⊓ C' : Submodule F2 V) :=
      Submodule.mem_inf.2 ⟨Submodule.mem_span_singleton_self v, hvC'⟩
    rw [hdisj] at this
    exact hv0 ((Submodule.mem_bot F2).1 this)
  refine ⟨C', hC'C, by rw [sup_comm]; exact hsplit, hvC', ?_⟩
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq (Submodule.span F2 {v}) C'
  rw [hsplit, hdisj, finrank_bot, finrank_span_singleton hv0] at hsum
  omega

open Boolean Grassmann
open Classical in
/-- The iteration.  For `C ≤ H` with `W ⊓ C = ⊥`, growing the window from `W` to `W ⊔ C`
multiplies the class members by at least `2^{dim C · (ℓ-q)}`. -/
theorem card_classMembers_iter {q : ℕ} {Q H W : Submodule F2 V} (T : Finset (GrVertex ell V))
    (hQ : Module.finrank F2 Q = q) :
    ∀ (n : ℕ) (C : Submodule F2 V), Module.finrank F2 C = n → C ≤ H → W ⊓ C = ⊥ →
      (classMembers Q H W T).card * 2 ^ (n * (ell - q))
        ≤ (classMembers Q H (W ⊔ C) T).card := by
  intro n
  induction n with
  | zero =>
      intro C hC _ _
      have hC0 : C = ⊥ := Submodule.finrank_eq_zero.1 hC
      rw [hC0, sup_bot_eq]
      simp
  | succ n ih =>
      intro C hC hCH hWC
      -- a nonzero vector of `C`, and a complement of its line
      have hCne : C ≠ ⊥ := by
        intro h
        rw [h, finrank_bot] at hC
        omega
      obtain ⟨v, hvC, hv0⟩ := Submodule.ne_bot_iff C |>.1 hCne
      obtain ⟨C', hC'C, hsplit, hvC', hdim⟩ := exists_compl_line hvC hv0
      have hC'n : Module.finrank F2 C' = n := by omega
      have hstep := ih C' hC'n (le_trans hC'C hCH) (le_antisymm
        (le_trans (le_inf inf_le_left (le_trans inf_le_right hC'C)) (le_of_eq hWC)) bot_le)
      have hv : v ∉ W ⊔ C' := not_mem_sup_of_not_mem hWC hC'C hvC hvC'
      have hstep2 := card_classMembers_step (Q := Q) (H := H) (U := W ⊔ C') (v := v) T
        (hCH hvC) hv hQ
      have hsup : (W ⊔ C') ⊔ Submodule.span F2 {v} = W ⊔ C := by
        rw [sup_assoc, hsplit]
      rw [hsup] at hstep2
      calc (classMembers Q H W T).card * 2 ^ ((n + 1) * (ell - q))
          = (classMembers Q H W T).card * 2 ^ (n * (ell - q)) * 2 ^ (ell - q) := by
            rw [mul_assoc, ← pow_add]
            congr 2
            ring
        _ ≤ (classMembers Q H (W ⊔ C') T).card * 2 ^ (ell - q) :=
            Nat.mul_le_mul_right _ hstep
        _ ≤ (classMembers Q H (W ⊔ C) T).card := hstep2

/-! ## The count upstairs

Composing: the good agreeing members downstairs sit inside `classMembers`, that multiplies by
`2^{s(ℓ-q)}` on passing to `W ⊔ C = W ⊔ H`, and everything it reaches agrees with `g'` by
`agreesWith_sup_of_agreesWith`.
-/

omit [Finite V] in
/-- If `W ⊓ C = ⊥` and `W ⊔ C = W ⊔ H`, then `dim C = dim (W ⊔ H) - dim W`. -/
theorem finrank_compl_eq {W C H : Submodule F2 V} (hWC : W ⊓ C = ⊥) (hsup : W ⊔ C = W ⊔ H) :
    Module.finrank F2 C = Module.finrank F2 (W ⊔ H : Submodule F2 V) - Module.finrank F2 W := by
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq W C
  rw [hWC, hsup, finrank_bot] at hsum
  omega

open Boolean Grassmann
open Classical in
/-- If `g'` on `W ⊔ H` restricts to `g` on `W` and to `h` on `H`, the members of `Zoom[Q, W]` that
meet `H` trivially and agree with `g`, multiplied by `2^{s(ℓ-q)}` with
`s = dim (W ⊔ H) - dim W`, number at most the members of `Zoom[Q, W ⊔ H]` agreeing with `g'`. -/
theorem card_agree_sup_ge {q : ℕ} {F : Assignment ell V} {sc : SideCondition V}
    (hinv : IsInvariant F sc) {Q W : Submodule F2 V} {g : LocalFun W}
    {g' : LocalFun (W ⊔ sc.H)}
    (hg'W : resLE (le_sup_left : W ≤ W ⊔ sc.H) g' = g)
    (hg'H : resLE (le_sup_right : sc.H ≤ W ⊔ sc.H) g' = sc.h)
    (hQ : Module.finrank F2 Q = q) :
    ((zoom ell Q W).filter fun L : GrVertex ell V =>
        (L : Submodule F2 V) ⊓ sc.H = ⊥ ∧ agreesWith F ⟨W, g⟩ L = 1).card
      * 2 ^ ((Module.finrank F2 (W ⊔ sc.H : Submodule F2 V) - Module.finrank F2 W) * (ell - q))
      ≤ ((zoom ell Q (W ⊔ sc.H)).filter fun M : GrVertex ell V =>
          agreesWith F ⟨W ⊔ sc.H, g'⟩ M = 1).card := by
  classical
  set T := (zoom ell Q W).filter fun L : GrVertex ell V =>
    (L : Submodule F2 V) ⊓ sc.H = ⊥ ∧ agreesWith F ⟨W, g⟩ L = 1 with hT
  obtain ⟨C, hCH, hsplit, hdisjC⟩ := exists_compl_inf (W := W) (H := sc.H)
  obtain ⟨hWC, hsupC⟩ := inf_eq_bot_and_sup_eq hCH hsplit hdisjC
  have hdimC : Module.finrank F2 C
      = Module.finrank F2 (W ⊔ sc.H : Submodule F2 V) - Module.finrank F2 W :=
    finrank_compl_eq hWC hsupC
  -- the good agreeing members are class members of themselves
  have hsub1 : T ⊆ classMembers Q sc.H W T := by
    intro L hL
    obtain ⟨hLz, hLH, -⟩ := Finset.mem_filter.1 hL
    exact mem_classMembers.2 ⟨hLz, hLH, L, hL, rfl⟩
  -- the iteration
  have hiter := card_classMembers_iter (Q := Q) (H := sc.H) (W := W) T hQ
    (Module.finrank F2 C) C rfl hCH hWC
  rw [hsupC] at hiter
  -- everything it reaches agrees with `g'`
  have hsub2 : classMembers Q sc.H (W ⊔ sc.H) T
      ⊆ (zoom ell Q (W ⊔ sc.H)).filter fun M : GrVertex ell V =>
          agreesWith F ⟨W ⊔ sc.H, g'⟩ M = 1 := by
    intro M hM
    obtain ⟨hMz, -, L, hLT, hcl⟩ := mem_classMembers.1 hM
    obtain ⟨hLz, hLH, hLagr⟩ := Finset.mem_filter.1 hLT
    exact Finset.mem_filter.2 ⟨hMz,
      agreesWith_sup_of_agreesWith hinv hg'W hg'H (mem_zoom.1 hLz).2 hLH hLagr hcl⟩
  calc T.card * 2 ^ ((Module.finrank F2 (W ⊔ sc.H : Submodule F2 V) - Module.finrank F2 W)
        * (ell - q))
      = T.card * 2 ^ (Module.finrank F2 C * (ell - q)) := by rw [hdimC]
    _ ≤ (classMembers Q sc.H W T).card * 2 ^ (Module.finrank F2 C * (ell - q)) :=
        Nat.mul_le_mul_right _ (Finset.card_le_card hsub1)
    _ ≤ (classMembers Q sc.H (W ⊔ sc.H) T).card := hiter
    _ ≤ _ := Finset.card_le_card hsub2

/-! ## The agreement rate upstairs

The count divided through, as in `avgOn_agreesWith_le`.  The window grows by at most
`2^{s(ℓ-q+1)}` while the good set grows by at least `2^{s(ℓ-q)}`, so the rate drops by at most
`2^s`, after subtracting the share of members meeting `H`.
-/

section Rate

variable {V : Type u} [AddCommGroup V] [Module F2 V] [Fintype V] [Module.Finite F2 V]

open Boolean Grassmann
open Classical in
/-- The agreement rate on the zoom-out.  Let `F` be `(H, h)`-invariant, `g'` on `W ⊔ H` restrict to
`g` on `W` and to `h` on `H`, and `Q ≤ W`, `Q ⊓ H = ⊥`, `dim Q = q < ℓ ≤ dim W`.  With
`s = dim (W ⊔ H) - dim W`,
`(agrWith F Q ⟨W, g⟩ - 2^{dim H + ℓ + 1}/2^{dim W}) / 2^s ≤ agrWith F Q ⟨W ⊔ H, g'⟩`. -/
theorem le_agrWith_sup {q : ℕ} {F : Assignment ell V} {sc : SideCondition V}
    (hinv : IsInvariant F sc) {Q W : Submodule F2 V} {g : LocalFun W}
    {g' : LocalFun (W ⊔ sc.H)}
    (hg'W : resLE (le_sup_left : W ≤ W ⊔ sc.H) g' = g)
    (hg'H : resLE (le_sup_right : sc.H ≤ W ⊔ sc.H) g' = sc.h)
    (hQ : Module.finrank F2 Q = q) (hQW : Q ≤ W) (hq : q < ell)
    (hell : ell ≤ Module.finrank F2 W) (hQH : Q ⊓ sc.H = ⊥) :
    (agrWith F Q ⟨W, g⟩
        - 2 ^ (Module.finrank F2 sc.H + ell + 1) / 2 ^ Module.finrank F2 W)
        / 2 ^ (Module.finrank F2 (W ⊔ sc.H : Submodule F2 V) - Module.finrank F2 W)
      ≤ agrWith F Q ⟨W ⊔ sc.H, g'⟩ := by
  classical
  set s := Module.finrank F2 (W ⊔ sc.H : Submodule F2 V) - Module.finrank F2 W with hs
  set ZW := (zoom ell Q W).card with hZW
  set ZWt := (zoom ell Q (W ⊔ sc.H)).card with hZWt
  set A := ((zoom ell Q W).filter fun L : GrVertex ell V =>
    agreesWith F ⟨W, g⟩ L = 1).card with hA
  set B := ((zoom ell Q W).filter fun L : GrVertex ell V =>
    ((L : Submodule F2 V) ⊓ sc.H : Submodule F2 V) ≠ ⊥).card with hB
  set T := ((zoom ell Q W).filter fun L : GrVertex ell V =>
    (L : Submodule F2 V) ⊓ sc.H = ⊥ ∧ agreesWith F ⟨W, g⟩ L = 1).card with hT
  set Aup := ((zoom ell Q (W ⊔ sc.H)).filter fun M : GrVertex ell V =>
    agreesWith F ⟨W ⊔ sc.H, g'⟩ M = 1).card with hAup
  -- window positivity
  have hZWpos : 0 < ZW := Finset.card_pos.2 (zoom_nonempty hQW (by rw [hQ]; omega) hell)
  have hZWtpos : 0 < ZWt := Finset.card_pos.2
    (zoom_nonempty (le_trans hQW le_sup_left) (by rw [hQ]; omega)
      (le_trans hell (Submodule.finrank_mono le_sup_left)))
  have hZWR : (0 : ℝ) < ZW := by exact_mod_cast hZWpos
  have hZWtR : (0 : ℝ) < ZWt := by exact_mod_cast hZWtpos
  -- the four counting facts
  have h1 : T * 2 ^ (s * (ell - q)) ≤ Aup := card_agree_sup_ge hinv hg'W hg'H hQ
  have h2 : A ≤ T + B := by
    have hsub : ((zoom ell Q W).filter fun L : GrVertex ell V => agreesWith F ⟨W, g⟩ L = 1)
        ⊆ ((zoom ell Q W).filter fun L : GrVertex ell V =>
            (L : Submodule F2 V) ⊓ sc.H = ⊥ ∧ agreesWith F ⟨W, g⟩ L = 1) ∪
          ((zoom ell Q W).filter fun L : GrVertex ell V =>
            ((L : Submodule F2 V) ⊓ sc.H : Submodule F2 V) ≠ ⊥) := by
      intro L hL
      obtain ⟨hLz, hLa⟩ := Finset.mem_filter.1 hL
      by_cases hd : (L : Submodule F2 V) ⊓ sc.H = ⊥
      · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hLz, hd, hLa⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hLz, hd⟩)
    exact le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
  have h3 : B * 2 ^ Module.finrank F2 W
      ≤ 2 ^ (Module.finrank F2 sc.H + ell + 1) * ZW :=
    card_zoom_bad_mul_pow_le hQH hQW hQ hq hell
  have h4 : ZWt ≤ 2 ^ (s * (ell - q + 1)) * ZW := by
    refine card_zoom_le_pow_mul_card_zoom_below hQW le_sup_left hQ (le_of_lt hq) ?_ hell
    have : Module.finrank F2 W ≤ Module.finrank F2 (W ⊔ sc.H : Submodule F2 V) :=
      Submodule.finrank_mono le_sup_left
    omega
  -- pass to `ℝ`
  have h1R : (T : ℝ) * 2 ^ (s * (ell - q)) ≤ Aup := by exact_mod_cast h1
  have h2R : (A : ℝ) ≤ (T : ℝ) + B := by exact_mod_cast h2
  have h3R : (B : ℝ) * 2 ^ Module.finrank F2 W
      ≤ 2 ^ (Module.finrank F2 sc.H + ell + 1) * ZW := by exact_mod_cast h3
  have h4R : (ZWt : ℝ) ≤ 2 ^ (s * (ell - q + 1)) * ZW := by exact_mod_cast h4
  have hsplit : (2 : ℝ) ^ (s * (ell - q + 1)) = 2 ^ s * 2 ^ (s * (ell - q)) := by
    rw [← pow_add]
    congr 1
    ring
  -- the rates
  have hdown : agrWith F Q ⟨W, g⟩ = (A : ℝ) / ZW := by
    rw [agrWith, Probability.avgOn, dite_eq_right (Nat.pos_iff_ne_zero.1 hZWpos), sum_agreesWith_eq_card]
  have hup : agrWith F Q ⟨W ⊔ sc.H, g'⟩ = (Aup : ℝ) / ZWt := by
    rw [agrWith, Probability.avgOn, dite_eq_right (Nat.pos_iff_ne_zero.1 hZWtpos), sum_agreesWith_eq_card]
  rw [hdown, hup]
  -- the bad share
  have hbad : (B : ℝ) / ZW
      ≤ 2 ^ (Module.finrank F2 sc.H + ell + 1) / 2 ^ Module.finrank F2 W := by
    rw [div_le_div_iff₀ hZWR (by positivity)]
    linarith
  have hps : (0 : ℝ) < 2 ^ s := by positivity
  have hpsq : (0 : ℝ) < 2 ^ (s * (ell - q)) := by positivity
  rw [div_le_div_iff₀ hps hZWtR]
  -- `(A/ZW - bad) · ZWt ≤ Aup · 2^s`
  have hkey : ((A : ℝ) / ZW - (B : ℝ) / ZW) * ZWt ≤ (Aup : ℝ) * 2 ^ s := by
    rcases le_or_gt ((A : ℝ) / ZW - (B : ℝ) / ZW) 0 with hneg | hpos
    · have : (0 : ℝ) ≤ (Aup : ℝ) * 2 ^ s := by positivity
      nlinarith [hZWtR]
    · have hTge : (A : ℝ) / ZW - (B : ℝ) / ZW ≤ (T : ℝ) / ZW := by
        rw [div_sub_div_same, div_le_div_iff₀ hZWR hZWR]
        nlinarith [h2R, hZWR]
      have hZWtle : (ZWt : ℝ) ≤ 2 ^ s * 2 ^ (s * (ell - q)) * ZW := by
        rw [hsplit] at h4R; linarith
      calc ((A : ℝ) / ZW - (B : ℝ) / ZW) * ZWt
          ≤ ((T : ℝ) / ZW) * (2 ^ s * 2 ^ (s * (ell - q)) * ZW) := by
            refine mul_le_mul hTge hZWtle (le_of_lt hZWtR) (by positivity)
        _ = (T : ℝ) * 2 ^ (s * (ell - q)) * 2 ^ s := by field_simp
        _ ≤ (Aup : ℝ) * 2 ^ s := by nlinarith [h1R, hps]
  nlinarith [hkey, hbad, hZWtR, hZWR]

end Rate

end UniqueGames.DKKMS
