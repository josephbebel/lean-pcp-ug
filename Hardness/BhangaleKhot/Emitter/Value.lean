import Hardness.BhangaleKhot.Emitter.Transfer

/-!
# Values and strong-completeness certificates of the emitted folded game

`foldedCore` (equal to `foldedMult` by `foldedMult_eq`) is the explicit `MultWeightedGame`
presentation of the folded game `G` of Dinur–Khot–Kindler–Minzer–Safra (DKKMS), indexed by
natural numbers. This file shows that it has the same values as `G`:

* `total_eq`: the emitted total multiplicity is `Kc · goodMass`, hence positive (`total_pos`);
* `value_pull`: every assignment of the emitted game has the value of an assignment of the folded
  game (labels pulled back through the class coordinates, `pullAssign`);
* `strongYes_push`: an assignment of the folded game satisfying every edge outside a set of
  classes of small mass gives a `StrongYesA` certificate for the emitted game.
-/

noncomputable section

namespace Hardness.BhangaleKhot.Poly.FE

open UniqueGames.DKKMS UniqueGames.DKKMS.ThreeLin

open scoped BigOperators
open Grassmann

/-! ## First slots are unique in their class -/

theorem gfirst_unique {N : ℕ} {valid : ℕ → Bool} {rel : ℕ → ℕ → Bool} {α : Type*} {key : ℕ → α}
    (hrel : ∀ a b, valid a = true → valid b = true → (rel a b = true ↔ key a = key b))
    (hlt : ∀ a, valid a = true → a < N) {a a' : ℕ} (ha : gfirst N valid rel a = true)
    (ha' : gfirst N valid rel a' = true) (hk : key a = key a') : a = a' := by
  have h1 := gfirst_spec ha
  have h2 := gfirst_spec ha'
  have := (grep_eq_iff hrel hlt h1.1 h2.1).2 hk
  rw [h1.2, h2.2] at this
  exact this

variable {Pa : Params} {I : BundledThreeLin} (hP : Good Pa) (hne : (legitTuples I.inst Pa.k).Nonempty)
include hP

/-! ## The total -/

theorem total_eq :
    ((∑ q : Fin (nE Pa I), multE Pa I q : ℕ) : ℝ)
      = Kc Pa I * goodMass I.inst (βof Pa) (Pa.e + 1) Pa.k := by
  have := sum_multE hP (I := I) (fun _ => 1) (fun _ => 1) (fun _ _ => rfl)
  simp only [mul_one] at this
  rw [Nat.cast_sum, this, sum_edgeWeight_validGoodEdges]

include hne in
theorem total_pos : 0 < ∑ q : Fin (nE Pa I), multE Pa I q := by
  have h := total_eq hP (I := I)
  have hpos : 0 < Kc Pa I * goodMass I.inst (βof Pa) (Pa.e + 1) Pa.k :=
    mul_pos (Kc_pos hP hne) (goodMass_pos hP.h0 hP.h1 hne hP.hell hP.hlk')
  rw [← h] at hpos
  exact_mod_cast hpos

include hne in
theorem foldedMult_eq : foldedMult Pa I = foldedCore Pa I (total_pos hP hne) := by
  unfold foldedMult
  rw [dif_pos (total_pos hP hne)]

/-! ## Class numbers of an edge's endpoints -/

theorem clsA_lt {a : ℕ} (ha : validA Pa I a = true) : clsA Pa I a < nAv Pa I :=
  lt_of_lt_of_le (gcls_lt (keyA_rel hP.k_pos I.regular.thin) (fun _ h => validA_lt h) ha)
    (le_max_left _ _)

theorem clsB_lt {b : ℕ} (hb : validB Pa I b = true) : clsB Pa I b < nBv Pa I :=
  lt_of_lt_of_le (gcls_lt (keyB_rel (I := I) hP.k_pos) (fun _ h => validB_lt h) hb)
    (le_max_left _ _)

theorem leftIdx_eq (htot : 0 < ∑ q : Fin (nE Pa I), multE Pa I q) {q : Fin (nE Pa I)}
    (h : validE Pa I q = true) :
    (foldedCore Pa I htot).leftIdx q = clsA Pa I (qA Pa q) := by
  show (if validE Pa I q then clsA Pa I (qA Pa q) else 0) % nAv Pa I = _
  rw [if_pos h, Nat.mod_eq_of_lt (clsA_lt hP (validA_qA h))]

theorem rightIdx_eq (htot : 0 < ∑ q : Fin (nE Pa I), multE Pa I q) {q : Fin (nE Pa I)}
    (h : validE Pa I q = true) :
    (foldedCore Pa I htot).rightIdx q = clsB Pa I (qB Pa q) := by
  show (if validE Pa I q then clsB Pa I (qB Pa q) else 0) % nBv Pa I = _
  rw [if_pos h, Nat.mod_eq_of_lt (clsB_lt hP (validE_spec h).1)]

theorem isFirstA_ancA {q : ℕ} (h : validE Pa I q = true) : isFirstA Pa I (ancA Pa I q) = true :=
  gfirst_grep (keyA_rel hP.k_pos I.regular.thin) (fun _ h => validA_lt h) (validA_qA h)

theorem isFirstB_ancB {q : ℕ} (h : validE Pa I q = true) : isFirstB Pa I (ancB Pa I q) = true :=
  gfirst_grep (keyB_rel (I := I) hP.k_pos) (fun _ h => validB_lt h) (validE_spec h).1

theorem clsA_ancA {q : ℕ} (h : validE Pa I q = true) :
    clsA Pa I (ancA Pa I q) = clsA Pa I (qA Pa q) :=
  gcls_grep (keyA_rel hP.k_pos I.regular.thin) (fun _ h => validA_lt h) (validA_qA h)

theorem clsB_ancB {q : ℕ} (h : validE Pa I q = true) :
    clsB Pa I (ancB Pa I q) = clsB Pa I (qB Pa q) :=
  gcls_grep (keyB_rel (I := I) hP.k_pos) (fun _ h => validB_lt h) (validE_spec h).1

/-- A first A-slot with a given class object is the anchor of any edge in that class. -/
theorem eq_ancA_of_mk {q a : ℕ} (h : validE Pa I q = true) (ha : validA Pa I a = true)
    (hf : isFirstA Pa I a = true)
    (hC : (FoldedVertex.mk (aV hP.k_pos ha) : FoldedVertex I.regular.thin Pa.k (Pa.e + 1))
      = FoldedVertex.mk (aV hP.k_pos (validA_ancA hP.k_pos h))) : a = ancA Pa I q := by
  refine gfirst_unique (keyA_rel hP.k_pos I.regular.thin) (fun _ h => validA_lt h) hf
    (isFirstA_ancA hP h) ?_
  unfold keyA
  rw [dif_pos ha, dif_pos (validA_ancA hP.k_pos h), hC]

theorem eq_ancA_of_cls {q a : ℕ} (h : validE Pa I q = true) (hf : isFirstA Pa I a = true)
    (hc : clsA Pa I a = clsA Pa I (qA Pa q)) : a = ancA Pa I q := by
  have ha := (gfirst_spec hf).1
  refine gfirst_unique (keyA_rel hP.k_pos I.regular.thin) (fun _ h => validA_lt h) hf
    (isFirstA_ancA hP h) ?_
  rw [← clsA_ancA hP h] at hc
  exact (gcls_eq_iff (keyA_rel hP.k_pos I.regular.thin) (fun _ h => validA_lt h) ha
    (validA_ancA hP.k_pos h)).1 hc

theorem eq_ancB_of_bV {q b : ℕ} (h : validE Pa I q = true) (hb : validB Pa I b = true)
    (hf : isFirstB Pa I b = true) (hv : bV hP.k_pos hb = bV hP.k_pos (validB_ancB hP.k_pos h)) :
    b = ancB Pa I q := by
  refine gfirst_unique (keyB_rel (I := I) hP.k_pos) (fun _ h => validB_lt h) hf
    (isFirstB_ancB hP h) ?_
  unfold keyB
  rw [dif_pos hb, dif_pos (validB_ancB hP.k_pos h), hv]

theorem eq_ancB_of_cls {q b : ℕ} (h : validE Pa I q = true) (hf : isFirstB Pa I b = true)
    (hc : clsB Pa I b = clsB Pa I (qB Pa q)) : b = ancB Pa I q := by
  have hb := (gfirst_spec hf).1
  refine gfirst_unique (keyB_rel (I := I) hP.k_pos) (fun _ h => validB_lt h) hf
    (isFirstB_ancB hP h) ?_
  rw [← clsB_ancB hP h] at hc
  exact (gcls_eq_iff (keyB_rel (I := I) hP.k_pos) (fun _ h => validB_lt h) hb
    (validB_ancB hP.k_pos h)).1 hc

/-! ## Labels named through a member -/

theorem coordA'_label {a : ℕ} (ha : validA Pa I a = true)
    (f : ∀ C : FoldedVertex I.regular.thin Pa.k (Pa.e + 1), LocalFun C.repSpace)
    {C : FoldedVertex I.regular.thin Pa.k (Pa.e + 1)} (e : FoldedVertex.mk (aV hP.k_pos ha) = C) :
    coordA' hP.k_pos ha e (f C) = coordA' hP.k_pos ha rfl (f (FoldedVertex.mk (aV hP.k_pos ha))) := by
  subst e
  rfl

theorem coordB'_label {b : ℕ} (hb : validB Pa I b = true)
    (f : ∀ v : BVertex (Fin I.n) (Pa.e + 1), LocalFun v.L)
    {v : BVertex (Fin I.n) (Pa.e + 1)} (e : bV hP.k_pos hb = v) :
    coordB' hP.k_pos hb e (f v) = coordB' hP.k_pos hb rfl (f (bV hP.k_pos hb)) := by
  subst e
  rfl

/-! ## NO: pulling an assignment back -/

section Pull

variable (htot : 0 < ∑ q : Fin (nE Pa I), multE Pa I q)
  (c : (foldedCore Pa I htot).toWeighted.game.Assignment)

open Grassmann
open Classical in
/-- The folded label of a class: the emitted label of its number, decoded at its first slot. -/
def pullA (C : FoldedVertex I.regular.thin Pa.k (Pa.e + 1)) : LocalFun C.repSpace :=
  if hC : ∃ a, ∃ ha : validA Pa I a = true, isFirstA Pa I a = true ∧
      (FoldedVertex.mk (aV hP.k_pos ha) : FoldedVertex I.regular.thin Pa.k (Pa.e + 1)) = C then
    (coordEquivA hP.k_pos hC.choose_spec.choose hC.choose_spec.choose_spec.2).symm
      (lv (c.labelA ⟨clsA Pa I hC.choose % nAv Pa I, Nat.mod_lt _ (nAv_pos Pa I)⟩))
  else 0

open Grassmann
open Classical in
/-- The folded label of a B-vertex: the emitted label of its number, decoded at its first slot. -/
def pullB (v : BVertex (Fin I.n) (Pa.e + 1)) : LocalFun v.L :=
  if hv : ∃ b, ∃ hb : validB Pa I b = true, isFirstB Pa I b = true ∧ bV hP.k_pos hb = v then
    (coordEquivB hP.k_pos hv.choose_spec.choose hv.choose_spec.choose_spec.2).symm
      (lv (c.labelB ⟨clsB Pa I hv.choose % nBv Pa I, Nat.mod_lt _ (nBv_pos Pa I)⟩))
  else 0

/-- The assignment of the folded game `G` pulled back from the assignment `c` of the emitted game,
with labels `pullA` and `pullB`. -/
def pullAssign : (G Pa hP I hne).Assignment where
  labelA C := pullA hP htot c C
  labelB v := pullB hP htot c v

theorem coordA_pullA {q : ℕ} (h : validE Pa I q = true) :
    coordA' hP.k_pos (validA_ancA hP.k_pos h) (left_gOf' hP hne h)
        (pullA hP htot c ((G Pa hP I hne).left (gOf hP.k_pos h)))
      = lv (c.labelA ⟨clsA Pa I (qA Pa q), clsA_lt hP (validA_qA h)⟩) := by
  have hex : ∃ a, ∃ ha : validA Pa I a = true, isFirstA Pa I a = true ∧
      (FoldedVertex.mk (aV hP.k_pos ha) : FoldedVertex I.regular.thin Pa.k (Pa.e + 1))
        = (G Pa hP I hne).left (gOf hP.k_pos h) :=
    ⟨_, validA_ancA hP.k_pos h, isFirstA_ancA hP h, left_gOf' hP hne h⟩
  unfold pullA
  rw [dif_pos hex]
  have hch : hex.choose = ancA Pa I q :=
    eq_ancA_of_mk hP h hex.choose_spec.choose hex.choose_spec.choose_spec.1
      (hex.choose_spec.choose_spec.2.trans (left_gOf' hP hne h).symm)
  rw [coordA'_congr hP.k_pos hch.symm (validA_ancA hP.k_pos h) hex.choose_spec.choose
    (left_gOf' hP hne h) hex.choose_spec.choose_spec.2]
  have := (coordEquivA hP.k_pos hex.choose_spec.choose hex.choose_spec.choose_spec.2).apply_symm_apply
    (lv (c.labelA ⟨clsA Pa I hex.choose % nAv Pa I, Nat.mod_lt _ (nAv_pos Pa I)⟩))
  refine this.trans ?_
  congr 2
  apply Fin.ext
  show clsA Pa I hex.choose % nAv Pa I = clsA Pa I (qA Pa q)
  rw [hch, clsA_ancA hP h, Nat.mod_eq_of_lt (clsA_lt hP (validA_qA h))]

theorem coordB_pullB {q : ℕ} (h : validE Pa I q = true) :
    coordB' hP.k_pos (validB_ancB hP.k_pos h) (right_gOf hP hne h)
        (pullB hP htot c ((G Pa hP I hne).right (gOf hP.k_pos h)))
      = lv (c.labelB ⟨clsB Pa I (qB Pa q), clsB_lt hP (validE_spec h).1⟩) := by
  have hex : ∃ b, ∃ hb : validB Pa I b = true, isFirstB Pa I b = true ∧
      bV hP.k_pos hb = (G Pa hP I hne).right (gOf hP.k_pos h) :=
    ⟨_, validB_ancB hP.k_pos h, isFirstB_ancB hP h, right_gOf hP hne h⟩
  unfold pullB
  rw [dif_pos hex]
  have hch : hex.choose = ancB Pa I q :=
    eq_ancB_of_bV hP h hex.choose_spec.choose hex.choose_spec.choose_spec.1
      (hex.choose_spec.choose_spec.2.trans (right_gOf hP hne h).symm)
  rw [coordB'_congr hP.k_pos hch.symm (validB_ancB hP.k_pos h) hex.choose_spec.choose
    (right_gOf hP hne h) hex.choose_spec.choose_spec.2]
  have := (coordEquivB hP.k_pos hex.choose_spec.choose hex.choose_spec.choose_spec.2).apply_symm_apply
    (lv (c.labelB ⟨clsB Pa I hex.choose % nBv Pa I, Nat.mod_lt _ (nBv_pos Pa I)⟩))
  refine this.trans ?_
  congr 2
  apply Fin.ext
  show clsB Pa I hex.choose % nBv Pa I = clsB Pa I (qB Pa q)
  rw [hch, clsB_ancB hP h, Nat.mod_eq_of_lt (clsB_lt hP (validE_spec h).1)]

/-- **An emitted edge is satisfied iff its folded edge is.** -/
theorem satisfies_pull (q : Fin (nE Pa I)) (h : validE Pa I q = true) :
    (G Pa hP I hne).Satisfies (pullAssign hP hne htot c) (gOf hP.k_pos h)
      ↔ (foldedCore Pa I htot).toWeighted.game.Satisfies c q := by
  show (G Pa hP I hne).accepts _ _ _ ↔ _
  rw [accepts_gOf_iff hP hne h]
  show accFn Pa I q (coordA' hP.k_pos (validA_ancA hP.k_pos h) (left_gOf' hP hne h)
      (pullA hP htot c ((G Pa hP I hne).left (gOf hP.k_pos h))))
    = coordB' hP.k_pos (validB_ancB hP.k_pos h) (right_gOf hP hne h)
      (pullB hP htot c ((G Pa hP I hne).right (gOf hP.k_pos h))) ↔ _
  rw [coordA_pullA hP hne htot c h, coordB_pullB hP hne htot c h]
  show _ ↔ decide (accFn Pa I q (lv (c.labelA ⟨(foldedCore Pa I htot).leftIdx q, _⟩))
    = lv (c.labelB ⟨(foldedCore Pa I htot).rightIdx q, _⟩)) = true
  rw [decide_eq_true_iff]
  have hl : c.labelA ⟨(foldedCore Pa I htot).leftIdx q, (foldedCore Pa I htot).leftIdx_lt q⟩
      = c.labelA ⟨clsA Pa I (qA Pa q), clsA_lt hP (validA_qA h)⟩ := by
    congr 1
    exact Fin.ext (leftIdx_eq hP htot h)
  have hr : c.labelB ⟨(foldedCore Pa I htot).rightIdx q, (foldedCore Pa I htot).rightIdx_lt q⟩
      = c.labelB ⟨clsB Pa I (qB Pa q), clsB_lt hP (validE_spec h).1⟩ := by
    congr 1
    exact Fin.ext (rightIdx_eq hP htot h)
  rw [hl, hr]

end Pull

/-! ## Values -/

/-- **The emitted game's value is the folded game's value of the pulled-back assignment.** For
every assignment `c` of the emitted game, its value equals the value of `pullAssign c` in `G`. -/
theorem value_pull (htot : 0 < ∑ q : Fin (nE Pa I), multE Pa I q)
    (c : (foldedCore Pa I htot).toWeighted.game.Assignment) :
    (foldedCore Pa I htot).toWeighted.game.value c
      = (G Pa hP I hne).value (pullAssign hP hne htot c) := by
  classical
  have hT := total_eq hP (I := I)
  have hgM : 0 < goodMass I.inst (βof Pa) (Pa.e + 1) Pa.k :=
    goodMass_pos hP.h0 hP.h1 hne hP.hell hP.hlk'
  have hKc := Kc_pos hP hne
  set F : ℕ → ℝ := fun n => if hn : n < nE Pa I then
    (if (foldedCore Pa I htot).toWeighted.game.Satisfies c ⟨n, hn⟩ then 1 else 0) else 0 with hFdef
  set Gf : GoodEdge I.inst (Pa.e + 1) Pa.k → ℝ := fun x =>
    if (G Pa hP I hne).Satisfies (pullAssign hP hne htot c) x then 1 else 0 with hGdef
  have hFG : ∀ q (h : validE Pa I q = true), F q = Gf (gOf hP.k_pos h) := by
    intro q h
    have hsp := satisfies_pull hP hne htot c ⟨q, validE_lt h⟩ h
    simp only [hFdef, hGdef, dif_pos (validE_lt h)]
    by_cases hs : (foldedCore Pa I htot).toWeighted.game.Satisfies c ⟨q, validE_lt h⟩
    · rw [if_pos hs, if_pos (hsp.2 hs)]
    · rw [if_neg hs, if_neg (fun h' => hs (hsp.1 h'))]
  have hsum := sum_multE hP F Gf hFG
  have hL : (foldedCore Pa I htot).toWeighted.game.value c
      = (∑ q : Fin (nE Pa I), (multE Pa I q : ℝ) * F q)
          / ((∑ q : Fin (nE Pa I), multE Pa I q : ℕ) : ℝ) := by
    rw [WeightedGame.value, wexp, Finset.sum_div]
    refine Finset.sum_congr rfl fun q _ => ?_
    have hFq : F q = if (foldedCore Pa I htot).toWeighted.game.Satisfies c q then 1 else 0 := by
      simp only [hFdef]
      rw [dif_pos (show (q : ℕ) < nE Pa I from q.2)]
    rw [hFq]
    show (multE Pa I q : ℝ) / ((∑ q : Fin (nE Pa I), multE Pa I q : ℕ) : ℝ) * _ = _
    ring
  have hR : (G Pa hP I hne).value (pullAssign hP hne htot c)
      = (∑ x ∈ validGoodEdges I.inst (Pa.e + 1) Pa.k,
          edgeWeight I.inst (βof Pa) (Pa.e + 1) Pa.k x.1 * Gf x)
          / goodMass I.inst (βof Pa) (Pa.e + 1) Pa.k := by
    rw [WeightedGame.value, wexp, Finset.sum_div]
    refine Finset.sum_congr rfl fun x _ => ?_
    show edgeWeight I.inst (βof Pa) (Pa.e + 1) Pa.k x.1 / goodMass I.inst (βof Pa) (Pa.e + 1) Pa.k
      * _ = _
    ring
  rw [hL, hR, hsum, hT]
  field_simp

/-! ## YES: pushing an assignment forward -/

section Push

variable (c : (G Pa hP I hne).Assignment)

theorem coordA'_self_congr {a a' : ℕ} (haa : a = a') (ha : validA Pa I a = true)
    (ha' : validA Pa I a' = true) :
    coordA' hP.k_pos ha rfl (c.labelA (FoldedVertex.mk (aV hP.k_pos ha)))
      = coordA' hP.k_pos ha' rfl (c.labelA (FoldedVertex.mk (aV hP.k_pos ha'))) := by
  subst haa
  rfl

theorem coordB'_self_congr {b b' : ℕ} (hbb : b = b') (hb : validB Pa I b = true)
    (hb' : validB Pa I b' = true) :
    coordB' hP.k_pos hb rfl (c.labelB (bV hP.k_pos hb))
      = coordB' hP.k_pos hb' rfl (c.labelB (bV hP.k_pos hb')) := by
  subst hbb
  rfl

open Classical in
/-- The emitted label of a class number: the folded label of its class, in coordinates. -/
def pushA (i : ℕ) : Fin (2 ^ (Pa.e + 1)) :=
  if hi : ∃ a, ∃ ha : validA Pa I a = true, isFirstA Pa I a = true ∧ clsA Pa I a = i then
    lvInv (coordA' hP.k_pos hi.choose_spec.choose rfl
      (c.labelA (FoldedVertex.mk (aV hP.k_pos hi.choose_spec.choose))))
  else lvInv 0

open Classical in
/-- The emitted label of a B-class number: the folded label of its B-vertex, in coordinates. -/
def pushB (j : ℕ) : Fin (2 ^ Pa.e) :=
  if hj : ∃ b, ∃ hb : validB Pa I b = true, isFirstB Pa I b = true ∧ clsB Pa I b = j then
    lvInv (coordB' hP.k_pos hj.choose_spec.choose rfl (c.labelB (bV hP.k_pos hj.choose_spec.choose)))
  else lvInv 0

theorem lv_pushA {q : ℕ} (h : validE Pa I q = true) :
    lv (pushA hP hne c (clsA Pa I (qA Pa q)))
      = coordA' hP.k_pos (validA_ancA hP.k_pos h) (left_gOf' hP hne h)
          (c.labelA ((G Pa hP I hne).left (gOf hP.k_pos h))) := by
  have hex : ∃ a, ∃ ha : validA Pa I a = true, isFirstA Pa I a = true ∧
      clsA Pa I a = clsA Pa I (qA Pa q) :=
    ⟨_, validA_ancA hP.k_pos h, isFirstA_ancA hP h, clsA_ancA hP h⟩
  unfold pushA
  rw [dif_pos hex, lv_lvInv,
    coordA'_label hP (validA_ancA hP.k_pos h) (fun C => c.labelA C) (left_gOf' hP hne h)]
  exact coordA'_self_congr hP hne c (eq_ancA_of_cls hP h hex.choose_spec.choose_spec.1
    hex.choose_spec.choose_spec.2) _ _

theorem lv_pushB {q : ℕ} (h : validE Pa I q = true) :
    lv (pushB hP hne c (clsB Pa I (qB Pa q)))
      = coordB' hP.k_pos (validB_ancB hP.k_pos h) (right_gOf hP hne h)
          (c.labelB ((G Pa hP I hne).right (gOf hP.k_pos h))) := by
  have hex : ∃ b, ∃ hb : validB Pa I b = true, isFirstB Pa I b = true ∧
      clsB Pa I b = clsB Pa I (qB Pa q) :=
    ⟨_, validB_ancB hP.k_pos h, isFirstB_ancB hP h, clsB_ancB hP h⟩
  unfold pushB
  rw [dif_pos hex, lv_lvInv,
    coordB'_label hP (validB_ancB hP.k_pos h) (fun v => c.labelB v) (right_gOf hP hne h)]
  exact coordB'_self_congr hP hne c (eq_ancB_of_cls hP h hex.choose_spec.choose_spec.1
    hex.choose_spec.choose_spec.2) _ _

theorem mk_aV_congr {a a' : ℕ} (haa : a = a') (ha : validA Pa I a = true)
    (ha' : validA Pa I a' = true) :
    (FoldedVertex.mk (aV hP.k_pos ha) : FoldedVertex I.regular.thin Pa.k (Pa.e + 1))
      = FoldedVertex.mk (aV hP.k_pos ha') := by
  subst haa
  rfl

open Classical in
/-- The class numbers whose class satisfies `Bad`: the A-vertices of the emitted game removed in
the strong-completeness certificate. -/
def removedA (Bad : FoldedVertex I.regular.thin Pa.k (Pa.e + 1) → Prop) : Finset (Fin (nAv Pa I)) :=
  Finset.univ.filter fun i => ∃ a, ∃ ha : validA Pa I a = true,
    isFirstA Pa I a = true ∧ clsA Pa I a = i ∧ Bad (FoldedVertex.mk (aV hP.k_pos ha))

theorem mem_removedA_iff (Bad : FoldedVertex I.regular.thin Pa.k (Pa.e + 1) → Prop) {q : ℕ}
    (h : validE Pa I q = true) :
    (⟨clsA Pa I (qA Pa q), clsA_lt hP (validA_qA h)⟩ : Fin (nAv Pa I)) ∈ removedA hP Bad
      ↔ Bad ((G Pa hP I hne).left (gOf hP.k_pos h)) := by
  classical
  unfold removedA
  rw [Finset.mem_filter]
  constructor
  · rintro ⟨-, a, ha, hf, hc, hb⟩
    have hc' : clsA Pa I a = clsA Pa I (qA Pa q) := hc
    have haa := eq_ancA_of_cls hP h hf hc'
    rw [mk_aV_congr hP haa ha (validA_ancA hP.k_pos h), left_gOf' hP hne h] at hb
    exact hb
  · intro hb
    refine ⟨Finset.mem_univ _, _, validA_ancA hP.k_pos h, isFirstA_ancA hP h, clsA_ancA hP h, ?_⟩
    rw [left_gOf' hP hne h]
    exact hb

end Push

open Classical in
/-- **YES transfer.** If an assignment `c` of the folded game `G` satisfies every edge whose left
endpoint is not `Bad`, and the edges with `Bad` left endpoint have total weight at most `δ`, then
the emitted game has a `StrongYesA` certificate at deficiency `δ`. -/
theorem strongYes_push (htot : 0 < ∑ q : Fin (nE Pa I), multE Pa I q)
    (c : (G Pa hP I hne).Assignment) (Bad : FoldedVertex I.regular.thin Pa.k (Pa.e + 1) → Prop)
    {δ : ℝ}
    (hmass : ∑ x ∈ (G Pa hP I hne).edges.filter (fun x => Bad ((G Pa hP I hne).left x)),
      (G Pa hP I hne).weight x ≤ δ)
    (hsat : ∀ x ∈ (G Pa hP I hne).edges, ¬ Bad ((G Pa hP I hne).left x) →
      (G Pa hP I hne).Satisfies c x) :
    StrongYesA (foldedCore Pa I htot) δ := by
  classical
  have hk := hP.k_pos
  refine ⟨fun i => pushA hP hne c i, fun j => pushB hP hne c j, removedA hP Bad, ?_, ?_⟩
  · -- the removed mass
    set F : ℕ → ℝ := fun n => if hn : n < nE Pa I then
      (if (⟨(foldedCore Pa I htot).leftIdx ⟨n, hn⟩, (foldedCore Pa I htot).leftIdx_lt _⟩ :
        Fin (nAv Pa I)) ∈ removedA hP Bad then 1 else 0) else 0 with hFdef
    set Gf : GoodEdge I.inst (Pa.e + 1) Pa.k → ℝ := fun x =>
      if Bad ((G Pa hP I hne).left x) then 1 else 0 with hGdef
    have hFG : ∀ q (h : validE Pa I q = true), F q = Gf (gOf hk h) := by
      intro q h
      simp only [hFdef, hGdef, dif_pos (validE_lt h)]
      have hidx : (⟨(foldedCore Pa I htot).leftIdx ⟨q, validE_lt h⟩,
          (foldedCore Pa I htot).leftIdx_lt _⟩ : Fin (nAv Pa I))
          = ⟨clsA Pa I (qA Pa q), clsA_lt hP (validA_qA h)⟩ :=
        Fin.ext (leftIdx_eq hP htot (q := ⟨q, validE_lt h⟩) h)
      rw [hidx]
      by_cases hb : Bad ((G Pa hP I hne).left (gOf hk h))
      · rw [if_pos ((mem_removedA_iff hP hne Bad h).2 hb), if_pos hb]
      · rw [if_neg (fun hm => hb ((mem_removedA_iff hP hne Bad h).1 hm)), if_neg hb]
    have hsum := sum_multE hP F Gf hFG
    have hL : ∑ e ∈ Finset.univ.filter (fun e : Fin (nE Pa I) =>
          (⟨(foldedCore Pa I htot).leftIdx e, (foldedCore Pa I htot).leftIdx_lt e⟩ :
            Fin (nAv Pa I)) ∈ removedA hP Bad), (multE Pa I e : ℝ)
        = ∑ q : Fin (nE Pa I), (multE Pa I q : ℝ) * F q := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun q _ => ?_
      simp only [hFdef]
      rw [dif_pos (show (q : ℕ) < nE Pa I from q.2)]
      by_cases hm : (⟨(foldedCore Pa I htot).leftIdx q, (foldedCore Pa I htot).leftIdx_lt q⟩ :
          Fin (nAv Pa I)) ∈ removedA hP Bad
      · rw [if_pos hm, if_pos (show (⟨(foldedCore Pa I htot).leftIdx ⟨q, q.2⟩,
          (foldedCore Pa I htot).leftIdx_lt _⟩ : Fin (nAv Pa I)) ∈ removedA hP Bad from hm), mul_one]
      · rw [if_neg hm, if_neg (show ¬ (⟨(foldedCore Pa I htot).leftIdx ⟨q, q.2⟩,
          (foldedCore Pa I htot).leftIdx_lt _⟩ : Fin (nAv Pa I)) ∈ removedA hP Bad from hm), mul_zero]
    have hgM : 0 < goodMass I.inst (βof Pa) (Pa.e + 1) Pa.k :=
      goodMass_pos hP.h0 hP.h1 hne hP.hell hP.hlk'
    have hR : ∑ x ∈ validGoodEdges I.inst (Pa.e + 1) Pa.k,
          edgeWeight I.inst (βof Pa) (Pa.e + 1) Pa.k x.1 * Gf x
        ≤ goodMass I.inst (βof Pa) (Pa.e + 1) Pa.k * δ := by
      have e1 : ∑ x ∈ validGoodEdges I.inst (Pa.e + 1) Pa.k,
            edgeWeight I.inst (βof Pa) (Pa.e + 1) Pa.k x.1 * Gf x
          = goodMass I.inst (βof Pa) (Pa.e + 1) Pa.k *
            ∑ x ∈ (G Pa hP I hne).edges.filter (fun x => Bad ((G Pa hP I hne).left x)),
              (G Pa hP I hne).weight x := by
        rw [Finset.mul_sum, Finset.sum_filter]
        refine Finset.sum_congr rfl fun x _ => ?_
        simp only [hGdef]
        split_ifs with hb
        · show edgeWeight I.inst (βof Pa) (Pa.e + 1) Pa.k x.1 * 1
            = goodMass I.inst (βof Pa) (Pa.e + 1) Pa.k *
              (edgeWeight I.inst (βof Pa) (Pa.e + 1) Pa.k x.1 /
                goodMass I.inst (βof Pa) (Pa.e + 1) Pa.k)
          field_simp
        · simp
      rw [e1]
      exact mul_le_mul_of_nonneg_left hmass hgM.le
    refine le_trans (le_of_eq hL) ?_
    have hT : ((∑ e, (foldedCore Pa I htot).mult e : ℕ) : ℝ)
        = Kc Pa I * goodMass I.inst (βof Pa) (Pa.e + 1) Pa.k := total_eq hP
    rw [hsum, hT]
    have hKc := Kc_pos hP hne
    calc Kc Pa I * ∑ x ∈ validGoodEdges I.inst (Pa.e + 1) Pa.k,
          edgeWeight I.inst (βof Pa) (Pa.e + 1) Pa.k x.1 * Gf x
        ≤ Kc Pa I * (goodMass I.inst (βof Pa) (Pa.e + 1) Pa.k * δ) :=
          mul_le_mul_of_nonneg_left hR hKc.le
      _ = δ * (Kc Pa I * goodMass I.inst (βof Pa) (Pa.e + 1) Pa.k) := by ring
  · -- acceptance outside the removed classes
    intro q hm hnot
    have h : validE Pa I q = true := by
      by_contra hv
      have : multE Pa I q = 0 := multE_eq_zero (by simpa using hv)
      exact absurd hm (by simp [foldedCore, this])
    have hidx : (⟨(foldedCore Pa I htot).leftIdx q, (foldedCore Pa I htot).leftIdx_lt q⟩ :
        Fin (nAv Pa I)) = ⟨clsA Pa I (qA Pa q), clsA_lt hP (validA_qA h)⟩ :=
      Fin.ext (leftIdx_eq hP htot h)
    have hnB : ¬ Bad ((G Pa hP I hne).left (gOf hk h)) := by
      intro hb
      apply hnot
      show (⟨(foldedCore Pa I htot).leftIdx q, (foldedCore Pa I htot).leftIdx_lt q⟩ :
        Fin (nAv Pa I)) ∈ removedA hP Bad
      rw [hidx]
      exact (mem_removedA_iff hP hne Bad h).2 hb
    have hs := hsat (gOf hk h) (gOf_mem hk h) hnB
    have hacc := (accepts_gOf_iff hP hne h _ _).1 hs
    show decide (accFn Pa I q (lv (pushA hP hne c ((foldedCore Pa I htot).leftIdx q)))
      = lv (pushB hP hne c ((foldedCore Pa I htot).rightIdx q))) = true
    rw [leftIdx_eq hP htot h, rightIdx_eq hP htot h, lv_pushA hP hne c h, lv_pushB hP hne c h]
    exact decide_eq_true hacc

end Hardness.BhangaleKhot.Poly.FE
