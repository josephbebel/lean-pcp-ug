import Hardness.BhangaleKhot.Emitter.Joint
import UniqueGames.DKKMS.Reduction.Folded

/-!
# A- and B-vertices of the emitter, and the two local equality tests

A valid A-slot `a = t * NA + c` names the `AVertex` `aV a = (U_t, emb(W_c))`: `U_t` is the tuple of
equations with index `t` (`Uof`), `W_c = grOf (3k) ℓ c` is the `c`-th `ℓ`-dimensional subspace of
the local space `F₂^{3k}`, and `emb` copies a local vector onto the tuple's variables through the
slot map `μ`. A valid B-slot `b` names the `BVertex` `bV b = (V_{t,r}, emb(W'_{c'}))`, with
`V_{t,r} = Vset t r` the variable set selected by the restriction code `r`.

The local tests the emitter runs, which only look at the `F₂^{3k}` data of two slots, are exactly
the global relations:

* `foldA_iff`: `foldA a' a ↔ FoldRel (aV a') (aV a)`;
* `beqB_iff`: `beqB b' b ↔ bV b' = bV b`.
-/

noncomputable section

namespace Hardness.BhangaleKhot.Poly.FE

open UniqueGames.DKKMS UniqueGames.DKKMS.ThreeLin

open scoped BigOperators
open Boolean Grassmann

/-! ## Codes -/

theorem finrank_grOf {d d' c : ℕ} (h : c < NG d d') : Module.finrank F2 (grOf d d' c) = d' := by
  unfold grOf
  rw [dif_pos h]
  exact ((Fintype.equivFin (GrVertex d' (Fin d → F2))).symm ⟨c, h⟩).2

theorem grOf_inj {d d' c c' : ℕ} (h : c < NG d d') (h' : c' < NG d d')
    (heq : grOf d d' c = grOf d d' c') : c = c' := by
  unfold grOf at heq
  rw [dif_pos h, dif_pos h'] at heq
  have := (Fintype.equivFin (GrVertex d' (Fin d → F2))).symm.injective (Subtype.ext heq)
  exact congrArg Fin.val this

theorem exists_grOf {d d' : ℕ} (W : Submodule F2 (Fin d → F2)) (hW : Module.finrank F2 W = d') :
    ∃ c < NG d d', grOf d d' c = W := by
  set x : GrVertex d' (Fin d → F2) := ⟨W, hW⟩
  have h := Fin.isLt (Fintype.equivFin (GrVertex d' (Fin d → F2)) x)
  refine ⟨Fintype.equivFin (GrVertex d' (Fin d → F2)) x, h, ?_⟩
  unfold grOf
  split_ifs with h'
  · exact congrArg Subtype.val ((congrArg (Fintype.equivFin (GrVertex d' (Fin d → F2))).symm
      (Fin.eta _ h')).trans (Equiv.symm_apply_apply _ x))
  · exact absurd h h'

variable {Pa : Params} {I : BundledThreeLin} (hk : 0 < Pa.k)

/-! ## A-vertices -/

theorem validA_spec {a : ℕ} (ha : validA Pa I a = true) :
    validT I Pa.k (aT Pa a) = true ∧ goodA Pa (aC Pa a) := by
  unfold validA at ha
  simp only [Bool.and_eq_true, decide_eq_true_eq] at ha
  exact ha

/-- The `A`-vertex of a valid A-slot `a`: the tuple `Uof` of its tuple index, with the subspace
`grOf (3k) ℓ (aC a)` copied onto the tuple's variables by `emb`. -/
def aV {a : ℕ} (ha : validA Pa I a = true) : AVertex I.inst Pa.k (Pa.e + 1) where
  U := Uof hk (validA_spec ha).1
  card_U := card_Uof hk _
  legit := legit_Uof hk _
  legitB := legitB_Uof hk _
  L := (grOf (3 * Pa.k) (Pa.e + 1) (aC Pa a)).map (emb (μ hk (validA_spec ha).1))
  finrank_L := by rw [finrank_map_emb, finrank_grOf (validA_spec ha).2.1]
  L_le := map_emb_le_varSpace hk _ _
  L_inf := by
    rw [← map_emb_Hloc hk (validA_spec ha).1,
      ← Submodule.map_inf _ (emb_injective (μ_injective hk _)), (validA_spec ha).2.2,
      Submodule.map_bot]

theorem aV_L {a : ℕ} (ha : validA Pa I a = true) :
    (aV hk ha).L = (grOf (3 * Pa.k) (Pa.e + 1) (aC Pa a)).map (emb (μ hk (validA_spec ha).1)) := rfl

theorem aV_H {a : ℕ} (ha : validA Pa I a = true) :
    (aV hk ha).H = (Hloc Pa.k).map (emb (μ hk (validA_spec ha).1)) :=
  (map_emb_Hloc hk _).symm

/-- **The local folding test is the folding relation.** For valid A-slots, `foldA a' a` holds iff
`FoldRel (aV a') (aV a)`. -/
theorem foldA_iff {a' a : ℕ} (ha' : validA Pa I a' = true) (ha : validA Pa I a = true) :
    foldA Pa I a' a = true ↔ FoldRel (aV hk ha') (aV hk ha) := by
  have hv : AllValid I Pa.k [aT Pa a', aT Pa a] 2 :=
    allValid_two (validA_spec ha').1 (validA_spec ha).1
  unfold foldA foldLoc
  simp only [decide_eq_true_eq, map_blkMap hk hv]
  rw [sup3_map_iff (emb_le_suppSub hk hv (by norm_num) _) (emb_le_suppSub hk hv (by norm_num) _)
    (emb_le_suppSub hk hv (by norm_num) _) (emb_le_suppSub hk hv (by norm_num) _)
    (emb_le_suppSub hk hv (by norm_num) _) (emb_le_suppSub hk hv (by norm_num) _)]
  unfold FoldRel
  rw [aV_H, aV_H]
  rfl

/-! ## B-vertices -/

theorem validB_spec {b : ℕ} (hb : validB Pa I b = true) :
    validT I Pa.k (bT Pa b) = true ∧ goodB Pa (bR Pa b) (bC Pa b) := by
  unfold validB at hb
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
  exact hb

/-- The `B`-vertex of a valid B-slot `b`: the variable set `Vset` of its tuple and restriction
code, with the subspace `grOf (3k) (ℓ - 1) (bC b)` copied onto the tuple's variables by `emb`. -/
def bV {b : ℕ} (hb : validB Pa I b = true) : BVertex (Fin I.n) (Pa.e + 1) where
  V := Vset hk (validB_spec hb).1 (bR Pa b)
  L := (grOf (3 * Pa.k) Pa.e (bC Pa b)).map (emb (μ hk (validB_spec hb).1))
  finrank_L := by rw [finrank_map_emb, finrank_grOf (validB_spec hb).2.1, Nat.add_sub_cancel]
  L_le := (Submodule.map_mono (validB_spec hb).2.2).trans (map_emb_XV_le hk _ _)

theorem bVertex_ext {v w : BVertex (Fin I.n) (Pa.e + 1)} (hV : v.V = w.V) (hL : v.L = w.L) : v = w := by
  cases v
  cases w
  simp only at hV hL
  subst hV
  subst hL
  rfl

/-- **The local B-vertex test is equality of B-vertices.** For valid B-slots, `beqB b' b` holds iff
`bV b' = bV b`. -/
theorem beqB_iff {b' b : ℕ} (hb' : validB Pa I b' = true) (hb : validB Pa I b = true) :
    beqB Pa I b' b = true ↔ bV hk hb' = bV hk hb := by
  have hv : AllValid I Pa.k [bT Pa b', bT Pa b] 2 :=
    allValid_two (validB_spec hb').1 (validB_spec hb).1
  unfold beqB beqLoc
  simp only [decide_eq_true_eq]
  have hP : ∀ (s s' : Fin (3 * Pa.k)), pat I Pa.k [bT Pa b', bT Pa b] 2
      (bidx 0 (by norm_num) s) (bidx 1 (by norm_num) s') = true ↔
      μ hk (validB_spec hb').1 s = μ hk (validB_spec hb).1 s' := by
    intro s s'
    rw [pat_eq hk hv, decide_eq_true_iff, νJ_bidx hk hv (by norm_num : 0 < 2),
      νJ_bidx hk hv (by norm_num : 1 < 2)]
    exact Iff.rfl
  simp only [hP]
  rw [map_blkMap hk hv (by norm_num : 0 < 2), map_blkMap hk hv (by norm_num : 1 < 2),
    map_eq_iff (emb_le_suppSub hk hv (by norm_num) _) (emb_le_suppSub hk hv (by norm_num) _)]
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine bVertex_ext ?_ h3
    ext i
    show i ∈ Vset hk _ _ ↔ i ∈ Vset hk _ _
    rw [mem_Vset, mem_Vset]
    constructor
    · rintro ⟨s, hs, rfl⟩
      obtain ⟨s', hs', he⟩ := h1 s hs
      exact ⟨s', hs', he.symm⟩
    · rintro ⟨s', hs', rfl⟩
      obtain ⟨s, hs, he⟩ := h2 s' hs'
      exact ⟨s, hs, he⟩
  · intro h
    have hV : Vset hk (validB_spec hb').1 (bR Pa b') = Vset hk (validB_spec hb).1 (bR Pa b) :=
      congrArg BVertex.V h
    have hL := congrArg BVertex.L h
    refine ⟨fun s hs => ?_, fun s' hs' => ?_, hL⟩
    · have : μ hk (validB_spec hb').1 s ∈ Vset hk (validB_spec hb).1 (bR Pa b) := by
        rw [← hV, mem_Vset]
        exact ⟨s, hs, rfl⟩
      obtain ⟨s', hs', he⟩ := (mem_Vset hk _ _ _).1 this
      exact ⟨s', hs', he.symm⟩
    · have : μ hk (validB_spec hb).1 s' ∈ Vset hk (validB_spec hb').1 (bR Pa b') := by
        rw [hV, mem_Vset]
        exact ⟨s', hs', rfl⟩
      obtain ⟨s, hs, he⟩ := (mem_Vset hk _ _ _).1 this
      exact ⟨s, hs, he⟩

end Hardness.BhangaleKhot.Poly.FE
