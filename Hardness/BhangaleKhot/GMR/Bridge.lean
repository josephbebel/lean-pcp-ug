import Hardness.BhangaleKhot.GMR.GadgetQ
import Hardness.BhangaleKhot.Poly.UGView
import Hardness.BhangaleKhot.Poly.Rounding

/-!
# The encoded GMR digraph is the abstract one, up to rounding

The Maximum Acyclic Subgraph reduction of Guruswami–Manokaran–Raghavendra (GMR08, *Beating the
random ordering is hard*) maps a unique game to a weighted digraph. For a unique game `Q` over
`Fin L` (`Q.sA = Q.sB = L`), let `G = Q.toUG …` and `H = MaxAcyclic.masGraph G g.toReal ε`.
This file proves that the encoded instance `masMult g ε P L Q` presents `H` up to the rounding of
its weights:

* `eC : Fin nC ≃ MASEdge G m` (explicit mixed radix) and `vtxE : Fin nB × (Fin L → Fin m) ≃ Fin nV`
  send constraints to edges of `H` and vertices to vertices, commuting with source and target
  (`vert_zero_eq`, `vert_one_eq`);
* the multiplicity of `c` is `roundMult N wQ (eC c)` where `wQ` is the exact rational weight of
  `H` (`cmultN_eq_roundMult`, `wQ_cast`);
* hence `|fwdMass_enc O − fwdMass_H (O ∘ vtxE)| ≤ 2/P` (`abs_fwdMass_sub_le`) and
  `|masValue_enc − masValue_H| ≤ 2/P` (`abs_masValue_sub_le`).
-/

noncomputable section

namespace Hardness.BhangaleKhot.Poly.Apps.MAS

open UniqueGames.DKKMS BhangaleKhot.Poly BhangaleKhot.MaxAcyclic

open scoped BigOperators

/-! ## Sums over natural-number indices -/

theorem totalN_eq (Q : MultWeightedGame) : totalN Q = ∑ e : Fin Q.nE, Q.mult e := by
  unfold totalN
  rw [← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun e _ => ?_
  simp [multN, e.2]

theorem margN_eq (Q : MultWeightedGame) (u : ℕ) :
    margN Q u = ∑ e : Fin Q.nE, if Q.leftIdx e = u then Q.mult e else 0 := by
  unfold margN
  rw [← Fin.sum_univ_eq_sum_range (fun e => if leftN Q e = u then multN Q e else 0)]
  refine Finset.sum_congr rfl fun e _ => ?_
  simp [multN, leftN, e.2]

theorem headD_filter_eq_firstIn {n : ℕ} {p : ℕ → Bool} (h : ∃ x < n, p x = true) :
    ((List.range n).filter p).headD n = firstIn n p := by
  unfold firstIn
  rw [List.headD_eq_head?_getD, List.head?_filter]
  cases hf : (List.range n).find? p with
  | none =>
    exfalso
    obtain ⟨x, hx, hpx⟩ := h
    exact List.find?_eq_none.1 hf x (List.mem_range.2 hx) hpx
  | some r => rfl

section View

variable {Q : MultWeightedGame} {L : ℕ} (hA : Q.sA = L) (hB : Q.sB = L)
  (hU : Q.toWeighted.IsUniqueGame)

include hU in
/-- On a unique game, `permN` (the first `A`-label accepted against `B`-label `j`, found by search
over `range sA`) is `firstA`. -/
theorem permN_eq (e : Fin Q.nE) {j : ℕ} (hj : j < Q.sB) : permN Q e j = firstA Q e j := by
  unfold permN firstA
  have hacc : (fun σ => accN Q e σ j) = (fun σ => accNat Q e σ j) := by
    funext σ; simp [accN, e.2]
  rw [hacc]
  apply headD_filter_eq_firstIn
  obtain ⟨σ, hσ⟩ := acc_exists_A hU e ⟨j, hj⟩
  exact ⟨σ, σ.2, by rw [accNat_of_lt σ.2 ⟨j, hj⟩]; exact hσ⟩

/-! ## The exact rational weight -/

/-- The pair weight `w(e₁) w(e₂) / marg(u)`, in `ℚ`, from the multiplicities. -/
def pwQ (e₁ e₂ : Fin Q.nE) : ℚ :=
  if Q.leftIdx e₁ = Q.leftIdx e₂ then
    (Q.mult e₁ * Q.mult e₂ : ℚ) / ((totalN Q : ℚ) * (margN Q (Q.leftIdx e₁) : ℚ))
  else 0

theorem pwQ_cast (e₁ e₂ : Fin Q.nE) :
    ((pwQ e₁ e₂ : ℚ) : ℝ) = pairWeight (Q.toUG hA hB hU) e₁ e₂ := by
  classical
  have hM : (0 : ℝ) < ((∑ e', Q.mult e' : ℕ) : ℝ) := by exact_mod_cast Q.total_pos
  have hmarg : margL (Q.toUG hA hB hU) (⟨Q.leftIdx e₁, Q.leftIdx_lt e₁⟩ : Fin Q.nA)
      = (margN Q (Q.leftIdx e₁) : ℝ) / ((∑ e', Q.mult e' : ℕ) : ℝ) := by
    unfold margL
    rw [margN_eq, Nat.cast_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun e _ => ?_
    simp only [toUG_left, Fin.mk.injEq]
    split_ifs <;> simp [toUG_weight]
  unfold pwQ pairWeight
  simp only [toUG_left, Fin.mk.injEq]
  split_ifs with h
  · rw [hmarg, toUG_weight, toUG_weight, totalN_eq]
    push_cast
    by_cases h0 : (margN Q (Q.leftIdx e₁) : ℝ) = 0
    · rw [h0]; simp
    · field_simp
  · simp

/-- **The exact rational weight of an edge of `masGraph`:** the pair weight `pwQ e₁ e₂` times the
gadget weight `cQ g ε` of the gadget edge. -/
def wQ {m : ℕ} {η : ℝ} {t : ℕ} (g : GMRGadgetQ m η t) (ε : ℚ)
    (q : MASEdge (Q.toUG hA hB hU) m) : ℚ :=
  pwQ (q.1 : Fin Q.nE) (q.2.1 : Fin Q.nE) * cQ g ε (q.2.2.1, q.2.2.2)

variable {m : ℕ} {η : ℝ} {t : ℕ} (g : GMRGadgetQ m η t) {ε : ℚ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1)

/-- The noise as a point of `[0, 1]`. -/
def epsI (h0 : 0 ≤ ε) (h1 : ε ≤ 1) : Set.Icc (0 : ℝ) 1 :=
  ⟨(ε : ℝ), by exact_mod_cast h0, by exact_mod_cast h1⟩

include h0 h1 in
theorem wQ_cast (q : MASEdge (Q.toUG hA hB hU) m) :
    ((wQ hA hB hU g ε q : ℚ) : ℝ) = (masGraph (Q.toUG hA hB hU) g.toReal (epsI h0 h1)).weight q := by
  simp only [wQ, Rat.cast_mul, pwQ_cast hA hB hU, cQ_cast, masGraph, epsI]
  ring

include h0 h1 in
theorem wQ_nonneg (q : MASEdge (Q.toUG hA hB hU) m) : 0 ≤ wQ hA hB hU g ε q := by
  have : (0 : ℝ) ≤ ((wQ hA hB hU g ε q : ℚ) : ℝ) := by
    rw [wQ_cast hA hB hU g h0 h1]; exact WDigraph.weight_nonneg _ _
  exact_mod_cast this

include h0 h1 in
theorem sum_wQ : ∑ q, wQ hA hB hU g ε q = 1 := by
  have : ((∑ q, wQ hA hB hU g ε q : ℚ) : ℝ) = 1 := by
    rw [Rat.cast_sum]
    simp only [wQ_cast hA hB hU g h0 h1]
    exact WDigraph.weight_total _
  exact_mod_cast this

end View


/-! ## Floors of rational weights -/

theorem floor_weight_eq (N a b M g' : ℕ) {x : ℚ} (hx : 0 ≤ x) :
    ⌊(N : ℚ) * (((a : ℚ) * b) / ((M : ℚ) * g') * x)⌋₊ = N * a * b * x.num.toNat / (M * g' * x.den) := by
  have hn : ((x.num.toNat : ℕ) : ℚ) = (x.num : ℚ) := by
    have := Int.toNat_of_nonneg (Rat.num_nonneg.2 hx)
    exact_mod_cast this
  have hx' : x = ((x.num.toNat : ℕ) : ℚ) / (x.den : ℚ) := by rw [hn, Rat.num_div_den]
  have : (N : ℚ) * (((a : ℚ) * b) / ((M : ℚ) * g') * x)
      = ((N * a * b * x.num.toNat : ℕ) : ℚ) / ((M * g' * x.den : ℕ) : ℚ) := by
    conv_lhs => rw [hx']
    push_cast
    ring
  rw [this, Nat.floor_div_eq_div]

section Numbering

variable {Q : MultWeightedGame} {L : ℕ} (hA : Q.sA = L) (hB : Q.sB = L)
  (hU : Q.toWeighted.IsUniqueGame)
variable {m : ℕ} {η : ℝ} {t : ℕ} (g : GMRGadgetQ m η t) (ε : ℚ) (P : ℕ)

/-- The edges of the unique game `Q.toUG`, as a subtype of `univ`. -/
def edgeSub : Fin Q.nE ≃ (Q.toUG hA hB hU).game.edges :=
  (Equiv.subtypeUnivEquiv (fun x => Finset.mem_univ x)).symm

/-- **The constraint numbering** `c = (e₁ nE + e₂) K + r ↦ (e₁, e₂, eK r)`. -/
def eC : Fin (nCN (consts g ε P L) Q) ≃ MASEdge (Q.toUG hA hB hU) m :=
  finProdFinEquiv.symm.trans
    ((Equiv.prodCongr (finProdFinEquiv.symm.trans
      (Equiv.prodCongr (edgeSub hA hB hU) (edgeSub hA hB hU))) (eK m L)).trans
      (Equiv.prodAssoc _ _ _))

theorem eC_fst (c : Fin (nCN (consts g ε P L) Q)) :
    (((eC hA hB hU g ε P c).1 : Fin Q.nE) : ℕ) = e1Of (consts g ε P L) Q c := rfl

theorem eC_snd_fst (c : Fin (nCN (consts g ε P L) Q)) :
    (((eC hA hB hU g ε P c).2.1 : Fin Q.nE) : ℕ) = e2Of (consts g ε P L) Q c := rfl

theorem rOf_lt (c : Fin (nCN (consts g ε P L) Q)) : rOf (consts g ε P L) c < Kof m L :=
  ((finProdFinEquiv.symm c).2).2

theorem eC_snd_snd (c : Fin (nCN (consts g ε P L) Q)) :
    (eC hA hB hU g ε P c).2.2 = eK m L ⟨rOf (consts g ε P L) c, rOf_lt g ε P c⟩ := rfl

theorem leftN_val (e : Fin Q.nE) : leftN Q e = Q.leftIdx e := by simp [leftN, e.2]
theorem rightN_val (e : Fin Q.nE) : rightN Q e = Q.rightIdx e := by simp [rightN, e.2]
theorem multN_val (e : Fin Q.nE) : multN Q e = Q.mult e := by simp [multN, e.2]

/-- **The emitted multiplicity is the rounded exact weight:** `cmultN c = roundMult N wQ (eC c)`,
with `N = precN` the rounding precision. -/
theorem cmultN_eq_roundMult (h0 : 0 ≤ ε) (h1 : ε ≤ 1) (c : Fin (nCN (consts g ε P L) Q)) :
    cmultN (consts g ε P L) Q c
      = roundMult (precN (consts g ε P L) Q) (wQ hA hB hU g ε) (eC hA hB hU g ε P c) := by
  have hr := rOf_lt g ε P c
  have hc : (consts g ε P L).cnum (rOf (consts g ε P L) c)
      = (cQ g ε (eK m L ⟨_, hr⟩)).num.toNat := dif_pos hr
  have hd : (consts g ε P L).cden (rOf (consts g ε P L) c)
      = (cQ g ε (eK m L ⟨_, hr⟩)).den := dif_pos hr
  unfold cmultN roundMult wQ pwQ
  rw [← eC_fst hA hB hU g ε P c, ← eC_snd_fst hA hB hU g ε P c]
  simp only [leftN_val, multN_val]
  rw [hc, hd]
  have hq : ((eC hA hB hU g ε P c).2.2.1, (eC hA hB hU g ε P c).2.2.2) = eK m L ⟨_, hr⟩ :=
    eC_snd_snd hA hB hU g ε P c
  rw [hq]
  split_ifs with h
  · exact (floor_weight_eq _ _ _ _ _ (cQ_nonneg g h0 h1 _)).symm
  · simp

/-! ## Vertices -/

/-- **The vertex numbering** `(b, y) ↦ Σ_i y_i m^i + m^L b`. -/
def vtxE : Fin Q.nB × (Fin L → Fin m) ≃ Fin (Q.nB * m ^ L) :=
  (Equiv.prodCongr (Equiv.refl _) finFunctionFinEquiv).trans finProdFinEquiv

include hU in
theorem coord_val (c : Fin (nCN (consts g ε P L) Q)) (s : ℕ) (e : Fin Q.nE)
    (he : edgeS (consts g ε P L) Q c s = e) (i : Fin L) :
    (coord (consts g ε P L) Q c s i : ℕ)
      = ztab m L ((2 * rOf (consts g ε P L) c + s) * L + ((Q.toUG hA hB hU).perm e i : ℕ)) := by
  have hi : (i : ℕ) < Q.sB := hB ▸ i.2
  have hp : permN Q e i = firstA Q e i := permN_eq hU e hi
  have hlt : firstA Q e i < L := hA ▸ (firstA_spec hU e ⟨i, hi⟩).1
  show ztab m L _ = _
  rw [he, hp, toUG_perm_apply]
  simp only [clampL, consts, hlt, if_true]

include hU in
theorem vert_zero_eq (c : Fin (nCN (consts g ε P L) Q)) :
    vert (consts g ε P L) Q c 0 = (vtxE ((Q.toUG hA hB hU).game.right (eC hA hB hU g ε P c).1,
      fun i => MaxAcyclic.xOf (eC hA hB hU g ε P c).2.2.1
        ((eC hA hB hU g ε P c).2.2.2 ((Q.toUG hA hB hU).perm (eC hA hB hU g ε P c).1 i))) :
          ℕ) := by
  simp only [vert, vtxE, Equiv.trans_apply, Equiv.prodCongr_apply, Prod.map_apply,
    Equiv.coe_refl, id, finProdFinEquiv_apply_val, finFunctionFinEquiv_apply]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [coord_val hA hB hU g ε P c 0 (eC hA hB hU g ε P c).1 (by simp [edgeS, eC_fst]) i]
    have hz := ztab_eq (m := m) (L := L) ⟨rOf (consts g ε P L) c, rOf_lt g ε P c⟩ 0 (by norm_num)
      ((Q.toUG hA hB hU).perm (eC hA hB hU g ε P c).1 i)
    rw [hz, eC_snd_snd]
    rfl
  · simp [edgeS, ← eC_fst hA hB hU g ε P c, rightN_val]
    exact Or.inl rfl

include hU in
theorem vert_one_eq (c : Fin (nCN (consts g ε P L) Q)) :
    vert (consts g ε P L) Q c 1 = (vtxE ((Q.toUG hA hB hU).game.right (eC hA hB hU g ε P c).2.1,
      fun i => MaxAcyclic.yOf (eC hA hB hU g ε P c).2.2.1
        ((eC hA hB hU g ε P c).2.2.2 ((Q.toUG hA hB hU).perm (eC hA hB hU g ε P c).2.1 i))) :
          ℕ) := by
  simp only [vert, vtxE, Equiv.trans_apply, Equiv.prodCongr_apply, Prod.map_apply,
    Equiv.coe_refl, id, finProdFinEquiv_apply_val, finFunctionFinEquiv_apply]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [coord_val hA hB hU g ε P c 1 (eC hA hB hU g ε P c).2.1 (by simp [edgeS, eC_snd_fst]) i]
    have hz := ztab_eq (m := m) (L := L) ⟨rOf (consts g ε P L) c, rOf_lt g ε P c⟩ 1 (by norm_num)
      ((Q.toUG hA hB hU).perm (eC hA hB hU g ε P c).2.1 i)
    rw [hz, eC_snd_snd]
    rfl
  · simp [edgeS, ← eC_snd_fst hA hB hU g ε P c, rightN_val]
    exact Or.inl rfl

end Numbering

/-! ## Transfer of the Max-Acyclic value -/

section Bridge

variable {Q : MultWeightedGame} {L : ℕ} (hA : Q.sA = L) (hB : Q.sB = L)
  (hU : Q.toWeighted.IsUniqueGame)
variable {m : ℕ} {η : ℝ} {t : ℕ} (g : GMRGadgetQ m η t) {ε : ℚ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1)
  (P : ℕ)

theorem card_masEdge :
    Fintype.card (MASEdge (Q.toUG hA hB hU) m) = nCN (consts g ε P L) Q := by
  rw [← Fintype.card_congr (eC hA hB hU g ε P), Fintype.card_fin]

include h0 h1 in
theorem sum_cmultN :
    ∑ c : Fin (nCN (consts g ε P L) Q), cmultN (consts g ε P L) Q c
      = roundTotal (precN (consts g ε P L) Q) (wQ hA hB hU g ε) := by
  simp only [cmultN_eq_roundMult hA hB hU g ε P h0 h1]
  exact Equiv.sum_comp (eC hA hB hU g ε P) _

theorem card_lt_precN (hP : 0 < P) :
    Fintype.card (MASEdge (Q.toUG hA hB hU) m) < precN (consts g ε P L) Q := by
  rw [card_masEdge hA hB hU g P]
  unfold precN
  show nCN (consts g ε P L) Q < P * nCN (consts g ε P L) Q + 1
  nlinarith

include hA hB hU h0 h1 in
theorem total_pos (hP : 0 < P) :
    0 < ∑ c : Fin (nCN (consts g ε P L) Q), cmultN (consts g ε P L) Q c := by
  rw [sum_cmultN hA hB hU g h0 h1]
  exact roundTotal_pos (wQ_nonneg hA hB hU g h0 h1) (sum_wQ hA hB hU g h0 h1)
    (card_lt_precN hA hB hU g P hP)

theorem two_mul_card_div_precN_le (hP : 0 < P) :
    2 * (Fintype.card (MASEdge (Q.toUG hA hB hU) m) : ℝ) / (precN (consts g ε P L) Q : ℝ)
      ≤ 2 / P := by
  rw [card_masEdge hA hB hU g P]
  unfold precN
  set n := nCN (consts g ε P L) Q
  have hPP : (consts g ε P L).P = P := rfl
  rw [hPP]
  have hPr : (0 : ℝ) < P := by exact_mod_cast hP
  rw [div_le_div_iff₀ (by positivity) hPr]
  push_cast
  nlinarith

include h0 h1 in
/-- **Forward masses agree up to `2/P`**, through the vertex numbering `vtxE`: for every ordering
`O` of the encoded vertices, the forward mass of `O` in the encoded digraph is within `2/P` of the
forward mass of `O ∘ vtxE` in `masGraph`. -/
theorem abs_fwdMass_sub_le (hP : 0 < P)
    (hpos : 0 < ∑ c : Fin (nCN (consts g ε P L) Q), cmultN (consts g ε P L) Q c)
    (hk : (core (consts g ε P L) Q hpos).k = 2)
    {α : Type*} [LinearOrder α] (O : Fin (Q.nB * m ^ L) → α) :
    |((core (consts g ε P L) Q hpos).toWDigraph hk).fwdMass O
      - (masGraph (Q.toUG hA hB hU) g.toReal (epsI h0 h1)).fwdMass (O ∘ vtxE)| ≤ 2 / P := by
  set H := masGraph (Q.toUG hA hB hU) g.toReal (epsI h0 h1)
  set N := precN (consts g ε P L) Q
  have hcw : ∀ c, (core (consts g ε P L) Q hpos).cw c = roundWeight N (wQ hA hB hU g ε) (eC hA hB hU g ε P c) := by
    intro c
    show (cmultN (consts g ε P L) Q c : ℝ)
        / ((∑ c' : Fin (nCN (consts g ε P L) Q), cmultN (consts g ε P L) Q c' : ℕ) : ℝ) = _
    rw [sum_cmultN hA hB hU g h0 h1]
    have hc := cmultN_eq_roundMult hA hB hU g ε P h0 h1 c
    unfold roundWeight roundTotal
    rw [← hc]
  have hsrc : ∀ c, O ((core (consts g ε P L) Q hpos).vtx c (WeightedTupleInstance.slot0 hk))
      = O (vtxE (H.src (eC hA hB hU g ε P c))) := by
    intro c
    congr 1
    exact Fin.ext (vert_zero_eq hA hB hU g ε P c)
  have htgt : ∀ c, O ((core (consts g ε P L) Q hpos).vtx c (WeightedTupleInstance.slot1 hk))
      = O (vtxE (H.tgt (eC hA hB hU g ε P c))) := by
    intro c
    congr 1
    exact Fin.ext (vert_one_eq hA hB hU g ε P c)
  rw [show ((core (consts g ε P L) Q hpos).toWDigraph hk).fwdMass O
      = ∑ c, (core (consts g ε P L) Q hpos).cw c *
        if O ((core (consts g ε P L) Q hpos).vtx c (WeightedTupleInstance.slot0 hk))
          < O ((core (consts g ε P L) Q hpos).vtx c (WeightedTupleInstance.slot1 hk))
        then (1 : ℝ) else 0 from rfl]
  simp only [hcw, hsrc, htgt]
  have hsum : (∑ x : Fin (core (consts g ε P L) Q hpos).nC,
      roundWeight N (wQ hA hB hU g ε) (eC hA hB hU g ε P x) *
        if O (vtxE (H.src (eC hA hB hU g ε P x))) < O (vtxE (H.tgt (eC hA hB hU g ε P x)))
        then (1 : ℝ) else 0)
      = ∑ q, roundWeight N (wQ hA hB hU g ε) q *
        if O (vtxE (H.src q)) < O (vtxE (H.tgt q)) then (1 : ℝ) else 0 :=
    Equiv.sum_comp (eC hA hB hU g ε P) (fun q => roundWeight N (wQ hA hB hU g ε) q *
      if O (vtxE (H.src q)) < O (vtxE (H.tgt q)) then (1 : ℝ) else 0)
  rw [hsum]
  have hH : H.fwdMass (O ∘ vtxE) = ∑ q, ((wQ hA hB hU g ε q : ℚ) : ℝ) *
      if O (vtxE (H.src q)) < O (vtxE (H.tgt q)) then (1 : ℝ) else 0 := by
    unfold WDigraph.fwdMass
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [wQ_cast hA hB hU g h0 h1]
    rfl
  rw [hH, abs_sub_comm]
  refine (abs_sum_sub_roundWeight_le (wQ_nonneg hA hB hU g h0 h1) (sum_wQ hA hB hU g h0 h1)
    (card_lt_precN hA hB hU g P hP) _ (fun q => by split_ifs <;> norm_num)
    (fun q => by split_ifs <;> norm_num)).trans ?_
  exact two_mul_card_div_precN_le hA hB hU g P hP

include h0 h1 in
/-- **The Max-Acyclic values agree up to `2/P`** between the encoded digraph `core` and
`masGraph`. -/
theorem abs_masValue_core_sub_le (hP : 0 < P)
    (hpos : 0 < ∑ c : Fin (nCN (consts g ε P L) Q), cmultN (consts g ε P L) Q c)
    (hk : (core (consts g ε P L) Q hpos).k = 2) :
    |((core (consts g ε P L) Q hpos).toWDigraph hk).masValue
      - (masGraph (Q.toUG hA hB hU) g.toReal (epsI h0 h1)).masValue| ≤ 2 / P := by
  have hb := fun O : Fin (Q.nB * m ^ L) → ℕ => abs_fwdMass_sub_le hA hB hU g h0 h1 P hP hpos hk O
  set H := masGraph (Q.toUG hA hB hU) g.toReal (epsI h0 h1)
  rw [abs_sub_le_iff]
  constructor
  · have : ((core (consts g ε P L) Q hpos).toWDigraph hk).masValue ≤ H.masValue + 2 / P := by
      refine ciSup_le fun O => ?_
      have h := (abs_le.1 (hb O)).2
      have := H.fwdMass_le_masValue ((O : Fin (Q.nB * m ^ L) → ℕ) ∘ vtxE)
      show ((core (consts g ε P L) Q hpos).toWDigraph hk).fwdMass O ≤ _
      exact (sub_le_iff_le_add'.1 h).trans (add_le_add_left this _)
    linarith
  · have : H.masValue ≤ ((core (consts g ε P L) Q hpos).toWDigraph hk).masValue + 2 / P := by
      refine ciSup_le fun O' => ?_
      set O : Fin (Q.nB * m ^ L) → ℕ := O' ∘ (vtxE (Q := Q) (L := L) (m := m)).symm
      have h := (abs_le.1 (hb O)).1
      have hO : O ∘ vtxE = O' := by
        funext v; simp [O]
      rw [hO] at h
      have := ((core (consts g ε P L) Q hpos).toWDigraph hk).fwdMass_le_masValue O
      show H.fwdMass O' ≤ _
      linarith
    linarith

theorem masMult_k (ε : ℚ) : (masMult g ε P L Q).k = 2 := by
  unfold masMult coreMult
  split <;> rfl

include h0 h1 in
/-- **Value transfer for `masMult`**: on a unique game over `Fin L`, the encoded digraph's
Max-Acyclic value is within `2/P` of that of `masGraph (Q.toUG …) g.toReal ε`. -/
theorem abs_masValue_sub_le (hP : 0 < P) (hk : (masMult g ε P L Q).k = 2) :
    |((masMult g ε P L Q).toWDigraph hk).masValue
      - (masGraph (Q.toUG hA hB hU) g.toReal (epsI h0 h1)).masValue| ≤ 2 / P := by
  have hpos := total_pos hA hB hU g h0 h1 P hP
  have heq : masMult g ε P L Q = core (consts g ε P L) Q hpos := dif_pos hpos
  have key : ∀ (T : WeightedTupleInstance) (_ : T = core (consts g ε P L) Q hpos)
      (hk : T.k = 2), |(T.toWDigraph hk).masValue
        - (masGraph (Q.toUG hA hB hU) g.toReal (epsI h0 h1)).masValue| ≤ 2 / P := by
    rintro T rfl hk
    exact abs_masValue_core_sub_le hA hB hU g h0 h1 P hP hpos hk
  exact key _ heq hk

end Bridge

end Hardness.BhangaleKhot.Poly.Apps.MAS
