import PCP.BGHSV05.EccStar.Program.Rank.FrontierKeys
import PCP.BGHSV05.EccStar.Program.FrontierNeighborAffine
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryOrder

/-! An indexed neighbor query for the original strong Tanner wire convention. -/

namespace PCP.BGHSV05

open Codes.Spielman PCP.DinurReingold Turing.MultiTapeTM
open scoped Classical BigOperators

theorem computableInPolyTime_rankFinsetSum {σ ι : Type} {e : σ ↪ List Bool}
    (s : Finset ι) (f : ι → σ → ℕ) (hf : ∀ i ∈ s, ComputableInPolyTime (f i) e encNat) :
    ComputableInPolyTime (fun p => ∑ i ∈ s, f i p) e encNat := by
  have h := SignedPoly.sum s (fun i p => (f i p : ℤ)) (fun i hi => SignedPoly.of_nat (hf i hi))
  exact h.toNat.of_enc_eq (g := fun p => ∑ i ∈ s, f i p) fun p => by
    rw [← Nat.cast_sum]
    rfl

theorem computableInPolyTime_rankNatEq {σ : Type} {e : σ ↪ List Bool} {f g : σ → ℕ}
    (hf : ComputableInPolyTime f e encNat) (hg : ComputableInPolyTime g e encNat) :
    ComputableInPolyTime (fun p => decide (f p = g p)) e encBool := by
  open ComputableInPolyTime in
  have h := bool_and' (binary_le' hf hg) (binary_le' hg hf)
  refine h.of_enc_eq (g := fun p => decide (f p = g p)) fun p => ?_
  congr 1
  apply Bool.eq_iff_iff.mpr
  simp [le_antisymm_iff]

abbrev StrongRankIncrement := {h : StrongFiber // h ≠ 0}

noncomputable def strongEndpointKeyFor (h : StrongRankIncrement) (z : ZMod 5) (f : StrongFiber)
    (p : ℕ × ℕ) : ℕ :=
  let a := strongIncrementAffineData h
  strongAffineEndpointKey a.1 a.2.1 (z + a.2.2).val (strongFiberKey (f + h.val))
    (p.1, strongRankDigitsOfKey 0 p, strongRankDigitsOfKey 1 p)

theorem computableInPolyTime_strongEndpointKeyFor (h : StrongRankIncrement) (z : ZMod 5)
    (f : StrongFiber) :
    ComputableInPolyTime (strongEndpointKeyFor h z f) (encPair encNat encNat) encNat :=
  (computableInPolyTime_strongAffineEndpointKey ..).comp
    ((ComputableInPolyTime.fst encNat encNat).prod
      ((computableInPolyTime_strongRankDigitsOfKey 0).prod (computableInPolyTime_strongRankDigitsOfKey 1)))

theorem strongEndpointKeyFor_eq {m : ℕ} [NeZero m] (h : StrongRankIncrement)
    (x y : ZMod m) (z : ZMod 5) (f : StrongFiber) :
    strongEndpointKeyFor h z f (m, strongVertexKey m ((x, y, z), f)) =
      strongVertexKey m (strongIncrementEndpoint m ((x, y, z), f) h) := by
  have hx := Int.ofNat.inj (strongRankDigitsOfKey_eq (m := m) ((x, y, z), f) 0)
  have hy := Int.ofNat.inj (strongRankDigitsOfKey_eq (m := m) ((x, y, z), f) 1)
  unfold strongEndpointKeyFor
  dsimp only
  rw [hx, hy, strongIncrementAffineData_spec, strongVertexKey_eq, lvtxKey, lvtxEnum_apply_val]
  simp only [strongAffineEndpointKey, strongAffineAction, strongAffineResidue_val]

noncomputable def strongEndpointSelector (z : ZMod 5) (f : StrongFiber) (p : ℕ × ℕ) : Bool :=
  decide (strongRankDigitsOfKey 2 p = z.val) && decide (strongRankDigitsOfKey 3 p = strongFiberKey f)

theorem computableInPolyTime_strongEndpointSelector (z : ZMod 5) (f : StrongFiber) :
    ComputableInPolyTime (strongEndpointSelector z f) (encPair encNat encNat) encBool :=
  ComputableInPolyTime.bool_and'
    (computableInPolyTime_rankNatEq (computableInPolyTime_strongRankDigitsOfKey 2)
      (ComputableInPolyTime.const z.val))
    (computableInPolyTime_rankNatEq (computableInPolyTime_strongRankDigitsOfKey 3)
      (ComputableInPolyTime.const (strongFiberKey f)))

noncomputable def strongIndexedEndpointKey (h : StrongRankIncrement) (p : ℕ × ℕ) : ℕ :=
  ∑ zf : ZMod 5 × StrongFiber,
    if strongEndpointSelector zf.1 zf.2 p then strongEndpointKeyFor h zf.1 zf.2 p else 0

theorem computableInPolyTime_strongIndexedEndpointKey (h : StrongRankIncrement) :
    ComputableInPolyTime (strongIndexedEndpointKey h) (encPair encNat encNat) encNat :=
  computableInPolyTime_rankFinsetSum Finset.univ _ (fun zf _ =>
    (computableInPolyTime_strongEndpointSelector zf.1 zf.2).ite
      (computableInPolyTime_strongEndpointKeyFor h zf.1 zf.2) (ComputableInPolyTime.const 0))

theorem strongIndexedEndpointKey_eq {m : ℕ} [NeZero m] (h : StrongRankIncrement)
    (x : MGGLift.LVtx m × StrongFiber) :
    strongIndexedEndpointKey h (m, strongVertexKey m x) =
      strongVertexKey m (strongIncrementEndpoint m x h) := by
  rcases x with ⟨⟨x, y, z⟩, f⟩
  let p := (m, strongVertexKey m ((x, y, z), f))
  have hz : strongRankDigitsOfKey 2 p = z.val :=
    Int.ofNat.inj (strongRankDigitsOfKey_eq (m := m) ((x, y, z), f) 2)
  have hf : strongRankDigitsOfKey 3 p = strongFiberKey f :=
    Int.ofNat.inj (strongRankDigitsOfKey_eq (m := m) ((x, y, z), f) 3)
  have hmatch (zf : ZMod 5 × StrongFiber) :
      strongEndpointSelector zf.1 zf.2 p = true ↔ zf = (z, f) := by
    unfold strongEndpointSelector
    rw [hz, hf]
    simp only [Bool.and_eq_true, decide_eq_true_eq, Prod.ext_iff]
    exact ⟨fun ⟨h₁, h₂⟩ => ⟨(zmodFinEquivVal 5).injective (Fin.ext h₁.symm),
      strongFiberKey_injective h₂.symm⟩, by rintro ⟨rfl, rfl⟩; exact ⟨rfl, rfl⟩⟩
  unfold strongIndexedEndpointKey
  change (∑ zf : ZMod 5 × StrongFiber,
    if strongEndpointSelector zf.1 zf.2 p then strongEndpointKeyFor h zf.1 zf.2 p else 0) = _
  simp only [hmatch, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  exact strongEndpointKeyFor_eq h x y z f

theorem fixedEndpointOrder {r v a b : ℕ} (hv : v < r) (ha : a < r) (hb : b < r) :
    r * min v a + max v a < r * min v b + max v b ↔ a < b := by
  rw [mul_add_lt_iff_digits (max_lt hv ha) (max_lt hv hb)]
  simp only [min_def, max_def]
  split_ifs <;> omega

noncomputable def strongIndexedLocalRank (h : StrongRankIncrement) (p : ℕ × ℕ) : ℕ :=
  ∑ k : StrongRankIncrement,
    if decide (strongIndexedEndpointKey k p < strongIndexedEndpointKey h p) then 1 else 0

theorem computableInPolyTime_strongIndexedLocalRank (h : StrongRankIncrement) :
    ComputableInPolyTime (strongIndexedLocalRank h) (encPair encNat encNat) encNat := by
  apply computableInPolyTime_rankFinsetSum Finset.univ
  intro k _
  exact (ComputableInPolyTime.binary_lt' (computableInPolyTime_strongIndexedEndpointKey k)
      (computableInPolyTime_strongIndexedEndpointKey h)).ite
      (ComputableInPolyTime.const 1) (ComputableInPolyTime.const 0)

theorem strongIndexedLocalRank_eq {m : ℕ} [NeZero m] (h : StrongRankIncrement)
    (x : MGGLift.LVtx m × StrongFiber) :
    strongIndexedLocalRank h (m, strongVertexKey m x) =
      natRank (strongIncrementIncidentKey m x) h := by
  unfold strongIndexedLocalRank natRank
  simp only [strongIndexedEndpointKey_eq, decide_eq_true_eq, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
    Nat.mul_one]
  apply congrArg Finset.card
  ext k
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact (fixedEndpointOrder (strongVertexKey_lt_edgeRadix m x)
    (strongVertexKey_lt_edgeRadix m (strongIncrementEndpoint m x k))
    (strongVertexKey_lt_edgeRadix m (strongIncrementEndpoint m x h))).symm

theorem card_strongRankIncrement : Fintype.card StrongRankIncrement = strongFiberDegree := by
  rw [Fintype.card_subtype_compl (fun h : StrongFiber => h = 0)]
  simp [strongFiberDegree_eq]

theorem strongIncrementIncidentKey_injective {m : ℕ} (hm : 2 ≤ m) [NeZero m]
    (x : (strongExpanderGraphAtMul m hm).V) :
    Function.Injective (strongIncrementIncidentKey m x) := by
  intro a b h
  apply (strongIncrementIncident m hm x).injective
  apply Subtype.ext
  apply (strongKeyEnumerationMul m hm).edgeKey_injective
  rw [strongIncrementIncidentKey_eq, strongIncrementIncidentKey_eq, h]

noncomputable def strongIndexedNeighborEndpoint (p : ℕ × ℕ × ℕ) : ℕ :=
  ∑ h : StrongRankIncrement,
    if decide (strongIndexedLocalRank h (p.1, p.2.1) = p.2.2) then
      strongIndexedEndpointKey h (p.1, p.2.1) else 0

theorem computableInPolyTime_strongIndexedNeighborEndpoint :
    ComputableInPolyTime strongIndexedNeighborEndpoint strongRankKeysEncoding encNat := by
  let P := encPair encNat encNat
  have hm := ComputableInPolyTime.fst encNat P
  have hp := ComputableInPolyTime.snd encNat P
  have hv := hm.prod hp.fst'
  apply computableInPolyTime_rankFinsetSum Finset.univ
  intro h _
  exact (computableInPolyTime_rankNatEq ((computableInPolyTime_strongIndexedLocalRank h).comp hv)
      hp.snd').ite ((computableInPolyTime_strongIndexedEndpointKey h).comp hv) (ComputableInPolyTime.const 0)

theorem strongIndexedNeighborEndpoint_eq {m : ℕ} (hm : 2 ≤ m) [NeZero m]
    (x : (strongExpanderGraphAtMul m hm).V) (h : StrongRankIncrement) (i : ℕ)
    (hr : natRank (strongIncrementIncidentKey m x) h = i) :
    strongIndexedNeighborEndpoint (m, strongVertexKey m x, i) =
      strongVertexKey m (strongIncrementEndpoint m x h) := by
  have hp (k : StrongRankIncrement) :
      (strongIndexedLocalRank k (m, strongVertexKey m x) = i) ↔ k = h := by
    rw [strongIndexedLocalRank_eq k x, ← hr]
    constructor
    · intro he
      apply rankFin_injective (strongIncrementIncidentKey_injective hm x)
      exact Fin.ext he
    · rintro rfl
      rfl
  unfold strongIndexedNeighborEndpoint
  dsimp only
  simp only [decide_eq_true_eq, hp, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  exact strongIndexedEndpointKey_eq h x

noncomputable def strongIndexedTannerNeighbor (p : ℕ × ℕ × ℕ) : ℕ :=
  if p.2.2 < strongFiberDegree then
    let y := strongIndexedNeighborEndpoint p
    strongRankCountFromKeys (p.1, min p.2.1 y, max p.2.1 y)
  else 0

theorem computableInPolyTime_strongIndexedTannerNeighbor :
    ComputableInPolyTime strongIndexedTannerNeighbor strongRankKeysEncoding encNat := by
  let P := encPair encNat encNat
  have hm := ComputableInPolyTime.fst encNat P
  have hp := ComputableInPolyTime.snd encNat P
  have hl := ComputableInPolyTime.binary_min' hp.fst' computableInPolyTime_strongIndexedNeighborEndpoint
  have hh := ComputableInPolyTime.binary_max' hp.fst' computableInPolyTime_strongIndexedNeighborEndpoint
  have hc := computableInPolyTime_strongRankCountFromKeys.comp (hm.prod (hl.prod hh))
  exact ((ComputableInPolyTime.binary_lt' hp.snd' (ComputableInPolyTime.const strongFiberDegree)).ite
    hc (ComputableInPolyTime.const 0)).of_enc_eq (g := strongIndexedTannerNeighbor) fun p => by
      simp only [strongIndexedTannerNeighbor, decide_eq_true_eq, Function.comp_apply]

theorem strongIndexedTannerNeighbor_eq (m : ℕ) (hm : 2 ≤ m) {M : ℕ}
    (hE : Fintype.card (strongExpanderGraphAtMul m hm).E = M)
    (v : Fin (5 * strongFiberQ * m ^ 2)) (i : ℕ) :
    strongIndexedTannerNeighbor (m, v.val, i) =
      if h : i < strongFiberDegree then
        (((strongKeyEnumerationMul m hm).orderedTannerGraph hE).neighborhood v ⟨i, h⟩).val
      else 0 := by
  by_cases hi : i < strongFiberDegree
  · let _ : NeZero m := ⟨by omega⟩
    let x := (strongKeyEnumerationMul m hm).vertexOfFin v
    have hx : strongVertexKey m x = v.val := (strongVertexOfFinMul_eq_iff m hm v x).mp rfl
    let e := rankEquiv (strongIncrementIncidentKey_injective hm x)
    let h := e.symm ⟨i, by rw [card_strongRankIncrement]; exact hi⟩
    let y := strongIncrementEndpoint m x h
    have hr : natRank (strongIncrementIncidentKey m x) h = i := by
      have he := e.apply_symm_apply ⟨i, by rw [card_strongRankIncrement]; exact hi⟩
      exact congrArg Fin.val he
    rw [dite_eq_left hi, strongTannerNeighborhood_eq_prefix m hm hE v ⟨i, hi⟩ h hr]
    unfold strongIndexedTannerNeighbor
    dsimp only
    rw [ite_eq_left hi, ← hx, strongIndexedNeighborEndpoint_eq hm x h i hr]
    change strongRankCountFromKeys (m, min (strongVertexKey m x) (strongVertexKey m y),
      max (strongVertexKey m x) (strongVertexKey m y)) =
      strongIncrementEdgePrefix m (strongEdgeKeyRadix m * min (strongVertexKey m x) (strongVertexKey m y) +
        max (strongVertexKey m x) (strongVertexKey m y))
    by_cases hle : strongVertexKey m x ≤ strongVertexKey m y
    · rw [min_eq_left hle, max_eq_right hle]
      exact strongRankCountFromKeys_eq x y
    · have hle' := (not_le.mp hle).le
      rw [min_eq_right hle', max_eq_left hle']
      exact strongRankCountFromKeys_eq y x
  · simp [strongIndexedTannerNeighbor, hi]

end PCP.BGHSV05
