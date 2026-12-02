import Hardness.BhangaleKhot.Emitter.Surj
import Hardness.BhangaleKhot.Emitter.Params

/-!
# Multiplicities are scaled edge weights

On a valid edge slot `q`, `multE q = K · edgeWeight (xOf q)`, the edge weight taken at
`β = bn / bd` (`βof`), for the constant `K = |𝒰| · (3 bd)^k · gprod · |Gr(F₂^{3k-ℓ+1}, 1)|`
(`Kc`, `multE_eq`), where `𝒰` is the set of legitimate `k`-tuples and `gprod` is the product of
the Grassmannian counts `NG d (ℓ - 1)` over `k ≤ d ≤ 3k`. Hence weighted sums over the edge slots are `K` times weighted
sums over the folded game's valid good edges (`sum_multE`).
-/

noncomputable section

namespace Hardness.BhangaleKhot.Poly.FE

open UniqueGames.DKKMS UniqueGames.DKKMS.ThreeLin

open scoped BigOperators
open Grassmann Boolean

theorem NG_eq_grCard (d d' : ℕ) : NG d d' = grCard d d' := by
  unfold NG grCard
  rw [Nat.card_eq_fintype_card]

/-! ## Counting kept variables -/

theorem card_range_filter_Vmask (k r : ℕ) :
    ((Finset.range (3 * k)).filter fun s => Vmask r s).card = vcard k r := by
  induction k with
  | zero => simp [vcard]
  | succ k ih =>
    have hr : Finset.range (3 * (k + 1)) = Finset.range (3 * k) ∪ {3 * k, 3 * k + 1, 3 * k + 2} := by
      ext s; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_insert,
        Finset.mem_singleton]; omega
    have hdisj : Disjoint ((Finset.range (3 * k)).filter fun s => Vmask r s)
        (({3 * k, 3 * k + 1, 3 * k + 2} : Finset ℕ).filter fun s => Vmask r s) := by
      rw [Finset.disjoint_left]
      intro s hs hs'
      simp only [Finset.mem_filter, Finset.mem_range] at hs
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hs'
      omega
    rw [hr, Finset.filter_union, Finset.card_union_of_disjoint hdisj, ih]
    simp only [vcard, Finset.sum_range_succ]
    congr 1
    have hd : rdig r k < 4 := Nat.mod_lt _ (by norm_num)
    have e0 : (3 * k) / 3 = k := by omega
    have e1 : (3 * k + 1) / 3 = k := by omega
    have e2 : (3 * k + 2) / 3 = k := by omega
    have m0 : (3 * k) % 3 = 0 := by omega
    have m1 : (3 * k + 1) % 3 = 1 := by omega
    have m2 : (3 * k + 2) % 3 = 2 := by omega
    rw [Finset.filter_insert, Finset.filter_insert, Finset.filter_singleton]
    simp only [Vmask, e0, e1, e2, m0, m1, m2]
    interval_cases (rdig r k) <;> simp

theorem card_filter_Vmask (k r : ℕ) :
    (Finset.univ.filter fun s : Fin (3 * k) => Vmask r s).card = vcard k r := by
  rw [← card_range_filter_Vmask k r, ← Finset.card_map Fin.valEmbedding]
  congr 1
  ext s
  simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, Fin.valEmbedding_apply,
    Finset.mem_range]
  constructor
  · rintro ⟨s, hs, rfl⟩; exact ⟨s.2, hs⟩
  · rintro ⟨hs, hv⟩; exact ⟨⟨s, hs⟩, hv, rfl⟩

theorem vcard_ge (k r : ℕ) : k ≤ vcard k r := by
  unfold vcard
  calc k = ∑ _j ∈ Finset.range k, 1 := by simp
    _ ≤ _ := Finset.sum_le_sum fun j _ => by split <;> omega

theorem vcard_le (k r : ℕ) : vcard k r ≤ 3 * k := by
  unfold vcard
  calc _ ≤ ∑ _j ∈ Finset.range k, 3 := Finset.sum_le_sum fun j _ => by split <;> omega
    _ = 3 * k := by simp [mul_comm]

variable {Pa : Params} {I : BundledThreeLin} (hP : Good Pa)

theorem card_Vset {t : ℕ} (ht : validT I Pa.k t = true) (r : ℕ) :
    (Vset hP.k_pos ht r).card = vcard Pa.k r := by
  unfold Vset
  rw [Finset.card_image_of_injective _ (μ_injective _ ht), card_filter_Vmask]

/-! ## The weight of a slot's edge -/

/-- The scale `K = |𝒰| · (3 bd)^k · gprod · |Gr(F₂^{3k-ℓ+1}, 1)|` relating the emitted
multiplicities to the folded game's edge weights (`multE_eq`). -/
def Kc (Pa : Params) (I : BundledThreeLin) : ℝ :=
  ((legitTuples I.inst Pa.k).card : ℝ) * ((3 * Pa.bd : ℕ) : ℝ) ^ Pa.k * (gprod Pa : ℝ) *
    (grCard (3 * Pa.k - Pa.e) 1 : ℝ)

theorem grCard_pos' {n e : ℕ} (h : e ≤ n) : 0 < grCard n e := by
  rw [← NG_eq_grCard]
  unfold NG
  rw [Fintype.card_pos_iff]
  obtain ⟨W, hW⟩ : ∃ W : Submodule F2 (Fin n → F2), Module.finrank F2 W = e := by
    have := zoom_nonempty (V := Fin n → F2) (ell := e) (Q := ⊥) (W := ⊤) bot_le (by simp)
      (by simpa using h)
    obtain ⟨L, -⟩ := this
    exact ⟨L.1, L.2⟩
  exact ⟨⟨W, hW⟩⟩

theorem gprod_pos (hP : Good Pa) : 0 < gprod Pa := by
  unfold gprod
  refine Finset.prod_pos fun d hd => ?_
  rw [Finset.mem_Icc] at hd
  rw [NG_eq_grCard]
  exact grCard_pos' (by have := hP.hlk; omega)

theorem Kc_pos (hP : Good Pa) (hne : (legitTuples I.inst Pa.k).Nonempty) : 0 < Kc Pa I := by
  unfold Kc
  have h1 : (0 : ℝ) < (legitTuples I.inst Pa.k).card := by exact_mod_cast hne.card_pos
  have h2 : (0 : ℝ) < ((3 * Pa.bd : ℕ) : ℝ) := by have := hP.bd_pos; positivity
  have h3 : (0 : ℝ) < gprod Pa := by exact_mod_cast gprod_pos hP
  have h4 : (0 : ℝ) < grCard (3 * Pa.k - Pa.e) 1 := by
    exact_mod_cast grCard_pos' (by have := hP.hlk; omega)
  positivity

/-- The restriction weight of a slot's edge, coordinate by coordinate. -/
theorem restrictionWeight_pOf {t : ℕ} (ht : validT I Pa.k t = true) (r : ℕ) (β : ℝ) :
    restrictionWeight I.inst β (Uof hP.k_pos ht) (pOf hP.k_pos ht r)
      = ∏ j ∈ Finset.range Pa.k, (if rdig r j = 0 then 1 - β else β / 3) := by
  classical
  have hk := hP.k_pos
  have hm := m_pos_of_validT hk ht
  unfold restrictionWeight
  have h1 : ∏ e ∈ (Uof hk ht).attach, stepWeight I.inst β e.1 (pOf hk ht r e.1 e.2)
      = ∏ e ∈ Uof hk ht, stepWeight I.inst β e (toRestriction (Uof hk ht) (pOf hk ht r) e) := by
    rw [← Finset.prod_attach (Uof hk ht)]
    exact Finset.prod_congr rfl fun e _ => by rw [toRestriction_mem e.2]
  rw [h1]
  rw [← Fin.prod_univ_eq_prod_range (fun j => if rdig r j = 0 then 1 - β else β / 3) Pa.k]
  symm
  refine Finset.prod_bij (fun j _ => eqF hm t j) (fun j _ => (mem_Uof hk ht).2 ⟨j, j.2, rfl⟩)
    (fun j _ j' _ h => Fin.ext (eqOf_inj ht j.2 j'.2 (congrArg Fin.val h)))
    (fun e he => by
      obtain ⟨j, hj, rfl⟩ := (mem_Uof hk ht).1 he
      exact ⟨⟨j, hj⟩, Finset.mem_univ _, rfl⟩) ?_
  intro j _
  have he : eqF hm t j ∈ Uof hk ht := (mem_Uof hk ht).2 ⟨j, j.2, rfl⟩
  rw [toRestriction_mem he, pOf_eqF hk ht r j.2 he]
  split_ifs with h0
  · rfl
  · rw [stepWeight_some, if_pos]
    refine (mem_vars_eqF hk ht j.2 _).2 ⟨_, ?_, rfl⟩
    have := rdig_lt hk ht r j
    simp only
    omega

theorem validE_lt {q : ℕ} (h : validE Pa I q = true) : q < nE Pa I := by
  have hb := validB_lt (validE_spec h).1
  have hNA : 0 < NA Pa := lt_of_le_of_lt (Nat.zero_le _) (validE_spec h).2.1.1
  unfold qB at hb
  unfold nE
  have h1 := Nat.div_add_mod q (NA Pa)
  have h2 := Nat.mod_lt q hNA
  have h3 : NA Pa * (q / NA Pa + 1) ≤ NA Pa * nBS Pa I := Nat.mul_le_mul_left _ hb
  nlinarith

theorem card_zoomB_xOf {q : ℕ} (h : validE Pa I q = true) :
    (zoomB I.inst (Pa.e + 1) (xOf hP.k_pos h).1.1 (xOf hP.k_pos h).1.2).card
      = NG (vcard Pa.k (bR Pa (qB Pa q))) Pa.e := by
  unfold zoomB
  rw [card_zoom_bot, finrank_coordSpace]
  show grCard (restrVars I.inst (Uof hP.k_pos (validB_spec (validE_spec h).1).1)
    (pOf hP.k_pos (validB_spec (validE_spec h).1).1 (bR Pa (qB Pa q)))).card (Pa.e + 1 - 1) = _
  rw [restrVars_pOf, card_Vset hP, NG_eq_grCard, Nat.add_sub_cancel]

theorem card_zoomA_xOf {q : ℕ} (h : validE Pa I q = true) :
    (zoomA I.inst (Pa.e + 1) (xOf hP.k_pos h).1.1 (xOf hP.k_pos h).2.1).card
      = grCard (3 * Pa.k - Pa.e) 1 := by
  have hmem := xOf_mem_goodEdges hP.k_pos h
  have hsupp := (mem_goodEdges.1 hmem).1
  have hz := hsupp
  unfold edgeSupport at hz
  rw [Finset.mem_filter] at hz
  obtain ⟨-, -, hzA⟩ := hz
  unfold zoomA at hzA ⊢
  rw [mem_zoom] at hzA
  have hQ : Module.finrank F2 ((xOf hP.k_pos h).2.1 : Submodule F2 (Space (Fin I.n))) = Pa.e := by
    have := (xOf hP.k_pos h).2.1.2
    rw [this, Nat.add_sub_cancel]
  rw [card_zoom_eq_grCard (hzA.1.trans hzA.2) hQ (Nat.le_succ _)]
  have hv : Module.finrank F2 (I.inst.varSpace (xOf hP.k_pos h).1.1) = 3 * Pa.k := by
    show Module.finrank F2 (I.inst.varSpace (Uof hP.k_pos (validB_spec (validE_spec h).1).1)) = _
    rw [finrank_varSpace (legit_Uof _ _), card_Uof]
  rw [hv, show Pa.e + 1 - Pa.e = 1 by omega]

theorem edgeWeight_xOf {q : ℕ} (h : validE Pa I q = true) (β : ℝ) :
    edgeWeight I.inst β (Pa.e + 1) Pa.k (xOf hP.k_pos h)
      = ((legitTuples I.inst Pa.k).card : ℝ)⁻¹ *
        (∏ j ∈ Finset.range Pa.k, (if rdig (bR Pa (qB Pa q)) j = 0 then 1 - β else β / 3)) *
        (((NG (vcard Pa.k (bR Pa (qB Pa q))) Pa.e : ℕ) : ℝ)⁻¹ *
          ((grCard (3 * Pa.k - Pa.e) 1 : ℕ) : ℝ)⁻¹) := by
  classical
  have hmem := xOf_mem_goodEdges hP.k_pos h
  have hsupp := (mem_goodEdges.1 hmem).1
  have hz := hsupp
  unfold edgeSupport at hz
  rw [Finset.mem_filter] at hz
  obtain ⟨-, hzB, hzA⟩ := hz
  unfold edgeWeight
  rw [if_pos hzB, if_pos hzA, card_zoomB_xOf hP h, card_zoomA_xOf hP h]
  congr 2
  exact restrictionWeight_pOf hP _ _ β

/-- **The multiplicity of a valid slot is the scaled edge weight:**
`multE q = Kc · edgeWeight (xOf q)`. -/
theorem multE_eq {q : ℕ} (h : validE Pa I q = true) :
    (multE Pa I q : ℝ) = Kc Pa I * edgeWeight I.inst (βof Pa) (Pa.e + 1) Pa.k (xOf hP.k_pos h) := by
  classical
  rw [edgeWeight_xOf hP h]
  set r := bR Pa (qB Pa q) with hrdef
  unfold multE
  rw [if_pos h]
  unfold multLoc
  set V := vcard Pa.k r with hVdef
  have hVmem : V ∈ Finset.Icc Pa.k (3 * Pa.k) := Finset.mem_Icc.2 ⟨vcard_ge _ _, vcard_le _ _⟩
  have hdvd : NG V Pa.e ∣ gprod Pa := Finset.dvd_prod_of_mem _ hVmem
  have hNGpos : 0 < NG V Pa.e := by
    rw [NG_eq_grCard]; exact grCard_pos' (by have := vcard_ge Pa.k r; have := hP.hlk; omega)
  have hZpos : 0 < grCard (3 * Pa.k - Pa.e) 1 := grCard_pos' (by have := hP.hlk; omega)
  have hbd := hP.bd_pos
  have hcard : (0 : ℝ) < (legitTuples I.inst Pa.k).card := by
    have : (legitTuples I.inst Pa.k).Nonempty :=
      ⟨_, Uof_mem_legitTuples hP.k_pos (validB_spec (validE_spec h).1).1⟩
    exact_mod_cast this.card_pos
  have hterm : ∀ j ∈ Finset.range Pa.k, (if rdig r j = 0 then 1 - βof Pa else βof Pa / 3)
      = ((if rdig r j = 0 then 3 * (Pa.bd - Pa.bn) else Pa.bn : ℕ) : ℝ) / ((3 * Pa.bd : ℕ) : ℝ) := by
    intro j _
    unfold βof
    have hb : ((Pa.bd : ℕ) : ℝ) ≠ 0 := by exact_mod_cast hbd.ne'
    split_ifs
    · rw [Nat.cast_mul, Nat.cast_sub hP.hbd, Nat.cast_mul]
      field_simp
      try ring
    · rw [Nat.cast_mul]
      field_simp
      try (push_cast; ring)
  rw [Finset.prod_congr rfl hterm, Finset.prod_div_distrib, Finset.prod_const, Finset.card_range,
    Nat.cast_mul, Nat.cast_div hdvd (by exact_mod_cast hNGpos.ne'), Nat.cast_prod]
  unfold Kc
  have h3 : ((3 * Pa.bd : ℕ) : ℝ) ≠ 0 := by positivity
  have h4 : ((NG V Pa.e : ℕ) : ℝ) ≠ 0 := by exact_mod_cast hNGpos.ne'
  have h5 : ((grCard (3 * Pa.k - Pa.e) 1 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast hZpos.ne'
  field_simp
  simp only [hrdef]
  ring

theorem multE_eq_zero {q : ℕ} (h : validE Pa I q = false) : multE Pa I q = 0 := by
  unfold multE
  rw [if_neg (by simp [h])]

/-- **Weighted sums over edge slots are scaled weighted sums over the folded game's edges.** If
`F q = Gf (gOf q)` on every valid slot, then `∑_q multE q · F q = Kc · ∑_x edgeWeight x · Gf x`,
the second sum over the valid good edges. -/
theorem sum_multE (F : ℕ → ℝ) (Gf : GoodEdge I.inst (Pa.e + 1) Pa.k → ℝ)
    (hFG : ∀ q (h : validE Pa I q = true), F q = Gf (gOf hP.k_pos h)) :
    ∑ q : Fin (nE Pa I), (multE Pa I q : ℝ) * F q
      = Kc Pa I * ∑ x ∈ validGoodEdges I.inst (Pa.e + 1) Pa.k,
          edgeWeight I.inst (βof Pa) (Pa.e + 1) Pa.k x.1 * Gf x := by
  classical
  have hk := hP.k_pos
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun q : Fin (nE Pa I) => validE Pa I q = true)]
  have hzero : ∑ q ∈ Finset.univ.filter (fun q : Fin (nE Pa I) => ¬ validE Pa I q = true),
      (multE Pa I q : ℝ) * F q = 0 := by
    refine Finset.sum_eq_zero fun q hq => ?_
    have := (Finset.mem_filter.1 hq).2
    rw [multE_eq_zero (by simpa using this), Nat.cast_zero, zero_mul]
  rw [hzero, add_zero, Finset.mul_sum]
  refine Finset.sum_bij (fun q hq => gOf hk (Finset.mem_filter.1 hq).2) (fun q hq => gOf_mem hk _)
    (fun q hq q' hq' heq => ?_) (fun x hx => ?_) (fun q hq => ?_)
  · exact Fin.ext (xOf_injective hk (Finset.mem_filter.1 hq).2 (Finset.mem_filter.1 hq').2
      (congrArg Subtype.val heq))
  · obtain ⟨q, hq, rfl⟩ := exists_gOf_eq hk x hx
    exact ⟨⟨q, validE_lt hq⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, hq⟩, rfl⟩
  · rw [multE_eq hP (Finset.mem_filter.1 hq).2, hFG q (Finset.mem_filter.1 hq).2]
    simp only [gOf]
    ring


end Hardness.BhangaleKhot.Poly.FE
