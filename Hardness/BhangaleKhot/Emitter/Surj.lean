import Hardness.BhangaleKhot.Emitter.EdgeMap

/-!
# Every valid good edge is named by an edge slot

The inverse of `gOf`: the tuple index is `tOf U`, the restriction code collects the singled-out
positions (`rOf`), and the two codes are those of the pulled-back subspaces.
-/

noncomputable section

namespace Hardness.BhangaleKhot.Poly.FE

open UniqueGames.DKKMS UniqueGames.DKKMS.ThreeLin

open scoped BigOperators
open Grassmann Boolean

/-! ## Slot arithmetic, encoding direction -/

section Arith

variable (Pa : Params) {t r c' c : ℕ}

theorem qC_mk (hc : c < NA Pa) : qC Pa (((t * NR Pa + r) * NB Pa + c') * NA Pa + c) = c := by
  unfold qC; rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hc]

theorem qB_mk (hc : c < NA Pa) :
    qB Pa (((t * NR Pa + r) * NB Pa + c') * NA Pa + c) = (t * NR Pa + r) * NB Pa + c' := by
  have hA : 0 < NA Pa := lt_of_le_of_lt (Nat.zero_le _) hc
  unfold qB; rw [Nat.add_comm, Nat.add_mul_div_right _ _ hA, Nat.div_eq_of_lt hc, zero_add]

theorem bC_mk (hc' : c' < NB Pa) : bC Pa ((t * NR Pa + r) * NB Pa + c') = c' := by
  unfold bC; rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hc']

theorem bR_mk (hr : r < NR Pa) (hc' : c' < NB Pa) : bR Pa ((t * NR Pa + r) * NB Pa + c') = r := by
  have hB : 0 < NB Pa := lt_of_le_of_lt (Nat.zero_le _) hc'
  unfold bR
  rw [Nat.add_comm, Nat.add_mul_div_right _ _ hB, Nat.div_eq_of_lt hc', zero_add, Nat.add_comm,
    Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr]

theorem bT_mk (hr : r < NR Pa) (hc' : c' < NB Pa) : bT Pa ((t * NR Pa + r) * NB Pa + c') = t := by
  have hB : 0 < NB Pa := lt_of_le_of_lt (Nat.zero_le _) hc'
  have hR : 0 < NR Pa := lt_of_le_of_lt (Nat.zero_le _) hr
  unfold bT
  rw [Nat.mul_comm (NR Pa) (NB Pa), ← Nat.div_div_eq_div_mul, Nat.add_comm,
    Nat.add_mul_div_right _ _ hB, Nat.div_eq_of_lt hc', zero_add, Nat.add_comm,
    Nat.add_mul_div_right _ _ hR, Nat.div_eq_of_lt hr, zero_add]

end Arith

variable {Pa : Params} {I : BundledThreeLin} (hk : 0 < Pa.k)

theorem sigma_eq_of {ι E : Type*} {U U' : Finset E} (hU : U = U')
    {p : ∀ e ∈ U, Option ι} {p' : ∀ e ∈ U', Option ι}
    (h : ∀ e (he : e ∈ U) (he' : e ∈ U'), p e he = p' e he') :
    (⟨U, p⟩ : (U : Finset E) × (∀ e ∈ U, Option ι)) = ⟨U', p'⟩ := by
  subst hU
  congr
  funext e he
  exact h e he he

theorem sigma_Uof_congr {t t' : ℕ} (htt : t = t') (ht : validT I Pa.k t = true)
    (ht' : validT I Pa.k t' = true) {r r' : ℕ} (hrr : r = r') :
    (⟨Uof hk ht, pOf hk ht r⟩ : (U : Finset (Fin I.m)) × (∀ e ∈ U, Option (Fin I.n)))
      = ⟨Uof hk ht', pOf hk ht' r'⟩ := by
  subst htt; subst hrr; rfl

/-! ## The restriction code of a restriction -/

/-- The digit of a restriction at the `j`-th equation. -/
def dOf {t : ℕ} (ht : validT I Pa.k t = true) (c : Restriction (Fin I.n) (Fin I.m)) (j : ℕ) : ℕ :=
  match c (eqF (m_pos_of_validT hk ht) t j) with
  | none => 0
  | some i => ffind 3 (fun s => decide (varOf I (eqF (m_pos_of_validT hk ht) t j) s = i)) + 1

/-- The restriction code of a restriction. -/
def rOf {t : ℕ} (ht : validT I Pa.k t = true) (c : Restriction (Fin I.n) (Fin I.m)) : ℕ :=
  digEnc 4 (dOf hk ht c) Pa.k

theorem dOf_lt {t : ℕ} (ht : validT I Pa.k t = true) {c : Restriction (Fin I.n) (Fin I.m)}
    (hc : I.inst.ValidRestriction (Uof hk ht) c) {j : ℕ} (hj : j < Pa.k) :
    dOf hk ht c j < 4 ∧ ∀ i, c (eqF (m_pos_of_validT hk ht) t j) = some i →
      dOf hk ht c j - 1 < 3 ∧ varOf I (eqF (m_pos_of_validT hk ht) t j) (dOf hk ht c j - 1) = i := by
  have he : eqF (m_pos_of_validT hk ht) t j ∈ Uof hk ht := (mem_Uof hk ht).2 ⟨j, hj, rfl⟩
  unfold dOf
  rcases hcj : c (eqF (m_pos_of_validT hk ht) t j) with _ | i
  · simp
  · dsimp only
    have hiv := hc _ he i hcj
    obtain ⟨s, hs, hsi⟩ := (mem_varsN_iff_varOf _ i).1 (mem_varsN_iff.2 hiv)
    have hex : ∃ s' < 3, decide (varOf I (eqF (m_pos_of_validT hk ht) t j) s' = i) = true :=
      ⟨s, hs, by simp [hsi]⟩
    have hlt := ffind_lt_of_exists hex
    have hp := ffind_prop_of_exists hex
    simp only [decide_eq_true_eq] at hp
    refine ⟨by omega, fun i' hi' => ?_⟩
    rw [Option.some_inj] at hi'
    subst hi'
    exact ⟨by simpa using hlt, by simpa using hp⟩

theorem rOf_lt {t : ℕ} (ht : validT I Pa.k t = true) {c : Restriction (Fin I.n) (Fin I.m)}
    (hc : I.inst.ValidRestriction (Uof hk ht) c) : rOf hk ht c < NR Pa :=
  digEnc_lt (by norm_num) Pa.k _ fun j hj => (dOf_lt hk ht hc hj).1

theorem rdig_rOf {t : ℕ} (ht : validT I Pa.k t = true) {c : Restriction (Fin I.n) (Fin I.m)}
    (hc : I.inst.ValidRestriction (Uof hk ht) c) {j : ℕ} (hj : j < Pa.k) :
    rdig (rOf hk ht c) j = dOf hk ht c j :=
  digEnc_digit (by norm_num) Pa.k _ (fun j hj => (dOf_lt hk ht hc hj).1) j hj

/-- **The restriction code names the restriction.** -/
theorem pOf_rOf {t : ℕ} (ht : validT I Pa.k t = true) {U : Finset (Fin I.m)}
    (hU : Uof hk ht = U) {p : ∀ e ∈ U, Option (Fin I.n)}
    (hc : I.inst.ValidRestriction (Uof hk ht) (toRestriction U p))
    (e : Fin I.m) (he : e ∈ Uof hk ht) (he' : e ∈ U) :
    pOf hk ht (rOf hk ht (toRestriction U p)) e he = p e he' := by
  obtain ⟨hj, hej⟩ := jOf_spec hk ht he
  set j := jOf I Pa.k t e
  have hd := dOf_lt hk ht hc hj
  have hr := rdig_rOf hk ht hc hj
  have hcj : toRestriction U p (eqF (m_pos_of_validT hk ht) t j) = p e he' := by
    rw [hej, toRestriction_mem he']
  rw [← hej] at he
  have key : pOf hk ht (rOf hk ht (toRestriction U p)) e (hej ▸ he)
      = pOf hk ht (rOf hk ht (toRestriction U p)) (eqF (m_pos_of_validT hk ht) t j) he := by
    congr 1
    exact hej.symm
  rw [key, pOf_eqF hk ht _ hj he, ← hcj]
  rcases hcj' : toRestriction U p (eqF (m_pos_of_validT hk ht) t j) with _ | i
  · have h0 : rdig (rOf hk ht (toRestriction U p)) j = 0 := by
      rw [hr]; unfold dOf; rw [hcj']
    rw [if_pos h0]
  · obtain ⟨h3, hv⟩ := hd.2 i hcj'
    have hne : rdig (rOf hk ht (toRestriction U p)) j ≠ 0 := by
      rw [hr]; unfold dOf; rw [hcj']; simp
    rw [if_neg hne]
    congr 1
    apply Fin.ext
    rw [μ_val]
    unfold slotVar
    rw [← hr] at h3 hv
    have h1 : (3 * j + (rdig (rOf hk ht (toRestriction U p)) j - 1)) / 3 = j := by omega
    have h2 : (3 * j + (rdig (rOf hk ht (toRestriction U p)) j - 1)) % 3
        = rdig (rOf hk ht (toRestriction U p)) j - 1 := by omega
    rw [h1, h2]
    exact hv

/-- **Every valid good edge is named by an edge slot.** -/
theorem exists_gOf_eq (x : GoodEdge I.inst (Pa.e + 1) Pa.k)
    (hx : x ∈ validGoodEdges I.inst (Pa.e + 1) Pa.k) :
    ∃ (q : ℕ) (h : validE Pa I q = true), gOf hk h = x := by
  classical
  obtain ⟨⟨⟨U, p⟩, L', L⟩, hgood⟩ := x
  have hval : I.inst.ValidRestriction U (toRestriction U p) := mem_validGoodEdges.1 hx
  obtain ⟨hsupp, hinf⟩ := mem_goodEdges.1 hgood
  have hU : U ∈ legitTuples I.inst Pa.k := mem_legitTuples_of_mem_edgeSupport hsupp
  have hzz := hsupp
  unfold edgeSupport at hzz
  rw [Finset.mem_filter] at hzz
  obtain ⟨-, hzB, hzA⟩ := hzz
  unfold zoomB at hzB
  unfold zoomA at hzA
  rw [mem_zoom] at hzB hzA
  -- the tuple
  have ht := validT_tOf hk hU
  set t := tOf U (mem_legitTuples.1 hU).1 with htdef
  have hUt : Uof hk ht = U := Uof_tOf hk hU
  have hval' : I.inst.ValidRestriction (Uof hk ht) (toRestriction U p) := by
    rw [hUt]; exact hval
  set r := rOf hk ht (toRestriction U p) with hrdef
  have hr : r < NR Pa := rOf_lt hk ht hval'
  have hsig : (⟨Uof hk ht, pOf hk ht r⟩ : (U : Finset (Fin I.m)) × (∀ e ∈ U, Option (Fin I.n)))
      = ⟨U, p⟩ := sigma_eq_of hUt (pOf_rOf hk ht hUt hval')
  have hV : restrVars I.inst U p = Vset hk ht r := by
    have key : ∀ (σ τ : (U : Finset (Fin I.m)) × (∀ e ∈ U, Option (Fin I.n))), σ = τ →
        restrVars I.inst σ.1 σ.2 = restrVars I.inst τ.1 τ.2 := fun σ τ h => h ▸ rfl
    rw [← restrVars_pOf hk ht r]
    exact (key _ _ hsig).symm
  -- the two codes
  have hinj := emb_injective (μ_injective hk ht)
  have hL'U : (L' : Submodule F2 (Space (Fin I.n))) ≤ I.inst.varSpace (Uof hk ht) := by
    rw [hUt]
    exact hzB.2.trans (coordSpace_restrictVars_le hval)
  obtain ⟨W', hW'⟩ := exists_map_emb_eq hk ht hL'U
  have hW'r : Module.finrank F2 W' = Pa.e := by
    have h2 := L'.2
    rw [← hW', finrank_map_emb] at h2
    simpa using h2
  obtain ⟨c', hc', hc'W⟩ := exists_grOf W' hW'r
  have hLU : (L : Submodule F2 (Space (Fin I.n))) ≤ I.inst.varSpace (Uof hk ht) := by
    rw [hUt]
    exact hzA.2
  obtain ⟨W, hW⟩ := exists_map_emb_eq hk ht hLU
  have hWr : Module.finrank F2 W = Pa.e + 1 := by
    have h2 := L.2
    rw [← hW, finrank_map_emb] at h2
    exact h2
  obtain ⟨c, hc, hcW⟩ := exists_grOf W hWr
  -- goodness
  have hgA : goodA Pa c := by
    refine ⟨hc, ?_⟩
    rw [hcW]
    apply Submodule.map_injective_of_injective hinj
    rw [Submodule.map_inf _ hinj, hW, map_emb_Hloc, hUt, Submodule.map_bot]
    exact hinf
  have hgB : goodB Pa r c' := by
    refine ⟨hc', ?_⟩
    rw [hc'W]
    intro x hxW s hs
    have hmem : emb (μ hk ht) x ∈ coordSpace (Vset hk ht r) := by
      rw [← hV]
      exact hzB.2 (hW' ▸ ⟨x, hxW, rfl⟩)
    have h0 := hmem (μ hk ht s) (fun hin => by
      obtain ⟨s', hs', he⟩ := (mem_Vset hk ht r _).1 hin
      rw [μ_injective hk ht he] at hs'
      exact hs hs')
    rwa [emb_apply_self (μ_injective hk ht)] at h0
  have hgE : goodE Pa c' c := by
    unfold goodE
    rw [hc'W, hcW, ← Submodule.map_le_map_iff_of_injective hinj, hW', hW]
    exact hzA.1
  -- the slot
  set q := ((t * NR Pa + r) * NB Pa + c') * NA Pa + c with hqdef
  have hqB : qB Pa q = (t * NR Pa + r) * NB Pa + c' := qB_mk Pa hc
  have hqC : qC Pa q = c := qC_mk Pa hc
  have hbT : bT Pa (qB Pa q) = t := by rw [hqB, bT_mk Pa hr hc']
  have hbR : bR Pa (qB Pa q) = r := by rw [hqB, bR_mk Pa hr hc']
  have hbC : bC Pa (qB Pa q) = c' := by rw [hqB, bC_mk Pa hc']
  have hq : validE Pa I q = true := by
    unfold validE validB
    rw [hqC, hbT, hbR, hbC]
    simp [ht, hgA, hgB, hgE]
  refine ⟨q, hq, Subtype.ext ?_⟩
  have htq := (validB_spec (validE_spec hq).1).1
  have hμ : μ hk htq = μ hk ht := μ_congr hk hbT htq ht
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · exact (sigma_Uof_congr hk hbT htq ht hbR).trans hsig
  · apply Subtype.ext
    show (grOf (3 * Pa.k) Pa.e (bC Pa (qB Pa q))).map (emb (μ hk htq)) = L'
    rw [hbC, hμ, hc'W, hW']
  · apply Subtype.ext
    show (grOf (3 * Pa.k) (Pa.e + 1) (qC Pa q)).map (emb (μ hk htq)) = L
    rw [hqC, hμ, hcW, hW]

end Hardness.BhangaleKhot.Poly.FE
