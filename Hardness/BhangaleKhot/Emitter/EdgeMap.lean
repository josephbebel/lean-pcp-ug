import Hardness.BhangaleKhot.Emitter.Edge

/-!
# The edge of an edge slot

`xOf hk h` is the flat edge named by a valid edge slot; it is a valid good edge whose endpoints are
the slot's A- and B-vertices, and distinct valid slots name distinct edges.
-/

noncomputable section

namespace Hardness.BhangaleKhot.Poly.FE

open UniqueGames.DKKMS UniqueGames.DKKMS.ThreeLin

open scoped BigOperators
open Grassmann Boolean

variable {Pa : Params} {I : BundledThreeLin} (hk : 0 < Pa.k)

/-! ## Slot arithmetic -/

theorem validE_spec {q : ℕ} (h : validE Pa I q = true) :
    validB Pa I (qB Pa q) = true ∧ goodA Pa (qC Pa q) ∧ goodE Pa (bC Pa (qB Pa q)) (qC Pa q) := by
  unfold validE at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.1, h.1.2, h.2⟩

theorem qA_aT {q : ℕ} (hc : qC Pa q < NA Pa) : aT Pa (qA Pa q) = bT Pa (qB Pa q) := by
  have hNA : 0 < NA Pa := lt_of_le_of_lt (Nat.zero_le _) hc
  unfold aT qA
  rw [Nat.add_comm, Nat.add_mul_div_right _ _ hNA, Nat.div_eq_of_lt hc, zero_add]

theorem qA_aC {q : ℕ} (hc : qC Pa q < NA Pa) : aC Pa (qA Pa q) = qC Pa q := by
  unfold aC qA
  rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hc]

theorem validA_qA {q : ℕ} (h : validE Pa I q = true) : validA Pa I (qA Pa q) = true := by
  obtain ⟨hb, hc, -⟩ := validE_spec h
  unfold validA
  rw [qA_aT hc.1, qA_aC hc.1, (validB_spec hb).1]
  simp [hc]

theorem slot_arith (q A B R : ℕ) :
    q = ((q / A / (R * B) * R + q / A / B % R) * B + q / A % B) * A + q % A := by
  have e1 : q / A / (R * B) = q / A / B / R := by
    rw [Nat.div_div_eq_div_mul (q / A) B R, Nat.mul_comm R B]
  rw [e1, Nat.div_add_mod' (q / A / B) R, Nat.div_add_mod' (q / A) B, Nat.div_add_mod' q A]

/-- An edge slot is determined by its four coordinates. -/
theorem q_eq (q : ℕ) :
    q = ((bT Pa (qB Pa q) * NR Pa + bR Pa (qB Pa q)) * NB Pa + bC Pa (qB Pa q)) * NA Pa + qC Pa q :=
  slot_arith q (NA Pa) (NB Pa) (NR Pa)

/-! ## The edge -/

/-- **The flat edge of a valid edge slot**: the `EdgeIndex` `((U, p), L', L)` with `U` the slot's
tuple, `p` the restriction named by its restriction code, `L'` the B-slot's subspace and `L` the
embedded A-code. -/
def xOf {q : ℕ} (h : validE Pa I q = true) : EdgeIndex (Fin I.n) (Fin I.m) (Pa.e + 1) :=
  (⟨Uof hk (validB_spec (validE_spec h).1).1,
      pOf hk (validB_spec (validE_spec h).1).1 (bR Pa (qB Pa q))⟩,
    (⟨(bV hk (validE_spec h).1).L, (bV hk (validE_spec h).1).finrank_L⟩,
     ⟨(grOf (3 * Pa.k) (Pa.e + 1) (qC Pa q)).map (emb (μ hk (validB_spec (validE_spec h).1).1)),
       by rw [finrank_map_emb, finrank_grOf (validE_spec h).2.1.1]⟩))

theorem xOf_mem_goodEdges {q : ℕ} (h : validE Pa I q = true) :
    xOf hk h ∈ goodEdges I.inst (Pa.e + 1) Pa.k := by
  classical
  obtain ⟨hb, hc, hE⟩ := validE_spec h
  have ht := (validB_spec hb).1
  rw [mem_goodEdges]
  refine ⟨?_, ?_⟩
  · unfold edgeSupport
    rw [Finset.mem_filter]
    refine ⟨?_, ?_, ?_⟩
    · unfold edgeIndexSet
      rw [Finset.mem_product, Finset.mem_sigma]
      exact ⟨⟨Uof_mem_legitTuples hk ht, mem_restrictionFinset⟩, Finset.mem_univ _⟩
    · unfold zoomB
      rw [mem_zoom]
      refine ⟨bot_le, ?_⟩
      show (bV hk hb).L ≤ coordSpace (restrVars I.inst (Uof hk ht) (pOf hk ht (bR Pa (qB Pa q))))
      rw [restrVars_pOf]
      exact (bV hk hb).L_le
    · unfold zoomA
      rw [mem_zoom]
      exact ⟨Submodule.map_mono hE, map_emb_le_varSpace hk ht _⟩
  · show (grOf (3 * Pa.k) (Pa.e + 1) (qC Pa q)).map (emb (μ hk ht)) ⊓ I.inst.eqSpace (Uof hk ht) = ⊥
    rw [← map_emb_Hloc hk ht, ← Submodule.map_inf _ (emb_injective (μ_injective hk ht)), hc.2,
      Submodule.map_bot]

theorem xOf_valid {q : ℕ} (h : validE Pa I q = true) :
    I.inst.ValidRestriction (xOf hk h).1.1 (toRestriction (xOf hk h).1.1 (xOf hk h).1.2) :=
  validRestriction_pOf hk _ _

/-- The valid good edge of a valid edge slot. -/
def gOf {q : ℕ} (h : validE Pa I q = true) : GoodEdge I.inst (Pa.e + 1) Pa.k :=
  ⟨xOf hk h, xOf_mem_goodEdges hk h⟩

theorem gOf_mem {q : ℕ} (h : validE Pa I q = true) :
    gOf hk h ∈ validGoodEdges I.inst (Pa.e + 1) Pa.k :=
  mem_validGoodEdges.2 (xOf_valid hk h)

theorem aVertex_ext {k ell : ℕ} {a b : AVertex I.inst k ell} (hU : a.U = b.U) (hL : a.L = b.L) :
    a = b := by
  cases a
  cases b
  simp only at hU hL
  subst hU
  subst hL
  rfl

/-- **The left endpoint is the A-slot's vertex.** -/
theorem aVertexOf_xOf {q : ℕ} (h : validE Pa I q = true) :
    aVertexOf (xOf_mem_goodEdges hk h) = aV hk (validA_qA h) := by
  obtain ⟨hb, hc, -⟩ := validE_spec h
  refine aVertex_ext ?_ ?_
  · exact Uof_congr hk (qA_aT hc.1).symm (validB_spec hb).1 (validA_spec (validA_qA h)).1
  · show (grOf (3 * Pa.k) (Pa.e + 1) (qC Pa q)).map (emb (μ hk _))
      = (grOf (3 * Pa.k) (Pa.e + 1) (aC Pa (qA Pa q))).map (emb (μ hk _))
    rw [qA_aC hc.1, μ_congr hk (qA_aT hc.1).symm]

/-- **The right endpoint is the B-slot's vertex.** -/
theorem bVertexOf_xOf {q : ℕ} (h : validE Pa I q = true) :
    bVertexOf (xOf_mem_goodEdges hk h) = bV hk (validE_spec h).1 := by
  refine bVertex_ext ?_ rfl
  show restrVars I.inst (Uof hk (validB_spec (validE_spec h).1).1)
      (pOf hk (validB_spec (validE_spec h).1).1 (bR Pa (qB Pa q))) = _
  rw [restrVars_pOf]
  rfl

/-! ## Injectivity -/

theorem rdig_eq_of_pOf {k : ℕ} (hk' : 0 < k) {t : ℕ} (ht : validT I k t = true) {r r' : ℕ}
    (h : pOf hk' ht r = pOf hk' ht r') {j : ℕ} (hj : j < k) : rdig r j = rdig r' j := by
  have he : eqF (m_pos_of_validT hk' ht) t j ∈ Uof hk' ht := (mem_Uof hk' ht).2 ⟨j, hj, rfl⟩
  have := congrFun (congrFun h _) he
  rw [pOf_eqF hk' ht r hj he, pOf_eqF hk' ht r' hj he] at this
  have h4 := rdig_lt hk' ht r j
  have h4' := rdig_lt hk' ht r' j
  rcases Nat.eq_zero_or_pos (rdig r j) with h1 | h1 <;>
    rcases Nat.eq_zero_or_pos (rdig r' j) with h2 | h2
  · omega
  · rw [if_pos h1, if_neg (by omega)] at this
    exact absurd this (by simp)
  · rw [if_neg (by omega), if_pos h2] at this
    exact absurd this (by simp)
  · rw [if_neg (by omega), if_neg (by omega), Option.some_inj] at this
    have := congrArg Fin.val (μ_injective hk' ht this)
    simp only at this
    omega

theorem eq_of_rdig {k r r' : ℕ} (hr : r < 4 ^ k) (hr' : r' < 4 ^ k)
    (h : ∀ j < k, rdig r j = rdig r' j) : r = r' :=
  eq_of_digits (by norm_num) k r r' hr hr' h

theorem bR_lt (b : ℕ) (hR : 0 < NR Pa) : bR Pa b < NR Pa := Nat.mod_lt _ hR

theorem NR_pos : 0 < NR Pa := by unfold NR; positivity

/-- **Distinct valid edge slots name distinct edges.** -/
theorem xOf_injective {q q' : ℕ} (h : validE Pa I q = true) (h' : validE Pa I q' = true)
    (heq : xOf hk h = xOf hk h') : q = q' := by
  obtain ⟨hb, hc, -⟩ := validE_spec h
  obtain ⟨hb', hc', -⟩ := validE_spec h'
  have ht := (validB_spec hb).1
  have ht' := (validB_spec hb').1
  have hA : 0 < NA Pa := lt_of_le_of_lt (Nat.zero_le _) hc.1
  have hB : 0 < NB Pa := lt_of_le_of_lt (Nat.zero_le _) (validB_spec hb).2.1
  -- the tuple
  have h1 := congrArg (fun x => x.1.1) heq
  simp only [xOf] at h1
  have htt : bT Pa (qB Pa q) = bT Pa (qB Pa q') := eq_of_Uof_eq hk ht ht' h1
  -- the restriction
  have hsig := congrArg (fun x => x.1) heq
  simp only [xOf] at hsig
  have hp : HEq (pOf hk ht (bR Pa (qB Pa q))) (pOf hk ht' (bR Pa (qB Pa q'))) :=
    (Sigma.mk.inj_iff.1 hsig).2
  have hrr : bR Pa (qB Pa q) = bR Pa (qB Pa q') := by
    have key : ∀ {t t' : ℕ} (_htt : t = t') (ht : validT I Pa.k t = true)
        (ht' : validT I Pa.k t' = true) {r r' : ℕ},
        HEq (pOf hk ht r) (pOf hk ht' r') → r < 4 ^ Pa.k → r' < 4 ^ Pa.k → r = r' := by
      intro t t' htt ht ht' r r' hh hr hr'
      subst htt
      exact eq_of_rdig hr hr' fun j hj => rdig_eq_of_pOf hk ht (eq_of_heq hh) hj
    exact key htt ht ht' hp (bR_lt _ NR_pos) (bR_lt _ NR_pos)
  -- the two codes
  have hμ : μ hk ht = μ hk ht' := μ_congr hk htt ht ht'
  have hL' := congrArg (fun x => (x.2.1 : Submodule F2 (Space (Fin I.n)))) heq
  simp only [xOf, bV] at hL'
  rw [hμ] at hL'
  have hcc' : bC Pa (qB Pa q) = bC Pa (qB Pa q') :=
    grOf_inj (validB_spec hb).2.1 (validB_spec hb').2.1 (map_emb_injective hk ht' hL')
  have hL := congrArg (fun x => (x.2.2 : Submodule F2 (Space (Fin I.n)))) heq
  simp only [xOf] at hL
  rw [hμ] at hL
  have hcc : qC Pa q = qC Pa q' := grOf_inj hc.1 hc'.1 (map_emb_injective hk ht' hL)
  rw [q_eq q, q_eq q', htt, hrr, hcc', hcc]

end Hardness.BhangaleKhot.Poly.FE
