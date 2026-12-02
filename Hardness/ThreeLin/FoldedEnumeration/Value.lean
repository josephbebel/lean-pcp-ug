import Hardness.ThreeLin.FoldedEnumeration.Defs
import PCP.Max3Lin.Bit

/-!
# Value of the enumerated Håstad equations

The satisfied fraction under any assignment equals the verifier acceptance probability of the
associated folded proof. Every folded proof is obtained from an assignment. Consequently the
explicit equation list and the folded MAX-3LIN instance have the same optimum.
-/

namespace Hardness.ThreeLin.FoldedEnumeration

open Cslib.PCP Probability PCP PCP.Hastad

noncomputable section

local notation "𝔸" => SelectedAlphabet

variable {vertices edges : ℕ}

set_option synthInstance.maxSize 2000

export ForMathlib (horner_append horner_digit horner_inj)

/-! ## Slots as numbers -/

variable (G : ConstraintGraph (Fin vertices) (Fin edges) 𝔸)

theorem yNat_lt (y : GraphGame.Y G) : yNat G y < 2 * edges + 1 := by
  rcases y with _ | ⟨e, t⟩
  · simp [yNat]
  · have := e.isLt; cases t <;> simp [yNat] <;> omega

theorem xNat_lt (x : GraphGame.X G) : xNat G x < vertices + 1 := by
  rcases x with _ | v
  · simp [xNat]
  · have := v.isLt; simp only [xNat]; omega

theorem xNat_injective : Function.Injective (xNat G) := by
  intro x y h
  rcases x with _ | x <;> rcases y with _ | y <;> simp [xNat] at h ⊢
  exact Fin.ext h

theorem yNat_injective : Function.Injective (yNat G) := by
  intro x y h
  rcases x with _ | ⟨e, t⟩ <;> rcases y with _ | ⟨e', t'⟩ <;> simp only [yNat] at h
  · rfl
  · omega
  · omega
  · cases t <;> cases t' <;> simp only [Bool.toNat_true, Bool.toNat_false] at h <;>
      first | omega | (have : e = e' := Fin.ext (by omega); subst this; rfl)

theorem slotOfNat_yNat (y : GraphGame.Slot G) : slotOfNat G (yNat G y) = y := by
  rcases y with _ | ⟨e, t⟩
  · simp [slotOfNat, yNat]
  · have he := e.isLt
    unfold slotOfNat
    rw [ite_eq_right (by simp only [yNat]; omega)]
    have h : (yNat G (some (e, t)) - 1) / 2 < edges := by
      simp only [yNat]
      cases t with
      | false => simp
      | true => simp; omega
    rw [dite_eq_left h]
    congr 1
    refine Prod.ext (Fin.ext ?_) ?_
    · simp only [yNat]
      cases t with
      | false => simp
      | true => simp; omega
    · simp only [yNat]
      cases t <;> simp

theorem yNat_slotOfNat {i : ℕ} (hi : i < 2 * edges + 1) : yNat G (slotOfNat G i) = i := by
  unfold slotOfNat
  by_cases h0 : i = 0
  · simp [h0, yNat]
  · have h : (i - 1) / 2 < edges := by omega
    simp only [h0, ite_false, h, dite_true, yNat]
    rcases Nat.mod_two_eq_zero_or_one (i - 1) with hm | hm <;> simp [hm] <;> omega

/-- Slots are the numbers below `2m+1`. -/
def slotEquiv : Fin (2 * edges + 1) ≃ GraphGame.Slot G where
  toFun i := slotOfNat G i
  invFun y := ⟨yNat G y, yNat_lt G y⟩
  left_inv i := Fin.ext (yNat_slotOfNat G i.isLt)
  right_inv y := slotOfNat_yNat G y

theorem sum_range_map {M : Type*} [AddCommMonoid M] (h : ℕ → M) :
    ∀ N : ℕ, ((List.range N).map h).sum = ∑ i : Fin N, h i := by
  intro N
  induction N with
  | zero => simp
  | succ N ih => rw [List.sum_range_succ, ih, Fin.sum_univ_castSucc]; rfl

theorem sum_range_slot {M : Type*} [AddCommMonoid M] (h : GraphGame.Slot G → M) :
    ((List.range (2 * edges + 1)).map fun i => h (slotOfNat G i)).sum =
      ∑ y : GraphGame.Slot G, h y := by
  rw [sum_range_map]
  exact (slotEquiv G).sum_comp h

/-! ## Counting the equations -/

theorem countP_ofFn {β : Type*} (p : β → Bool) :
    ∀ {k : ℕ} (f : Fin k → β),
      (List.ofFn f).countP p = ∑ i, if p (f i) then 1 else 0 := by
  intro k f
  rw [List.countP_ofFn]
  exact (Finset.sum_boole (fun i => p (f i) = true) Finset.univ).symm

variable {G}

/-- The accumulators after a list of slots. -/
def foldSt (st : St) (l : List (GraphGame.Slot G)) : St := l.foldl (stepSl G) st
theorem countP_loopSem (n R : ℕ) (p : RawEq → Bool) : ∀ (k : ℕ) (st : St),
    (loopSem G n R k st).countP p =
      ∑ s : Fin k → GraphGame.Slot G, ∑ g : Gad n R,
        if p (eqSem n R (foldSt st (List.ofFn s)) g) then 1 else 0 := by
  intro k st
  change (ForMathlib.enumerateAfterSteps (List.ofFn (slotEquiv G)) (stepSl G)
    (fun z => List.ofFn fun i => eqSem n R z ((Fintype.equivFin (Gad n R)).symm i)) k st
    ).countP p = _
  rw [ForMathlib.countP_enumerateAfterSteps]
  refine Finset.sum_congr rfl (fun s _ => ?_)
  rw [countP_ofFn]
  exact (Fintype.equivFin (Gad n R)).symm.sum_comp
    (fun g => if p (eqSem n R (foldSt st (List.ofFn s)) g) then 1 else 0)

theorem length_loopSem (n R k : ℕ) (st : St) :
    (loopSem G n R k st).length =
      Fintype.card (Fin k → GraphGame.Slot G) * Fintype.card (Gad n R) := by
  exact ForMathlib.length_enumerateAfterSteps (slotEquiv G) (stepSl G)
    (fun z => List.ofFn fun i => eqSem n R z ((Fintype.equivFin (Gad n R)).symm i))
    (fun _ => List.length_ofFn) k st

/-- The equation list contains one equation per slot tuple and verifier gadget. -/
theorem rawJ_length (n R : ℕ) :
    (rawJ G n R).length = Fintype.card (Fin n → GraphGame.Slot G) * Fintype.card (Gad n R) :=
  length_loopSem n R n (0, 0, 0)

/-! ## The accumulators of a slot tuple -/

variable (G)

/-- Left questions of a slot tuple. -/
def uOf {n : ℕ} (s : Fin n → GraphGame.Slot G) : Fin n → GraphGame.X G :=
  fun i => (GraphGame.slotQ G (s i)).1

/-- Right questions of a slot tuple. -/
def vOf {n : ℕ} (s : Fin n → GraphGame.Slot G) : Fin n → GraphGame.Y G :=
  fun i => (GraphGame.slotQ G (s i)).2

/-- Projections of a slot tuple. -/
def ptOf {n : ℕ} (s : Fin n → GraphGame.Slot G) : Pt n :=
  fun i => GraphGame.proj G (data G) (uOf G s i) (vOf G s i)

theorem foldl_stepSl (l : List (GraphGame.Slot G)) (st : St) :
    l.foldl (stepSl G) st =
      ((l.map fun sl => xNat G (GraphGame.slotQ G sl).1).foldl
          (fun a d => a * (vertices + 1) + d) st.1,
        (l.map fun sl => yNat G (GraphGame.slotQ G sl).2).foldl
          (fun a d => a * (2 * edges + 1) + d) st.2.1,
        (l.map fun sl => pIdx (GraphGame.proj G (data G) (GraphGame.slotQ G sl).1
          (GraphGame.slotQ G sl).2)).foldl (fun a d => a * Cp + d) st.2.2) := by
  induction l generalizing st with
  | nil => rfl
  | cons a l ih => simp only [List.foldl_cons, List.map_cons]; rw [ih]; rfl

theorem foldSt_zero {n : ℕ} (s : Fin n → GraphGame.Slot G) :
    foldSt (0, 0, 0) (List.ofFn s) =
      (Unum G (uOf G s), Vnum G (vOf G s), horner Cp (List.ofFn fun i => pIdx (ptOf G s i))) := by
  rw [foldSt, foldl_stepSl]
  simp only [List.map_ofFn]
  rfl

/-- Each accumulator is within its radix power after the slot tuple has been read. -/
theorem foldSt_bounds {n : ℕ} (s : Fin n → GraphGame.Slot G) :
    let st := foldSt (0, 0, 0) (List.ofFn s)
    st.1 < (vertices + 1) ^ n ∧ st.2.1 < (2 * edges + 1) ^ n ∧ st.2.2 < Cp ^ n := by
  dsimp only
  rw [foldSt_zero]
  exact ⟨ForMathlib.horner_lt_pow _ (fun i => xNat_lt G (uOf G s i)),
    ForMathlib.horner_lt_pow _ (fun i => yNat_lt G (vOf G s i)),
    ForMathlib.horner_lt_pow _ (fun i => (Fintype.equivFin (𝔸 × 𝔸 → 𝔸) (ptOf G s i)).isLt)⟩

theorem decodeP_horner {n : ℕ} (f : Pt n) :
    decodeP n (horner Cp (List.ofFn fun i => pIdx (f i))) = f := by
  funext i
  have h := horner_digit (b := Cp) (fun i => pIdx (f i))
    (fun i => (Fintype.equivFin (𝔸 × 𝔸 → 𝔸) (f i)).isLt) i
  simp only [decodeP, h]
  simp [pIdx]

/-! ## The proof read from an assignment -/

/-- Read a folded proof from a raw assignment `τ`. Each table entry uses `τ` at the variable of
the folded representative, corrected by the folding sign. -/
def proofOf (n : ℕ) (τ : ℕ → Bool) : InnerProof (RG G n) where
  left u y := xor (τ (iL (Unum G u) (canonAt (a0 n) y))) (y (a0 n))
  right v x := xor (τ (iR (Vnum G v) (canonAt (b0 n) x))) (x (b0 n))

theorem proofOf_folded (n : ℕ) (τ : ℕ → Bool) :
    (∀ u, PCP.BoolCube.Folded ((proofOf G n τ).left u)) ∧
      (∀ v, PCP.BoolCube.Folded ((proofOf G n τ).right v)) := by
  constructor
  · intro u y
    simp only [proofOf, canonAt_neg]
    cases h1 : τ (iL (Unum G u) (canonAt (a0 n) y)) <;> cases h2 : y (a0 n) <;>
    simp [BoolCube.neg, h2]
  · intro v x
    simp only [proofOf, canonAt_neg]
    cases h1 : τ (iR (Vnum G v) (canonAt (b0 n) x)) <;> cases h2 : x (b0 n) <;>
    simp [BoolCube.neg, h2]

theorem sat_bool (t1 t2 t3 a b c : Bool) :
    ((t1 ^^ (t2 ^^ t3)) == (a ^^ (b ^^ c))) = true ↔
      Boolean.Cube.sgn (xor t1 a) * Boolean.Cube.sgn (xor t2 b) * Boolean.Cube.sgn (xor t3 c) = 1 := by
  cases t1 <;> cases t2 <;> cases t3 <;> cases a <;> cases b <;> cases c <;> norm_num [Boolean.Cube.sgn]

theorem thirdRightQuery_eq {n R : ℕ} (s : Fin n → GraphGame.Slot G) (g : Gad n R) :
    thirdRightQuery (RG G n) (uOf G s) (vOf G s) g.1.1 g.1.2 (noiseOf g.2) = wq (ptOf G s) g :=
  rfl

theorem sat_iff {n R : ℕ} (τ : ℕ → Bool) (s : Fin n → GraphGame.Slot G) (g : Gad n R) :
    RawThreeLin.Sat τ (eqSem n R (foldSt (0, 0, 0) (List.ofFn s)) g) = true ↔
      accepts (RG G n) (proofOf G n τ) (uOf G s) (vOf G s) g.1.1 g.1.2 (noiseOf g.2) := by
  rw [foldSt_zero, accepts, testProduct, thirdRightQuery_eq]
  simp only [eqSem, decodeP_horner, RawThreeLin.Sat, PCP.BoolCube.signEval, proofOf]
  exact sat_bool _ _ _ _ _ _

/-! ## The verifier distribution as a uniform pushforward -/

theorem RG_q (n : ℕ) :
    (RG G n).q = (FDist.uniform (Fin n → GraphGame.Slot G)).map (fun s => (uOf G s, vOf G s)) := by
  classical
  show (FDist.iid ((FDist.uniform (GraphGame.Slot G)).map (GraphGame.slotQ G)) n).map _ = _
  rw [FDist.iid_map, FDist.iid_eq_pi, FDist.pi_uniform, FDist.map_map]
  rfl

theorem noiseBit_eq (R : ℕ) [NeZero R] (hρ : (R : NNReal)⁻¹ ≤ 1) :
    PCP.FDist.noiseBit (R : NNReal)⁻¹ hρ =
      (FDist.uniform (Fin R)).map (fun i => decide (i.val = 0)) := by
  classical
  apply FDist.ext
  intro b
  rw [FDist.map_apply]
  unfold FDist.probNNReal
  simp only [FDist.uniform_apply, Fintype.card_fin]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have hR : (1 : ℕ) ≤ R := Nat.one_le_iff_ne_zero.mpr (NeZero.ne R)
  have hRne : (R : NNReal) ≠ 0 := by exact_mod_cast (NeZero.ne R)
  cases b
  · have hc : (Finset.univ.filter fun i : Fin R => decide (i.val = 0) = false).card = R - 1 := by
      have : (Finset.univ.filter fun i : Fin R => decide (i.val = 0) = false) =
          Finset.univ.filter fun i : Fin R => i ≠ ⟨0, by omega⟩ := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_false_iff_not, ne_eq,
          Fin.ext_iff]
      rw [this, Finset.filter_ne' Finset.univ, Finset.card_erase_of_mem (Finset.mem_univ _),
        Finset.card_univ, Fintype.card_fin]
    rw [hc, PCP.FDist.noiseBit_apply_false]
    apply NNReal.eq
    rw [NNReal.coe_sub hρ, NNReal.coe_mul, NNReal.coe_natCast, NNReal.coe_inv, NNReal.coe_natCast,
      Nat.cast_sub hR]
    have : (R : ℝ) ≠ 0 := by exact_mod_cast (NeZero.ne R)
    field_simp
    simp
  · have hc : (Finset.univ.filter fun i : Fin R => decide (i.val = 0) = true).card = 1 := by
      rw [Finset.card_eq_one]
      refine ⟨⟨0, by omega⟩, ?_⟩
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq,
        Finset.mem_singleton, Fin.ext_iff]
    rw [hc, PCP.FDist.noiseBit_apply_true]
    simp

theorem noiseCube_eq (n R : ℕ) [NeZero R] (hρ : (R : NNReal)⁻¹ ≤ 1) :
    PCP.FDist.noiseCube (Bn n) (R : NNReal)⁻¹ hρ =
      (FDist.uniform (Bn n → Fin R)).map (noiseOf (n := n) (R := R)) := by
  classical
  unfold PCP.FDist.noiseCube
  rw [noiseBit_eq R hρ]
  rw [← FDist.pi_map_pi (fun _ : Bn n => FDist.uniform (Fin R))
    (fun _ (i : Fin R) => decide (i.val = 0)), FDist.pi_uniform]
  rfl

theorem uniform_prod (α β : Type) [Fintype α] [Fintype β] [Nonempty α] [Nonempty β] :
    (FDist.uniform α).prod (FDist.uniform β) = FDist.uniform (α × β) := by
  apply FDist.ext
  intro z
  rw [FDist.prod_apply, FDist.uniform_apply, FDist.uniform_apply, FDist.uniform_apply,
    Fintype.card_prod, Nat.cast_mul, mul_inv]

theorem prod_map_left {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ] [DecidableEq γ]
    [DecidableEq β] (μ : FDist α) (ν : FDist β) (f : α → γ) :
    (μ.map f).prod ν = (μ.prod ν).map (fun z => (f z.1, z.2)) := by
  conv_lhs => rw [← FDist.map_id ν]
  rw [← FDist.prod_map_pair]
  rfl

theorem prod_map_right {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ] [DecidableEq γ]
    [DecidableEq α] (μ : FDist α) (ν : FDist β) (f : β → γ) :
    μ.prod (ν.map f) = (μ.prod ν).map (fun z => (z.1, f z.2)) := by
  conv_lhs => rw [← FDist.map_id μ]
  rw [← FDist.prod_map_pair]
  rfl

/-- The verifier samples a slot tuple, two long-code queries and a noise seed. Its distribution is
the pushforward of the uniform distribution on this product, as shown by `sampleDist_eq`. -/
abbrev Cov (n R : ℕ) :=
  (((Fin n → GraphGame.Slot G) × BoolCube (Bn n)) × BoolCube (An n)) × (Bn n → Fin R)

theorem sampleDist_eq (n R : ℕ) [NeZero R] (hρ : (R : NNReal)⁻¹ ≤ 1) :
    sampleDist (RG G n) (R : NNReal)⁻¹ hρ =
      (FDist.uniform (Cov G n R)).map (fun t =>
        ({ edge := (uOf G t.1.1.1, vOf G t.1.1.1), x := t.1.1.2, y := t.1.2, z := noiseOf t.2 } :
          Sample _ _ _ _)) := by
  classical
  unfold sampleDist
  rw [RG_q, noiseCube_eq n R hρ, prod_map_left, uniform_prod, prod_map_left, uniform_prod,
    prod_map_right, prod_map_left, uniform_prod, FDist.map_map, FDist.map_map]

open Classical in
theorem verifierAcceptance_eq (n R : ℕ) [NeZero R] (hρ : (R : NNReal)⁻¹ ≤ 1)
    (P : InnerProof (RG G n)) :
    verifierAcceptance (RG G n) P (R : NNReal)⁻¹ hρ =
      (∑ t : Cov G n R, if accepts (RG G n) P (uOf G t.1.1.1) (vOf G t.1.1.1) t.1.1.2 t.1.2
        (noiseOf t.2) then (1 : ℝ) else 0) / (Fintype.card (Cov G n R) : ℝ) := by
  classical
  unfold verifierAcceptance
  rw [sampleDist_eq G n R hρ, FDist.prob_map_preimage, FDist.uniform_prob_eq_average_indicator]

/-- **The raw satisfied fraction is the verifier acceptance of the read-off folded proof.** -/
theorem rawJ_satFrac_eq (n R : ℕ) [NeZero R] (hρ : (R : NNReal)⁻¹ ≤ 1) (τ : ℕ → Bool) :
    (rawJ G n R).satFrac τ = verifierAcceptance (RG G n) (proofOf G n τ) (R : NNReal)⁻¹ hρ := by
  classical
  rw [verifierAcceptance_eq G n R hρ, RawThreeLin.satFrac, rawJ, countP_loopSem, length_loopSem]
  congr 1
  · push_cast
    simp only [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl (fun s _ => Finset.sum_congr rfl (fun x _ =>
      Finset.sum_congr rfl (fun y _ => Finset.sum_congr rfl (fun w _ => ?_))))
    have := sat_iff G τ s ((x, y), w)
    by_cases h : accepts (RG G n) (proofOf G n τ) (uOf G s) (vOf G s) x y (noiseOf w)
    · rw [ite_eq_left (this.mpr h), ite_eq_left h]
    · rw [ite_eq_right (fun h' => h (this.mp h')), ite_eq_right h]
  · simp only [Fintype.card_prod]
    push_cast
    ring

/-! ## Reading an assignment off a folded proof -/

theorem Unum_injective {n : ℕ} : Function.Injective (Unum G (n := n)) := by
  intro u u' h
  have := horner_inj (fun i => xNat_lt G (u i)) (fun i => xNat_lt G (u' i)) h
  funext i
  exact xNat_injective G (congrFun this i)

theorem Vnum_injective {n : ℕ} : Function.Injective (Vnum G (n := n)) := by
  intro u u' h
  have := horner_inj (fun i => yNat_lt G (u i)) (fun i => yNat_lt G (u' i)) h
  funext i
  exact yNat_injective G (congrFun this i)

theorem mul_add_inj {C U U' c c' : ℕ} (hc : c < C) (hc' : c' < C)
    (h : U * C + c = U' * C + c') : U = U' ∧ c = c' := by
  have hC : 0 < C := lt_of_le_of_lt (Nat.zero_le _) hc
  have h1 : (U * C + c) / C = U := by
    rw [Nat.mul_comm, Nat.mul_add_div hC, Nat.div_eq_of_lt hc, Nat.add_zero]
  have h2 : (U' * C + c') / C = U' := by
    rw [Nat.mul_comm, Nat.mul_add_div hC, Nat.div_eq_of_lt hc', Nat.add_zero]
  have hU : U = U' := by rw [← h1, ← h2, h]
  subst hU
  exact ⟨rfl, by omega⟩

theorem iL_inj {n : ℕ} {U U' : ℕ} {y y' : BoolCube (An n)} (h : iL U y = iL U' y') :
    U = U' ∧ y = y' := by
  unfold iL at h
  obtain ⟨h1, h2⟩ := mul_add_inj (C := CA n) (U := U) (U' := U') (cubeIdx_lt y) (cubeIdx_lt y') (by omega)
  exact ⟨h1, cubeIdx_injective h2⟩

theorem iR_inj {n : ℕ} {U U' : ℕ} {y y' : BoolCube (Bn n)} (h : iR U y = iR U' y') :
    U = U' ∧ y = y' := by
  unfold iR at h
  obtain ⟨h1, h2⟩ := mul_add_inj (C := CB n) (U := U) (U' := U') (cubeIdx_lt y) (cubeIdx_lt y') (by omega)
  exact ⟨h1, cubeIdx_injective h2⟩

theorem iL_ne_iR {n : ℕ} (U V : ℕ) (y : BoolCube (An n)) (x : BoolCube (Bn n)) :
    iL U y ≠ iR V x := by
  unfold iL iR; omega

open Classical in
/-- Convert an inner proof to a raw assignment. The variable `iL (Unum u) y` gets `P.left u y`,
the variable `iR (Vnum v) x` gets `P.right v x`, and every other variable gets `false`. -/
def τOf (n : ℕ) (P : InnerProof (RG G n)) (i : ℕ) : Bool :=
  if h : ∃ uy : (Fin n → GraphGame.X G) × BoolCube (An n), iL (Unum G uy.1) uy.2 = i then
    P.left h.choose.1 h.choose.2
  else if h' : ∃ vx : (Fin n → GraphGame.Y G) × BoolCube (Bn n), iR (Vnum G vx.1) vx.2 = i then
    P.right h'.choose.1 h'.choose.2
  else false

theorem τOf_iL {n : ℕ} (P : InnerProof (RG G n)) (u : Fin n → GraphGame.X G)
    (y : BoolCube (An n)) : τOf G n P (iL (Unum G u) y) = P.left u y := by
  have hex : ∃ uy : (Fin n → GraphGame.X G) × BoolCube (An n),
      iL (Unum G uy.1) uy.2 = iL (Unum G u) y := ⟨(u, y), rfl⟩
  rw [τOf, dite_eq_left hex]
  obtain ⟨h1, h2⟩ := iL_inj hex.choose_spec
  rw [Unum_injective G h1, h2]

theorem τOf_iR {n : ℕ} (P : InnerProof (RG G n)) (v : Fin n → GraphGame.Y G)
    (x : BoolCube (Bn n)) : τOf G n P (iR (Vnum G v) x) = P.right v x := by
  have hne : ¬ ∃ uy : (Fin n → GraphGame.X G) × BoolCube (An n),
      iL (Unum G uy.1) uy.2 = iR (Vnum G v) x := fun ⟨uy, h⟩ => iL_ne_iR _ _ _ _ h
  have hex : ∃ vx : (Fin n → GraphGame.Y G) × BoolCube (Bn n),
      iR (Vnum G vx.1) vx.2 = iR (Vnum G v) x := ⟨(v, x), rfl⟩
  rw [τOf, dite_eq_right hne, dite_eq_left hex]
  obtain ⟨h1, h2⟩ := iR_inj hex.choose_spec
  rw [Vnum_injective G h1, h2]

theorem folded_canon {β : Type} {f : BoolCube β → Bool} (hf : PCP.BoolCube.Folded f) (p : β)
    (x : BoolCube β) : xor (f (canonAt p x)) (x p) = f x := by
  cases h : x p
  · rw [canonAt_of_false h]; simp
  · rw [canonAt_of_true h, hf x]; simp

theorem proofOf_τOf {n : ℕ} (P : InnerProof (RG G n))
    (hl : ∀ u, PCP.BoolCube.Folded (P.left u)) (hr : ∀ v, PCP.BoolCube.Folded (P.right v)) :
    proofOf G n (τOf G n P) = P := by
  cases P with
  | mk left right =>
    simp only [proofOf, InnerProof.mk.injEq]
    constructor
    · funext u y; rw [τOf_iL]; exact folded_canon (hl u) _ y
    · funext v x; rw [τOf_iR]; exact folded_canon (hr v) _ x

/-! ## The optimum -/

/-- The raw optimum is the folded Håstad optimum. Every assignment satisfies at most a
`bitValue` fraction of `rawJ G n R`, and some assignment satisfies at least that fraction. -/
theorem rawJ_opt (n R : ℕ) [NeZero R] (hρ : (R : NNReal)⁻¹ ≤ 1) :
    (∀ τ, (rawJ G n R).satFrac τ ≤ (foldedMax3Lin (RG G n) (R : NNReal)⁻¹ hρ).bitValue) ∧
      ∃ τ, (foldedMax3Lin (RG G n) (R : NNReal)⁻¹ hρ).bitValue ≤ (rawJ G n R).satFrac τ := by
  classical
  rw [PCP.WeightedMax3Lin.bitValue_eq_value, foldedMax3Lin_value_eq_foldedVerifierValue]
  constructor
  · intro τ
    rw [rawJ_satFrac_eq G n R hρ]
    unfold foldedVerifierValue
    refine Finset.le_max' _ _ ?_
    exact Finset.mem_image.mpr ⟨⟨proofOf G n τ, proofOf_folded G n τ⟩, Finset.mem_univ _, rfl⟩
  · unfold foldedVerifierValue
    have hmem := Finset.max'_mem
      ((Finset.univ : Finset (FoldedProof (RG G n))).image
        (fun P : FoldedProof (RG G n) => verifierAcceptance (RG G n) P.1 (R : NNReal)⁻¹ hρ))
      (by rw [Finset.image_nonempty]; exact Finset.univ_nonempty)
    obtain ⟨P, -, hP⟩ := Finset.mem_image.mp hmem
    refine ⟨τOf G n P.1, ?_⟩
    rw [rawJ_satFrac_eq G n R hρ, proofOf_τOf G P.1 P.2.1 P.2.2, hP]

end

end Hardness.ThreeLin.FoldedEnumeration
