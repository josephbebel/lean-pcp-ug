import Hardness.ThreeLin.Regular.Complete

/-!
# Soundness of the regularization

The proof decodes an assignment of the regularized instance by plurality. For an assignment `A`
let `val o = A (z o 0)` and let `β v` be the plurality of `val` over the occurrences of the raw
variable `v`; `S` is the set of minority occurrences. Then

* (expansion) at least `(1 - λ) d |S| / 2` expander darts leave `S` (`expansion_occ`);
* (charging) each leaving dart is explained by a disagreeing cycle core at either end, or by its
  own disagreeing dart core; so at most `2 d W` darts leave `S`, where `W` is the number of
  violated core equations (`card_L_le`, `minority_le`);
* (main equations) a main equation satisfied by `A` whose occurrences avoid `S` is a raw equation
  satisfied by `β` (`main_le`).

Hence `4 · #unsat ≥ (1 - λ)(1 - s) m` when every raw assignment satisfies at most `s m` equations
(`sound`).
-/

namespace Hardness.ThreeLin.Regular


noncomputable section

open Classical

variable {E : ExpanderFamily} {J : RawThreeLin}

/-! ## Plurality decoding -/

section Decode

variable (A : RV E J → ZMod 2)

/-- The value of an occurrence's main cloud variable. -/
def val (o : Occ J) : ZMod 2 := A (zv o 0)

/-- Number of occurrences of `v`. -/
def cnt (J : RawThreeLin) (v : ℕ) : ℕ := (Finset.univ.filter fun o : Occ J => var J o = v).card

/-- Number of occurrences of `v` with value `1`. -/
def n1 (v : ℕ) : ℕ := (Finset.univ.filter fun o : Occ J => var J o = v ∧ val A o = 1).card

/-- The plurality value of `v`: `1` if more than half of the occurrences of `v` have value `1`,
else `0`. -/
def beta (v : ℕ) : ZMod 2 := if cnt J v < 2 * n1 A v then 1 else 0

/-- The minority occurrences: those whose value differs from the plurality value of their
variable. -/
def Sset : Finset (Occ J) := Finset.univ.filter fun o => val A o ≠ beta A (var J o)

theorem zmod2_ne_one (x : ZMod 2) : x ≠ 1 ↔ x = 0 := by revert x; decide
theorem zmod2_ne_zero (x : ZMod 2) : x ≠ 0 ↔ x = 1 := by revert x; decide

theorem mem_Sset (o : Occ J) : o ∈ Sset A ↔ val A o ≠ beta A (var J o) := by
  simp [Sset]

theorem two_mul_card_fiber_le (v : ℕ) :
    2 * ((Sset A).filter fun o => var J o = v).card ≤ cnt J v := by
  have hsplit := Finset.card_filter_add_card_filter_not
    (s := Finset.univ.filter fun o : Occ J => var J o = v) (p := fun o => val A o = 1)
  simp only [Finset.filter_filter] at hsplit
  have hmem : ∀ o, o ∈ (Sset A).filter (fun o => var J o = v) ↔
      var J o = v ∧ val A o ≠ beta A v := by
    intro o
    rw [Finset.mem_filter, mem_Sset]
    constructor
    · rintro ⟨h, rfl⟩; exact ⟨rfl, h⟩
    · rintro ⟨rfl, h⟩; exact ⟨h, rfl⟩
  by_cases hb : cnt J v < 2 * n1 A v
  · have hbeta : beta A v = 1 := if_pos hb
    have : ((Sset A).filter fun o => var J o = v) =
        Finset.univ.filter fun o : Occ J => var J o = v ∧ ¬ val A o = 1 := by
      ext o
      rw [hmem, hbeta]
      simp
    rw [this]
    unfold n1 cnt at *
    omega
  · have hbeta : beta A v = 0 := if_neg hb
    have : ((Sset A).filter fun o => var J o = v) =
        Finset.univ.filter fun o : Occ J => var J o = v ∧ val A o = 1 := by
      ext o
      rw [hmem, hbeta, zmod2_ne_zero]
      simp
    rw [this]
    unfold n1 cnt at *
    omega

/-- Darts leaving the minority set. -/
def Lset : Finset (Occ J × Fin E.degree) :=
  Finset.univ.filter fun δ => δ.1 ∈ Sset A ∧ (rotOcc E J δ).1 ∉ Sset A

theorem card_fiber_eq (v : ℕ) :
    ((Sset A).subtype (fun o => var J o = v)).card =
      ((Sset A).filter fun o => var J o = v).card :=
  Finset.card_subtype _ _

theorem expansion_fiber (v : ℕ) :
    (1 - E.lam) * E.degree * (((Sset A).filter fun o => var J o = v).card : ℝ) / 2 ≤
      (((Lset A).filter fun δ => var J δ.1 = v).card : ℝ) := by
  set T : Finset (Fin (cV J v)) := ((Sset A).subtype (fun o => var J o = v)).map
    (eV J v).toEmbedding with hT
  have hTcard : T.card = ((Sset A).filter fun o => var J o = v).card := by
    rw [hT, Finset.card_map, card_fiber_eq]
  have hcV : cV J v = cnt J v := by
    unfold cV cnt; exact Fintype.card_subtype _
  have h2T : 2 * T.card ≤ cV J v := by
    rw [hTcard, hcV]; exact two_mul_card_fiber_le A v
  have hexp := E.expansion (cV J v) T h2T
  rw [hTcard] at hexp
  refine le_trans hexp ?_
  have hmemT : ∀ u : Fin (cV J v), u ∈ T ↔ ((eV J v).symm u).1 ∈ Sset A := by
    intro u
    rw [hT, Finset.mem_map_equiv, Finset.mem_subtype]
  let φ : Fin (cV J v) × Fin E.degree → Occ J × Fin E.degree := fun p => (((eV J v).symm p.1).1, p.2)
  have hφ : ∀ p ∈ (Finset.univ.filter fun p : Fin (cV J v) × Fin E.degree =>
      p.1 ∈ T ∧ (E.rot (cV J v) p).1 ∈ Tᶜ), φ p ∈ (Lset A).filter fun δ => var J δ.1 = v := by
    rintro ⟨u, j⟩ hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_compl] at hp
    simp only [Lset, Finset.mem_filter, Finset.mem_univ, true_and, φ]
    have hrot := rotOcc_eq E J v ((eV J v).symm u) j
    refine ⟨⟨(hmemT u).1 hp.1, ?_⟩, ((eV J v).symm u).2⟩
    rw [hrot]
    simp only [rotAt, Equiv.apply_symm_apply]
    exact fun h => hp.2 ((hmemT _).2 h)
  have hinj : Set.InjOn φ (Finset.univ.filter fun p : Fin (cV J v) × Fin E.degree =>
      p.1 ∈ T ∧ (E.rot (cV J v) p).1 ∈ Tᶜ) := by
    rintro ⟨u, j⟩ - ⟨u', j'⟩ - h
    simp only [φ, Prod.mk.injEq] at h
    have : (eV J v).symm u = (eV J v).symm u' := Subtype.ext h.1
    rw [(eV J v).symm.injective this, h.2]
  exact_mod_cast Finset.card_le_card_of_injOn φ hφ hinj

/-- **Expansion of the minority set**: at least `(1 - λ) d |S| / 2` expander darts leave `S`. -/
theorem expansion_occ :
    (1 - E.lam) * E.degree * ((Sset A).card : ℝ) / 2 ≤ ((Lset (E := E) A).card : ℝ) := by
  set Vs : Finset ℕ := Finset.univ.image (var J)
  have hS := Finset.card_eq_sum_card_fiberwise (f := var J) (s := Sset A) (t := Vs)
    (fun o _ => Finset.mem_image_of_mem _ (Finset.mem_univ o))
  have hL := Finset.card_eq_sum_card_fiberwise (f := fun δ : Occ J × Fin E.degree => var J δ.1)
    (s := Lset (E := E) A) (t := Vs) (fun δ _ => Finset.mem_image_of_mem _ (Finset.mem_univ _))
  rw [hS, hL]
  push_cast
  rw [Finset.mul_sum, Finset.sum_div]
  exact Finset.sum_le_sum fun v _ => expansion_fiber A v

/-! ## Charging leaving darts to violated cores -/

/-- A cloud that is not constant. -/
def Bad (o : Occ J) : Prop := ∃ a, A (zv o a) ≠ A (zv o 0)

/-- A core gadget whose endpoints disagree. -/
def Dis (g : CoreId E J) : Prop := A (xEnd E J g) ≠ A (yEnd E J g)

theorem bad_has_dis {o : Occ J} (h : Bad A o) : ∃ a, Dis A (.inl (o, a)) := by
  by_contra hcon
  push Not at hcon
  apply h.elim
  intro a ha
  have step : ∀ a : Fin (E.degree + 1), A (zv o a) = A (zv o 0) := by
    intro a
    induction a using Fin.induction with
    | zero => rfl
    | succ i ih =>
      have := hcon i.castSucc
      simp only [Dis, xEnd, yEnd, not_not] at this
      rw [Fin.coeSucc_eq_succ] at this
      rw [← this, ih]
  exact ha (step a)

theorem dis_has_violation {g : CoreId E J} (h : Dis A g) :
    ∃ i : Fin 4, ¬ ((coreEqs i).map (coreEmb E J g)).Sat A := by
  by_contra hcon
  push Not at hcon
  apply h
  have := core_sound (A ∘ coreEmb E J g) (fun i => (Tri.sat_map _ _ _).1 (hcon i))
  exact this

/-- Number of violated core equations. -/
def Wc : ℕ := (Finset.univ.filter fun gi : CoreId E J × Fin 4 =>
  ¬ ((coreEqs gi.2).map (coreEmb E J gi.1)).Sat A).card

theorem card_dis_le : (Finset.univ.filter fun g : CoreId E J => Dis A g).card ≤ Wc A := by
  refine Finset.card_le_card_of_injOn (fun g => (g, if h : Dis A g then
    (dis_has_violation A h).choose else 0)) ?_ ?_
  · intro g hg
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hg
    simp only [Wc, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq, dif_pos hg]
    exact (dis_has_violation A hg).choose_spec
  · intro g _ g' _ h
    simp only [Prod.mk.injEq] at h
    exact h.1

theorem card_bad_le :
    (Finset.univ.filter fun o : Occ J => Bad A o).card ≤
      (Finset.univ.filter fun oa : Occ J × Fin (E.degree + 1) => Dis A (.inl oa)).card := by
  refine Finset.card_le_card_of_injOn (fun o => (o, if h : Bad A o then
    (bad_has_dis A h).choose else 0)) ?_ ?_
  · intro o ho
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at ho
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq, dif_pos ho]
    exact (bad_has_dis A ho).choose_spec
  · intro o _ o' _ h
    simp only [Prod.mk.injEq] at h
    exact h.1

theorem card_dis_split :
    (Finset.univ.filter fun g : CoreId E J => Dis A g).card =
      (Finset.univ.filter fun oa : Occ J × Fin (E.degree + 1) => Dis A (.inl oa)).card +
        (Finset.univ.filter fun δ : Occ J × Fin E.degree => Dis A (.inr δ)).card :=
  card_filter_sum _

theorem card_fst_filter {α β : Type*} [Fintype α] [Fintype β] (P : α → Prop) :
    (Finset.univ.filter fun x : α × β => P x.1).card =
      (Finset.univ.filter P).card * Fintype.card β := by
  have : (Finset.univ.filter fun x : α × β => P x.1) =
      (Finset.univ.filter P) ×ˢ (Finset.univ : Finset β) := by
    ext x; simp
  rw [this, Finset.card_product, Finset.card_univ]

theorem card_rot_filter (P : Occ J × Fin E.degree → Prop) :
    (Finset.univ.filter fun δ => P (rotOcc E J δ)).card = (Finset.univ.filter P).card := by
  refine Finset.card_bij (fun δ _ => rotOcc E J δ) ?_ ?_ ?_
  · intro δ hδ; simpa using hδ
  · intro δ _ δ' _ h
    rw [← rotOcc_involutive E J δ, h, rotOcc_involutive]
  · intro δ hδ
    refine ⟨rotOcc E J δ, ?_, rotOcc_involutive E J δ⟩
    simpa [rotOcc_involutive E J δ] using hδ

theorem val_ne_of_mem_L {δ : Occ J × Fin E.degree} (h : δ ∈ Lset A) :
    val A δ.1 ≠ val A (rotOcc E J δ).1 := by
  simp only [Lset, Sset, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at h
  rw [h.2, var_rotOcc]
  exact h.1

theorem card_L_le :
    (Lset (E := E) A).card ≤ 2 * E.degree * (Finset.univ.filter fun o : Occ J => Bad A o).card +
      (Finset.univ.filter fun δ : Occ J × Fin E.degree => Dis A (.inr δ)).card := by
  have hsub : Lset (E := E) A ⊆
      ((Finset.univ.filter fun δ : Occ J × Fin E.degree => Bad A δ.1) ∪
        (Finset.univ.filter fun δ : Occ J × Fin E.degree => Bad A (rotOcc E J δ).1)) ∪
        (Finset.univ.filter fun δ : Occ J × Fin E.degree => Dis A (.inr δ)) := by
    intro δ hδ
    have hne := val_ne_of_mem_L A hδ
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    by_contra hcon
    push Not at hcon
    obtain ⟨⟨h1, h2⟩, h3⟩ := hcon
    simp only [Bad, not_exists, not_not] at h1 h2
    simp only [Dis, not_not, xEnd, yEnd] at h3
    apply hne
    simp only [val]
    rw [← h1 δ.2.succ, h3, h2]
  have hc1 := card_fst_filter (β := Fin E.degree) (fun o : Occ J => Bad A o)
  have hc2 := card_rot_filter (E := E) (J := J) (fun δ => Bad A δ.1)
  rw [Fintype.card_fin] at hc1
  calc (Lset (E := E) A).card ≤ _ := Finset.card_le_card hsub
    _ ≤ _ := Finset.card_union_le _ _
    _ ≤ ((Finset.univ.filter fun δ : Occ J × Fin E.degree => Bad A δ.1).card +
          (Finset.univ.filter fun δ : Occ J × Fin E.degree => Bad A (rotOcc E J δ).1).card) +
          (Finset.univ.filter fun δ : Occ J × Fin E.degree => Dis A (.inr δ)).card :=
        Nat.add_le_add_right (Finset.card_union_le _ _) _
    _ = _ := by rw [hc2, hc1]; ring

/-- **Minority bound.** `(1 - λ) |S| ≤ 4 W`: compare the `(1 - λ) d |S| / 2` darts leaving `S`
with the bound `2 d W` on them. -/
theorem minority_le :
    (1 - E.lam) * ((Sset A).card : ℝ) ≤ 4 * (Wc (E := E) A : ℝ) := by
  have hexp := expansion_occ (E := E) A
  have hL := card_L_le (E := E) A
  have hbad := card_bad_le (E := E) A
  have hdis := card_dis_le (E := E) A
  rw [card_dis_split] at hdis
  have hd : (0 : ℝ) < E.degree := by exact_mod_cast E.degree_pos
  have hchain : ((Lset (E := E) A).card : ℝ) ≤ 2 * E.degree * (Wc (E := E) A : ℝ) := by
    have h1 : (Lset (E := E) A).card ≤ 2 * E.degree * (Wc (E := E) A) := by
      have hd1 : 1 ≤ E.degree := E.degree_pos
      calc (Lset (E := E) A).card ≤ _ := hL
        _ ≤ 2 * E.degree * (Finset.univ.filter fun oa : Occ J × Fin (E.degree + 1) =>
              Dis A (.inl oa)).card +
            2 * E.degree * (Finset.univ.filter fun δ : Occ J × Fin E.degree =>
              Dis A (.inr δ)).card := by
            gcongr
            calc (Finset.univ.filter fun δ : Occ J × Fin E.degree => Dis A (.inr δ)).card
                = 1 * _ := (one_mul _).symm
              _ ≤ 2 * E.degree * _ := Nat.mul_le_mul_right _ (by omega)
        _ ≤ 2 * E.degree * Wc (E := E) A := by rw [← mul_add]; exact Nat.mul_le_mul_left _ hdis
    exact_mod_cast h1
  have := hexp.trans hchain
  nlinarith

/-! ## Main equations -/

/-- The plurality assignment of the raw variables. -/
def yBeta (v : ℕ) : Bool := decide (beta A v = 1)

theorem toF2_yBeta (v : ℕ) : toF2 (yBeta A v) = beta A v := by
  unfold yBeta toF2
  generalize beta A v = x
  revert x; decide

/-- The number of satisfied main equations is at most the number of raw equations satisfied by the
plurality assignment plus `|S|`. -/
theorem main_le :
    (Finset.univ.filter fun k => (mainEq E J k).Sat A).card ≤
      rawCount J (yBeta A) + (Sset A).card := by
  have hsub : (Finset.univ.filter fun k => (mainEq E J k).Sat A) ⊆
      (Finset.univ.filter fun k : Fin J.length => RawThreeLin.Sat (yBeta A) (J.get k) = true) ∪
        (Sset A).image Prod.fst := by
    intro k hk
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
      Finset.mem_image] at hk ⊢
    by_contra hcon
    push Not at hcon
    obtain ⟨hraw, hS⟩ := hcon
    apply hraw
    have hv : ∀ p : Fin 3, A (zv (k, p) 0) = toF2 (yBeta A (var J (k, p))) := by
      intro p
      rw [toF2_yBeta]
      by_contra hne
      exact hS (k, p) (by simp only [Sset, Finset.mem_filter, Finset.mem_univ, true_and]; exact hne)
        rfl
    rw [mainEq_sat_iff, hv 0, hv 1, hv 2, var_zero, var_one, var_two, toF2_raw] at hk
    exact hk
  calc _ ≤ _ := Finset.card_le_card hsub
    _ ≤ _ := Finset.card_union_le _ _
    _ ≤ _ := Nat.add_le_add_left Finset.card_image_le _

/-! ## Soundness -/

theorem satCount_le_card : satCount A ≤ Fintype.card (REq E J) := by
  unfold satCount
  exact Finset.card_le_univ _

/-- **Soundness of the regularization.**  If every raw assignment satisfies at most `s m`
raw equations, every assignment of the regularized instance violates at least
`(1 - λ)(1 - s) m / 4` equations. -/
theorem sound {s : ℝ} (hs : ∀ y, (rawCount J y : ℝ) ≤ s * J.length) :
    (1 - E.lam) * (1 - s) / 4 * J.length ≤
      (Fintype.card (REq E J) : ℝ) - (satCount A : ℝ) := by
  have hsplit := satCount_split A
  have hcoreSat : (Finset.univ.filter fun gi : CoreId E J × Fin 4 =>
      ((coreEqs gi.2).map (coreEmb E J gi.1)).Sat A).card + Wc A =
      Fintype.card (CoreId E J × Fin 4) := by
    unfold Wc
    rw [Finset.card_filter_add_card_filter_not, Finset.card_univ]
  have hpadSat : (Finset.univ.filter fun pi : PadId E J × Fin 22 =>
      ((padEqs pi.2).map (padEmb E J pi.1)).Sat A).card ≤ Fintype.card (PadId E J × Fin 22) :=
    Finset.card_le_univ _
  have hmain := main_le (E := E) A
  have hmainLen : (Finset.univ.filter fun k => (mainEq E J k).Sat A).card ≤ J.length := by
    simpa using Finset.card_le_univ (Finset.univ.filter fun k => (mainEq E J k).Sat A)
  have hN := card_REq (E := E) (J := J)
  unfold gadgetCount at hN
  have hraw := hs (yBeta A)
  have hmin := minority_le (E := E) A
  have hlam0 : 0 ≤ 1 - E.lam := by linarith [E.lam_lt_one]
  have hlam1 : 0 ≤ 3 + E.lam := by linarith [E.lam_nonneg]
  set u : ℝ := (Fintype.card (REq E J) : ℝ) - (satCount A : ℝ)
  have hu1 : (Wc (E := E) A : ℝ) ≤ u := by
    have : satCount A + Wc (E := E) A ≤ Fintype.card (REq E J) := by omega
    have : ((satCount A : ℕ) : ℝ) + (Wc (E := E) A : ℝ) ≤ (Fintype.card (REq E J) : ℝ) := by
      exact_mod_cast this
    linarith
  have hu2 : (J.length : ℝ) - s * J.length - ((Sset A).card : ℝ) + (Wc (E := E) A : ℝ) ≤ u := by
    have hnat : satCount A + Wc (E := E) A + J.length ≤
        Fintype.card (REq E J) + rawCount J (yBeta A) + (Sset A).card := by omega
    have : ((satCount A : ℕ) : ℝ) + (Wc (E := E) A : ℝ) + (J.length : ℝ) ≤
        (Fintype.card (REq E J) : ℝ) + (rawCount J (yBeta A) : ℝ) + ((Sset A).card : ℝ) := by
      exact_mod_cast hnat
    linarith
  nlinarith [mul_le_mul_of_nonneg_left hu2 hlam0, mul_le_mul_of_nonneg_left hu1 hlam1]

end Decode

end

end Hardness.ThreeLin.Regular
