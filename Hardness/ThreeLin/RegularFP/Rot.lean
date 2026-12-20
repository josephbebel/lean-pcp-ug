import Hardness.ThreeLin.RegularFP.Spec

/-!
# The expander rotation on occurrence numbers, by counting

For the expander family `F.toFamily hd` built by complexitylib from a base graph `F : FinBase`,
the rotation `RegFP.rotNum` on occurrence numbers is computed from the raw instance by counting:
the raw variable of occurrence `q` is entry `q + q / 3` of `RawThreeLin.toNats J` (`varN`), the
rank of an occurrence is the number of earlier occurrences of the same variable (`rankN`), the
family's rotation map acts on ranks through `FinBase.famRotVal`, and the partner occurrence is
the first one with the right variable and rank (`rotNum_spec`).
-/

namespace Hardness.ThreeLin.RegFP

open UniqueGames.DKKMS Hardness.ThreeLin.Regular

noncomputable section

variable (J : RawThreeLin)

/-- The raw variable of occurrence number `q`. -/
def varN (q : ℕ) : ℕ := (RawThreeLin.toNats J).getD (q + q / 3) 0

/-- The number of occurrences of `v` below position `o`. -/
def rankN (v o : ℕ) : ℕ := ((Finset.range o).filter fun q => varN J q = v).card

theorem getD_flatMap_eqNats : ∀ (J : RawThreeLin) (k : ℕ) (hk : k < J.length) (p : ℕ),
    p < 4 → (J.flatMap RawThreeLin.eqNats).getD (4 * k + p) 0 =
      (RawThreeLin.eqNats (J.get ⟨k, hk⟩)).getD p 0
  | [], k, hk, _, _ => by simp at hk
  | e :: J, 0, _, p, hp => by
      rw [List.flatMap_cons, Nat.mul_zero, Nat.zero_add, List.getD_eq_getElem?_getD,
        List.getElem?_append_left (by simp [RawThreeLin.eqNats]; omega)]
      simp [List.getD_eq_getElem?_getD]
  | e :: J, k + 1, hk, p, hp => by
      rw [List.flatMap_cons, List.getD_eq_getElem?_getD,
        List.getElem?_append_right (by simp [RawThreeLin.eqNats]; omega)]
      have hlen : (RawThreeLin.eqNats e).length = 4 := rfl
      rw [hlen, show 4 * (k + 1) + p - 4 = 4 * k + p by omega, ← List.getD_eq_getElem?_getD,
        getD_flatMap_eqNats J k (by simpa using hk) p hp]
      rfl

/-- The raw variable of an occurrence, read off its number `3 k + p`. -/
theorem var_eq (o : Occ J) : var J o = varN J (eOcc J o) := by
  obtain ⟨k, p⟩ := o
  rw [varN, eOcc_val]
  have hp := p.2
  rw [show (k : ℕ) * 3 + p + ((k : ℕ) * 3 + p) / 3 = 4 * k + p by omega]
  rw [RawThreeLin.toNats, getD_flatMap_eqNats J k k.2 p (by omega)]
  fin_cases p <;> rfl

theorem mem_occPos_iff (v : ℕ) (a : Fin (J.length * 3)) : a ∈ occPos J v ↔ varN J a = v := by
  simp only [occPos, Finset.mem_filter, Finset.mem_univ, true_and]
  rw [var_eq]
  have : eOcc J (finProdFinEquiv.symm a) = a := finProdFinEquiv.apply_symm_apply a
  rw [this]

/-- Under the order isomorphism `s ≃o Fin k`, an element `x` of `s` goes to the number of
elements of `s` below `x`. -/
theorem orderIso_rank {N k : ℕ} (s : Finset (Fin N)) (h : s.card = k) (x : s) :
    ((s.orderIsoOfFin h).symm x : ℕ) = (s.filter (· < x.1)).card := by
  set f := s.orderIsoOfFin h
  have hI : (Finset.univ.filter (· < f.symm x)) = Finset.Iio (f.symm x) := by ext; simp
  rw [← Fin.card_Iio (f.symm x), ← hI]
  symm
  refine Finset.card_bij (fun y hy => f.symm ⟨y, (Finset.mem_filter.1 hy).1⟩) ?_ ?_ ?_
  · intro y hy
    rw [Finset.mem_filter] at hy ⊢
    exact ⟨Finset.mem_univ _, f.symm.strictMono (show (⟨y, hy.1⟩ : s) < x from hy.2)⟩
  · intro a ha b hb hab
    have := congrArg Subtype.val (f.symm.injective hab)
    exact this
  · intro i hi
    rw [Finset.mem_filter] at hi
    refine ⟨(f i).1, Finset.mem_filter.2 ⟨(f i).2, ?_⟩, by simp⟩
    have := f.strictMono hi.2
    rw [OrderIso.apply_symm_apply] at this
    exact this

theorem card_occPos_filter (v : ℕ) (q : Fin (J.length * 3)) :
    ((occPos J v).filter (· < q)).card = rankN J v q := by
  rw [rankN]
  refine Finset.card_bij (fun a _ => (a : ℕ)) ?_ ?_ ?_
  · intro a ha
    rw [Finset.mem_filter, mem_occPos_iff] at ha
    exact Finset.mem_filter.2 ⟨Finset.mem_range.2 ha.2, ha.1⟩
  · intro a _ b _ h; exact Fin.ext h
  · intro n hn
    rw [Finset.mem_filter, Finset.mem_range] at hn
    refine ⟨⟨n, by omega⟩, ?_, rfl⟩
    rw [Finset.mem_filter, mem_occPos_iff]
    exact ⟨hn.2, hn.1⟩

theorem cV_eq_rankN (v : ℕ) : cV J v = rankN J v (J.length * 3) := by
  rw [← card_occPos, rankN]
  refine Finset.card_bij (fun a _ => (a : ℕ)) ?_ ?_ ?_
  · intro a ha
    rw [mem_occPos_iff] at ha
    exact Finset.mem_filter.2 ⟨Finset.mem_range.2 a.2, ha⟩
  · intro a _ b _ h; exact Fin.ext h
  · intro n hn
    rw [Finset.mem_filter, Finset.mem_range] at hn
    exact ⟨⟨n, hn.1⟩, (mem_occPos_iff J v _).2 hn.2, rfl⟩

/-- The numbering `eV` of the occurrences of `v` is the rank `rankN`. -/
theorem eV_val (v : ℕ) (x : OccV J v) : (eV J v x : ℕ) = rankN J v (eOcc J x.1) := by
  rw [← card_occPos_filter]
  exact orderIso_rank _ (card_occPos J v) _

theorem rankN_lt {v q t : ℕ} (hq : q < t) (hv : varN J q = v) : rankN J v q < rankN J v t := by
  unfold rankN
  apply Finset.card_lt_card
  refine ⟨fun a ha => ?_, fun hsub => ?_⟩
  · rw [Finset.mem_filter, Finset.mem_range] at ha ⊢; exact ⟨by omega, ha.2⟩
  · have := hsub (Finset.mem_filter.2 ⟨Finset.mem_range.2 hq, hv⟩)
    rw [Finset.mem_filter, Finset.mem_range] at this
    omega

/-- A numeric implementation of the family rotation determines the partner occurrence
by its variable and rank. -/
theorem rotNum_spec (E : ExpanderFamily) (rotate : ℕ → ℕ × ℕ → ℕ × ℕ)
    (hrotate : ∀ (c : ℕ) (r : Fin c) (l : Fin E.degree),
      rotate c (r, l) = ((E.rot c (r, l)).1.val, (E.rot c (r, l)).2.val))
    {o j : ℕ} (ho : o < J.length * 3) (hj : j < E.degree) :
    let v := varN J o
    let p := rotate (rankN J v (J.length * 3)) (rankN J v o, j)
    (rotNum E J o j).2 = p.2 ∧
      (rotNum E J o j).1 < J.length * 3 ∧
      varN J (rotNum E J o j).1 = v ∧
      rankN J v (rotNum E J o j).1 = p.1 ∧
      ∀ q < (rotNum E J o j).1, ¬ (varN J q = v ∧ rankN J v q = p.1) := by
  intro v p
  set oo : Occ J := (eOcc J).symm ⟨o, ho⟩
  have hoo : (eOcc J oo : ℕ) = o := by simp [oo]
  have hrot := rotNum_eOcc E J oo ⟨j, hj⟩
  rw [hoo] at hrot
  have hv : var J oo = v := by rw [var_eq, hoo]
  set x : OccV J (var J oo) := ⟨oo, rfl⟩
  have hR : rotOcc E J (oo, ⟨j, hj⟩) =
      (((eV J (var J oo)).symm (E.rot (cV J (var J oo)) (eV J (var J oo) x, ⟨j, hj⟩)).1).1,
        (E.rot (cV J (var J oo)) (eV J (var J oo) x, ⟨j, hj⟩)).2) := rfl
  set P := E.rot (cV J (var J oo)) (eV J (var J oo) x, ⟨j, hj⟩)
  have hc : cV J (var J oo) = rankN J v (J.length * 3) := by rw [cV_eq_rankN, hv]
  have hr : (eV J (var J oo) x : ℕ) = rankN J v o := by rw [eV_val, hoo, hv]
  have hp : p = ((P.1 : ℕ), (P.2 : ℕ)) := by
    show rotate _ _ = _
    rw [← hc, ← hr]
    exact hrotate _ (eV J (var J oo) x) ⟨j, hj⟩
  set y := (eV J (var J oo)).symm P.1
  have hy1 : (rotNum E J o j).1 = eOcc J y.1 := by rw [hrot, hR]
  have hyv : varN J (eOcc J y.1) = v := by rw [← var_eq, y.2, hv]
  have hyr : rankN J v (eOcc J y.1) = P.1 := by
    have := eV_val J (var J oo) y
    rw [Equiv.apply_symm_apply] at this
    rw [← hv]
    exact this.symm
  refine ⟨by rw [hrot, hR, hp], by rw [hy1]; exact (eOcc J y.1).2, by rw [hy1, hyv],
    by rw [hy1, hyr, hp], ?_⟩
  rintro q hq ⟨hqv, hqr⟩
  rw [hy1] at hq
  have := rankN_lt J hq hqv
  rw [hqr, hyr, hp] at this
  exact lt_irrefl _ this

end

end Hardness.ThreeLin.RegFP
