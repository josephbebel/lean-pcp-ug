import Hardness.ThreeLin.Regular.Numbering

namespace Hardness.ThreeLin

open UniqueGames.DKKMS Regular

noncomputable section

/-- A fixed unsatisfiable raw instance, used for empty inputs. -/
def rawFallback : RawThreeLin := [(0, 1, 2, false), (0, 1, 2, true)]

/-- Empty raw instances are replaced by `rawFallback`. -/
def normRaw (J : RawThreeLin) : RawThreeLin := if J = [] then rawFallback else J

/-- The soundness constant produced from raw soundness `3/4`. -/
def regularizationSoundness (E : Regular.ExpanderFamily) : ℝ := max (24 / 25) (1 - (1 - E.lam) / (16 * eqFactor E.degree))

theorem normRaw_ne_nil (J : RawThreeLin) : normRaw J ≠ [] := by
  unfold normRaw; split_ifs <;> simp_all [rawFallback]

theorem rawCount_fallback (y : ℕ → Bool) : rawCount rawFallback y ≤ 1 := by
  rw [rawCount_eq_countP]
  simp only [rawFallback, List.countP_cons, List.countP_nil, RawThreeLin.Sat]
  rcases Bool.eq_false_or_eq_true (y 0 ^^ (y 1 ^^ y 2)) with h | h <;> simp [h]

theorem normRaw_no {J : RawThreeLin} (h : RawThreeLin.No (3 / 4) J) (y : ℕ → Bool) :
    (rawCount (normRaw J) y : ℝ) ≤ 3 / 4 * (normRaw J).length := by
  by_cases hJ : J = []
  · subst hJ
    have hn : normRaw [] = rawFallback := if_pos rfl
    rw [hn]
    have h2 : (rawFallback.length : ℝ) = 2 := by norm_num [rawFallback]
    rw [h2]
    have : (rawCount rawFallback y : ℝ) ≤ 1 := by exact_mod_cast rawCount_fallback y
    linarith
  · simp only [normRaw, if_neg hJ]
    have h1 := h y
    unfold RawThreeLin.satFrac at h1
    rw [← rawCount_eq_countP] at h1
    have hlen : (0 : ℝ) < J.length := by
      exact_mod_cast List.length_pos_iff.2 hJ
    rwa [div_le_iff₀ hlen] at h1

theorem presents_m_pos {E : Regular.ExpanderFamily} {I : BundledThreeLin} {J : RawThreeLin} (h : Presents I E (normRaw J)) :
    0 < I.m := by
  obtain ⟨-, eE, -⟩ := h
  have hcard : Fintype.card (REq E (normRaw J)) = I.m := by
    rw [Fintype.card_congr eE, Fintype.card_fin]
  rw [← hcard, card_REq_eq]
  exact Nat.mul_pos (one_le_eqFactor _) (List.length_pos_iff.2 (normRaw_ne_nil J))

/-- **Soundness transfer.**  If `I` presents the regularization of `normRaw J` and every assignment
satisfies at most `3/4` of `J`, then `I` satisfies the NO promise `Gap3LinNo (regularizationSoundness E)`. -/
theorem presents_no {E : Regular.ExpanderFamily} {I : BundledThreeLin} {J : RawThreeLin} (h : Presents I E (normRaw J))
    (hno : RawThreeLin.No (3 / 4) J) : Gap3LinNo (regularizationSoundness E) I := by
  obtain ⟨eV, hval⟩ := h.satFrac_eq
  intro x
  rw [hval]
  set A := x ∘ eV
  have hs := sound (E := E) (J := normRaw J) A (s := 3 / 4) (normRaw_no hno)
  have hN := card_REq_eq (E := E) (J := normRaw J)
  have hm : (0 : ℝ) < (normRaw J).length := by
    exact_mod_cast List.length_pos_iff.2 (normRaw_ne_nil J)
  have hK : (1 : ℝ) ≤ eqFactor E.degree := by exact_mod_cast one_le_eqFactor _
  have hNR : (Fintype.card (REq E (normRaw J)) : ℝ) =
      eqFactor E.degree * (normRaw J).length := by exact_mod_cast hN
  have hNpos : (0 : ℝ) < Fintype.card (REq E (normRaw J)) := by rw [hNR]; positivity
  refine le_trans ?_ (le_max_right _ _)
  rw [div_le_iff₀ hNpos]
  have hlam : 0 ≤ 1 - E.lam := by linarith [E.lam_lt_one]
  rw [hNR] at hs ⊢
  set K : ℝ := (eqFactor E.degree : ℝ) with hKdef
  set m : ℝ := ((normRaw J).length : ℝ) with hmdef
  set lam : ℝ := E.lam with hlamdef
  have hK0 : K ≠ 0 := by linarith
  have key : (1 - (1 - lam) / (16 * K)) * (K * m) = K * m - (1 - lam) * (1 - 3 / 4) / 4 * m := by
    field_simp
    ring
  rw [key]
  linarith

/-- **Completeness transfer.**  If `I` presents the regularization of `normRaw J` and `J` satisfies
the YES promise with completeness `1 - ε`, then so does `I`. -/
theorem presents_yes {E : Regular.ExpanderFamily} {I : BundledThreeLin} {J : RawThreeLin} (h : Presents I E (normRaw J))
    {ε : ℝ} (hε : 0 < ε) (hyes : RawThreeLin.Yes ε J) : Gap3LinYes ε I := by
  obtain ⟨eV, hval⟩ := h.satFrac_eq
  obtain ⟨y, hy⟩ := hyes
  by_cases hJ : J = []
  · subst hJ
    refine ⟨fun _ => 0, ?_⟩
    have h0 : (0 : ℝ) ≤ I.inst.satFrac (fun _ => 0) := by
      unfold ThreeLin.satFrac; positivity
    have : RawThreeLin.satFrac [] y = 0 := by simp [RawThreeLin.satFrac]
    rw [this] at hy
    linarith
  · refine ⟨cAssign (E := E) (J := normRaw J) y ∘ eV.symm, ?_⟩
    rw [hval]
    have hcomp : (cAssign (E := E) (J := normRaw J) y ∘ eV.symm) ∘ eV =
        cAssign (E := E) (J := normRaw J) y := by
      funext w; simp
    rw [hcomp, satCount_cAssign, card_REq]
    simp only [normRaw, if_neg hJ] at *
    have hlen : (0 : ℝ) < J.length := by exact_mod_cast List.length_pos_iff.2 hJ
    unfold RawThreeLin.satFrac at hy
    rw [← rawCount_eq_countP, le_div_iff₀ hlen] at hy
    have hG : (0 : ℝ) ≤ gadgetCount E J := by positivity
    have hden : (0 : ℝ) < ((J.length + gadgetCount E J : ℕ) : ℝ) := by push_cast; linarith
    rw [le_div_iff₀ hden]
    push_cast
    nlinarith

theorem regularizationSoundness_lt_one (E : Regular.ExpanderFamily) :
    regularizationSoundness E < 1 := by
  unfold regularizationSoundness
  apply max_lt (by norm_num)
  have hlam : 0 < 1 - E.lam := by linarith [E.lam_lt_one]
  have hK : (0 : ℝ) < 16 * eqFactor E.degree := by
    have : (1 : ℝ) ≤ eqFactor E.degree := by exact_mod_cast one_le_eqFactor _
    positivity
  have := div_pos hlam hK
  linarith

end

end Hardness.ThreeLin
