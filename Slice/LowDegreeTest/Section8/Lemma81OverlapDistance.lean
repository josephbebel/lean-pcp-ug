import Slice.LowDegreeTest.MixedSliceDistance

/-!
# Distance between slice polynomials, for Lemma 8.1 of TR26-152

For Amireddy–Behera–Srinivasan–Sudan–Willumsgaard, *Low-Degree Testing Over Boolean Slices*
(ECCC TR26-152). For `4d ≤ k` and `N / 2 ≤ k ≤ 2N / 3`, two degree-`d` polynomials on
`Slice N k` that differ somewhere disagree on at least a `(1/8)^(2d)` fraction of points
(`claim81_slice_disagreement_eventProb_ge_eighth`). The proof combines the support bound of
Remark 2.15, `choose (N - 2d) (k - d) / choose N k`, with estimates for ratios of binomial
coefficients.
-/

namespace Slice.LowDegreeTest

open Gaussian

noncomputable section

lemma claim81_choose_mono_right {N a b : ℕ} (hab : a ≤ b) (hb : b ≤ N / 2) :
    N.choose a ≤ N.choose b := by
  induction b, hab using Nat.le_induction with
  | base => rfl
  | succ n hn ih =>
      exact (ih (by omega)).trans (Nat.choose_le_succ_of_lt_half_left (by omega))

lemma claim81_choose_shift_le {N r d : ℕ} (hdN : 2 * d ≤ N)
    (hdr : d ≤ r) (hdcomp : d ≤ N - r) :
    (N - 2 * d).choose (r - d) ≤ N.choose r := by
  by_cases hcenter : r ≤ N / 2
  · calc
      (N - 2 * d).choose (r - d) ≤ N.choose (r - d) :=
        Nat.choose_le_choose _ (by omega)
      _ ≤ N.choose r := claim81_choose_mono_right (by omega) hcenter
  · by_cases hrN : r ≤ N
    · have hcenter' : N - r ≤ N / 2 := by omega
      have hsymm : (N - 2 * d) - (r - d) = N - r - d := by omega
      have harg : r - d ≤ N - 2 * d := by
        apply Nat.le_sub_of_add_le
        omega
      calc
        (N - 2 * d).choose (r - d) =
            (N - 2 * d).choose ((N - 2 * d) - (r - d)) := by
          symm
          exact Nat.choose_symm harg
        _ = (N - 2 * d).choose (N - r - d) := by rw [hsymm]
        _ ≤ N.choose (N - r - d) := Nat.choose_le_choose _ (by omega)
        _ ≤ N.choose (N - r) :=
          claim81_choose_mono_right (by omega) hcenter'
        _ = N.choose r := by
          exact Nat.choose_symm hrN
    · have hd0 : d = 0 := by omega
      subst d
      simp

/-- A nonzero polynomial of degree at most `d` on `BooleanCube 0 × Slice N r`, with
`d ≤ r` and `d ≤ N - r`, is nonzero at no fewer than `choose (N - 2d) (r - d)` points.

The proof is by strong induction on `d`, applying the induction hypothesis to the difference
polynomial across a swap of two coordinates. -/
theorem claim81_mixed_nonzero_support_card_ge
    {N r d : ℕ} {G : Type*} [AddCommGroup G]
    (hdr : d ≤ r) (hdcomp : d ≤ N - r)
    (p : GroupPolynomial (MixedSliceVariable 0 N) G)
    (hp : p.HasDegreeAtMost d)
    (hnz : ∃ z : BooleanCube 0 × Slice N r,
      GroupPolynomial.eval p mixedSliceCoordinate z ≠ 0) :
    (N - 2 * d).choose (r - d) ≤
      (mixedSliceSupport (n := 0) (N := N) (r := r) p).card := by
  induction d using Nat.strong_induction_on generalizing N r with
  | ind d ih =>
      have hdN : 2 * d ≤ N := by omega
      by_cases hd0 : d = 0
      · subst d
        have hconst : ∀ z z' : BooleanCube 0 × Slice N r,
            GroupPolynomial.eval p mixedSliceCoordinate z =
              GroupPolynomial.eval p mixedSliceCoordinate z' := by
          exact fun z z' => eval_mixedSlice_eq_of_hasDegreeAtMost_zero p
            (by simpa using hp) z z'
        have hsub :
            (Finset.univ : Finset (BooleanCube 0 × Slice N r)) ⊆
              mixedSliceSupport (n := 0) (N := N) (r := r) p := by
          intro z hz
          rw [mem_mixedSliceSupport]
          rcases hnz with ⟨z₀, hz₀⟩
          intro hzero
          apply hz₀
          exact (hconst z₀ z).trans hzero
        have hcard := Finset.card_le_card hsub
        have htarget : N.choose r ≤
            (mixedSliceSupport (n := 0) (N := N) (r := r) p).card := by
          simpa [Fintype.card_prod, BooleanCube, Fintype.card_fun,
            slice_card_eq_choose] using hcard
        simpa using htarget
      · have hdpos : 1 ≤ d := by omega
        by_cases hN2 : N = 2
        · subst N
          have hd1 : d = 1 := by omega
          subst d
          have hsupport : 0 <
              (mixedSliceSupport (n := 0) (N := 2) (r := r) p).card := by
            apply Finset.card_pos.mpr
            rcases hnz with ⟨z, hz⟩
            exact ⟨z, (mem_mixedSliceSupport p z).mpr hz⟩
          have htarget : (2 - 2 * 1).choose (r - 1) = 1 := by
            have hr : r = 1 := by omega
            simp [hr]
          rw [htarget]
          omega
        · have hN3 : 3 ≤ N := by omega
          let f : Slice N r → G := fun S =>
            GroupPolynomial.eval p mixedSliceCoordinate
              ((fun i => Fin.elim0 i), S)
          by_cases hvar : ∃ S T, f S ≠ f T
          · rcases exists_slice_adjacent_ne f hvar with
              ⟨S, i, j, hi, hj, hchange⟩
            have hij : i ≠ j := by
              intro h
              apply hj
              simpa [h] using hi
            have hdis : Disjoint ({i} : Finset (Fin N)) {j} := by
              rw [Finset.disjoint_left]
              intro x hxi hxj
              exact hij ((Finset.mem_singleton.mp hxi).symm.trans
                (Finset.mem_singleton.mp hxj))
            let M := N - 2
            have hM : 0 < M := by
              dsimp [M]
              omega
            have hcard :
                (fixedEndpointResidual ({i} : Finset (Fin N)) {j}).card = M := by
              calc
                (fixedEndpointResidual ({i} : Finset (Fin N)) {j}).card =
                    N - ({i} : Finset (Fin N)).card - ({j} : Finset (Fin N)).card :=
                  fixedEndpointResidual_card _ _ hdis
                _ = M := by simp [M]; omega
            have hsr : 1 + (r - 1) = r := by omega
            rcases mixedSlicePairLift_false_of_fiber i j hdis hcard hsr S hi hj with
              ⟨R, hR⟩
            have htrue :
                mixedSlicePairLift i j hdis hcard hsr true R =
                  Slice.swap S i hi j hj := by
              have hswap := mixedSlicePairLift_true_eq_swap_false
                i j hij hdis hcard hsr R
              simpa [hR] using hswap.symm
            have hneq :
                GroupPolynomial.eval p mixedSliceCoordinate
                    ((fun i => Fin.elim0 i),
                      mixedSlicePairLift i j hdis hcard hsr false R) ≠
                  GroupPolynomial.eval p mixedSliceCoordinate
                    ((fun i => Fin.elim0 i),
                      mixedSlicePairLift i j hdis hcard hsr true R) := by
              simpa [f, hR, htrue] using hchange
            let q := mixedSliceDifferencePolynomial hM
              (affinePairSubstitutePolynomial
                (mixedSlicePairSourceMap i j hdis hcard) (Sum.inr i) (Sum.inr j) p)
            have hq : ∃ z : BooleanCube 0 × Slice M (r - 1),
                GroupPolynomial.eval q mixedSliceCoordinate z ≠ 0 := by
              refine ⟨((fun i => Fin.elim0 i), R), ?_⟩
              have hq' := mixedSliceEvalDifference_ne_zero_of_lifts_ne
                hM i j hij hdis hcard hsr p ((fun i => Fin.elim0 i), R) hneq
              simpa [q] using hq'
            have hqdeg : q.HasDegreeAtMost (d - 1) := by
              dsimp [q]
              exact mixedSliceHasDegreeAtMostDifference hM i j hdis hcard p hp
            have hqbound := ih (d - 1) (by omega) (N := M) (r := r - 1)
              (by omega) (by omega) q hqdeg hq
            have hqcard := mixedSliceDifferenceSupport_card_le
              hM i j hij hdis hcard hsr p
            have htarget :
                (N - 2 * d).choose (r - d) ≤
                  (mixedSliceSupport (n := 0) (N := N) (r := r) p).card := by
              have hchoose :
                  (M - 2 * (d - 1)).choose (r - 1 - (d - 1)) =
                    (N - 2 * d).choose (r - d) := by
                have htop : M - 2 * (d - 1) = N - 2 * d := by
                  dsimp [M]
                  omega
                have hbot : r - 1 - (d - 1) = r - d := by omega
                rw [htop, hbot]
              calc
                (N - 2 * d).choose (r - d) =
                    (M - 2 * (d - 1)).choose (r - 1 - (d - 1)) :=
                  hchoose.symm
                _ ≤ (mixedSliceSupport (n := 0) (N := M) (r := r - 1) q).card :=
                  hqbound
                _ ≤ (mixedSliceSupport (n := 0) (N := N) (r := r) p).card :=
                  hqcard
            exact htarget
          · have hconst : ∀ S T : Slice N r, f S = f T := by
              intro S T
              by_contra hne
              exact hvar ⟨S, T, hne⟩
            have hsub :
                (Finset.univ : Finset (BooleanCube 0 × Slice N r)) ⊆
                  mixedSliceSupport (n := 0) (N := N) (r := r) p := by
              intro z hz
              rw [mem_mixedSliceSupport]
              rcases z with ⟨x, S⟩
              have hnonzero :
                  GroupPolynomial.eval p mixedSliceCoordinate
                    ((fun i => Fin.elim0 i), S) ≠ 0 := by
                intro hzS
                rcases hnz with ⟨z0, hz0⟩
                rcases z0 with ⟨x', S'⟩
                have hxeq' : x' = (fun i => Fin.elim0 i) := Subsingleton.elim _ _
                apply hz0
                rw [hxeq']
                exact (hconst S' S).trans hzS
              have hxeq : x = (fun i => Fin.elim0 i) := Subsingleton.elim _ _
              rw [hxeq]
              exact hnonzero
            have hcard := Finset.card_le_card hsub
            have hfull : N.choose r ≤
                (mixedSliceSupport (n := 0) (N := N) (r := r) p).card := by
              simpa [Fintype.card_prod, BooleanCube, Fintype.card_fun,
                slice_card_eq_choose] using hcard
            exact (claim81_choose_shift_le hdN hdr hdcomp).trans hfull

/-- Remark 2.15 for `Slice N r`: if two polynomials of degree at most `d` differ somewhere, with
`d ≤ r` and `d ≤ N - r`, then they disagree on at least a `choose (N - 2d) (r - d) / choose N r`
fraction of `Slice N r`. The proof applies `claim81_mixed_nonzero_support_card_ge` to their
difference on `BooleanCube 0 × Slice N r`. -/
theorem claim81_slice_disagreement_ratio_ge
    {N r d : ℕ} {G : Type*} [AddCommGroup G]
    (hdr : d ≤ r) (hdcomp : d ≤ N - r)
    (p q : GroupPolynomial (Fin N) G)
    (hp : p.HasDegreeAtMost d) (hq : q.HasDegreeAtMost d)
    (hne : ∃ x : Slice N r,
      GroupPolynomial.eval p sliceCoordinate x ≠
        GroupPolynomial.eval q sliceCoordinate x) :
    ((N - 2 * d).choose (r - d) : ℚ) / (N.choose r : ℚ) ≤
      ((Finset.filter (fun x : Slice N r =>
        GroupPolynomial.eval p sliceCoordinate x ≠
          GroupPolynomial.eval q sliceCoordinate x) Finset.univ).card : ℚ) /
        (Fintype.card (Slice N r) : ℚ) := by
  let diff := groupPolynomialAdd p (groupPolynomialNeg q)
  let mixed : GroupPolynomial (MixedSliceVariable 0 N) G :=
    groupPolynomialMap (fun i : Fin N => (Sum.inr i : MixedSliceVariable 0 N)) diff
  have hdiff : diff.HasDegreeAtMost d := by
    dsimp [diff]
    exact groupPolynomialAdd_hasDegreeAtMost p (groupPolynomialNeg q) hp
      (groupPolynomialNeg_hasDegreeAtMost q hq)
  have hmixed : mixed.HasDegreeAtMost d := by
    dsimp [mixed]
    exact hasDegreeAtMost_groupPolynomialMap
      (fun i : Fin N => (Sum.inr i : MixedSliceVariable 0 N)) diff d hdiff
  have hEval (z : BooleanCube 0 × Slice N r) :
      GroupPolynomial.eval mixed mixedSliceCoordinate z =
        GroupPolynomial.eval diff sliceCoordinate z.2 := by
    dsimp [mixed]
    calc
      GroupPolynomial.eval
          (groupPolynomialMap
            (fun i : Fin N => (Sum.inr i : MixedSliceVariable 0 N)) diff)
          mixedSliceCoordinate z =
          GroupPolynomial.eval diff
            (fun x i => mixedSliceCoordinate x
              (Sum.inr i : MixedSliceVariable 0 N)) z :=
        eval_groupPolynomialMap mixedSliceCoordinate
          (fun i : Fin N => (Sum.inr i : MixedSliceVariable 0 N)) diff z
      _ = GroupPolynomial.eval diff sliceCoordinate z.2 := by
        simp [GroupPolynomial.eval, GroupPolynomial.monomialEval,
          mixedSliceCoordinate, sliceCoordinate]
  have hnz : ∃ z : BooleanCube 0 × Slice N r,
      GroupPolynomial.eval mixed mixedSliceCoordinate z ≠ 0 := by
    rcases hne with ⟨x, hx⟩
    refine ⟨((fun i => Fin.elim0 i), x), ?_⟩
    rw [hEval]
    rw [eval_groupPolynomialAdd, eval_groupPolynomialNeg]
    simpa [diff, sub_eq_add_neg] using (sub_ne_zero.mpr hx)
  have hmixedCard := claim81_mixed_nonzero_support_card_ge hdr hdcomp
    mixed hmixed hnz
  let target : Finset (Slice N r) := Finset.filter (fun x : Slice N r =>
    GroupPolynomial.eval p sliceCoordinate x ≠
      GroupPolynomial.eval q sliceCoordinate x) Finset.univ
  have hcard : (mixedSliceSupport (n := 0) (N := N) (r := r) mixed).card =
      target.card := by
    apply Finset.card_bij (fun z _ => z.2)
    · intro z hz
      rw [Finset.mem_filter]
      constructor
      · exact Finset.mem_univ _
      · rw [mem_mixedSliceSupport] at hz
        rw [hEval z] at hz
        rw [eval_groupPolynomialAdd, eval_groupPolynomialNeg] at hz
        have hsub :
            GroupPolynomial.eval p sliceCoordinate z.2 -
                GroupPolynomial.eval q sliceCoordinate z.2 ≠ 0 := by
          simpa [diff, sub_eq_add_neg] using hz
        exact sub_ne_zero.mp hsub
    · intro z hz z' hz' hzz'
      apply Prod.ext
      · exact Subsingleton.elim _ _
      · exact hzz'
    · intro x hx
      refine ⟨((fun i => Fin.elim0 i), x), ?_, rfl⟩
      rw [mem_mixedSliceSupport, hEval]
      rw [eval_groupPolynomialAdd, eval_groupPolynomialNeg]
      simpa [diff, sub_eq_add_neg] using
        (sub_ne_zero.mpr (Finset.mem_filter.mp hx).2)
  rw [hcard] at hmixedCard
  have hcountQ :
      ((N - 2 * d).choose (r - d) : ℚ) ≤
        (target.card : ℚ) := by
    exact_mod_cast hmixedCard
  have hrN : r ≤ N := by
    rcases hne with ⟨x, hx⟩
    rw [← x.2]
    simpa using (Finset.card_le_univ x.1)
  have hchoose : 0 < N.choose r := Nat.choose_pos hrN
  have hden : 0 < (N.choose r : ℚ) := by exact_mod_cast hchoose
  have hdiv := (div_le_div_iff_of_pos_right hden).mpr hcountQ
  simpa [target, slice_card_eq_choose] using hdiv

/-- The ratio `choose (u - 2d) (k - d) / choose u k` of Remark 2.15 equals
`k.descFactorial d · (u - k).descFactorial d / u.descFactorial (2d)`. -/
lemma claim81_choose_overlap_ratio_eq_descFactorial
    {u k d : ℕ} (hku : k ≤ u) (hdk : d ≤ k) (hdu : d ≤ u - k) :
    ((u - 2 * d).choose (k - d) : ℚ) / (u.choose k : ℚ) =
      ((k.descFactorial d : ℚ) * ((u - k).descFactorial d : ℚ)) /
        (u.descFactorial (2 * d) : ℚ) := by
  have hdu' : d + k ≤ u := (Nat.le_sub_iff_add_le hku).mp hdu
  have htop : k - d ≤ u - 2 * d := by omega
  have hrem : u - 2 * d - (k - d) = u - k - d := by omega
  have h1 := Nat.cast_choose ℚ htop
  have h2 := Nat.cast_choose ℚ hku
  rw [h1, h2, hrem]
  have hkfac : (k - d).factorial * k.descFactorial d = k.factorial :=
    Nat.factorial_mul_descFactorial hdk
  have hrfac : (u - k - d).factorial * (u - k).descFactorial d =
      (u - k).factorial := Nat.factorial_mul_descFactorial hdu
  have hufac : (u - 2 * d).factorial * u.descFactorial (2 * d) =
      u.factorial := by
    apply Nat.factorial_mul_descFactorial
    omega
  have hkfacQ : ((k - d).factorial : ℚ) * (k.descFactorial d : ℚ) =
      (k.factorial : ℚ) := by exact_mod_cast hkfac
  have hrfacQ : ((u - k - d).factorial : ℚ) *
        ((u - k).descFactorial d : ℚ) =
      ((u - k).factorial : ℚ) := by exact_mod_cast hrfac
  have hufacQ : ((u - 2 * d).factorial : ℚ) *
        (u.descFactorial (2 * d) : ℚ) =
      (u.factorial : ℚ) := by exact_mod_cast hufac
  have hdesc : (u.descFactorial (2 * d) : ℚ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt ((Nat.descFactorial_pos).mpr (by omega)))
  field_simp [hdesc]
  rw [← hkfacQ, ← hrfacQ, ← hufacQ]
  ring

/-- If `c ≤ 4 (N - i)` for every `i < d`, then `(c / 4)^d ≤ N.descFactorial d`. -/
lemma claim81_descFactorial_lower_of_pointwise
    {N d c : ℕ} (hdN : d ≤ N)
    (hpoint : ∀ i < d, c ≤ 4 * (N - i)) :
    ((c : ℚ) / 4) ^ d ≤ (N.descFactorial d : ℚ) := by
  induction d generalizing N c with
  | zero => simp
  | succ d ih =>
      rw [Nat.descFactorial_succ]
      have hprev : ((c : ℚ) / 4) ^ d ≤ (N.descFactorial d : ℚ) := by
        apply ih (by omega)
        intro i hi
        exact hpoint i (by omega)
      have hfactorNat : c ≤ (N - d) * 4 := by
        simpa [Nat.mul_comm] using hpoint d (by omega)
      have hfactorNatQ : (c : ℚ) ≤ ((N - d : ℕ) : ℚ) * 4 := by
        exact_mod_cast hfactorNat
      have hfactor : (c : ℚ) / 4 ≤ (N - d : ℚ) := by
        rw [Nat.cast_sub (by omega : d ≤ N)] at hfactorNatQ
        apply (div_le_iff₀ (by norm_num : (0 : ℚ) < 4)).2
        nlinarith
      have hnonneg : (0 : ℚ) ≤ (c : ℚ) / 4 := by positivity
      have hdesc : (0 : ℚ) ≤ (N.descFactorial d : ℚ) := by positivity
      calc
        ((c : ℚ) / 4) ^ (d + 1) =
            (c : ℚ) / 4 * ((c : ℚ) / 4) ^ d := by ring
        _ ≤ (c : ℚ) / 4 * (N.descFactorial d : ℚ) :=
          mul_le_mul_of_nonneg_left hprev hnonneg
        _ ≤ (N - d : ℚ) * (N.descFactorial d : ℚ) :=
          mul_le_mul_of_nonneg_right hfactor hdesc
        _ = (N.descFactorial (d + 1) : ℚ) := by
          rw [Nat.descFactorial_succ, Nat.cast_mul]
          simp [Nat.cast_sub (by omega : d ≤ N)]

/-- If `N - i ≤ c` for every `i < d`, then `N.descFactorial d ≤ c^d`. -/
lemma claim81_descFactorial_upper_of_pointwise
    {N d c : ℕ} (hpoint : ∀ i < d, N - i ≤ c) :
    (N.descFactorial d : ℚ) ≤ (c : ℚ) ^ d := by
  induction d generalizing N c with
  | zero => simp
  | succ d ih =>
      rw [Nat.descFactorial_succ, Nat.cast_mul]
      have hprev : (N.descFactorial d : ℚ) ≤ (c : ℚ) ^ d := by
        apply ih
        intro i hi
        exact hpoint i (by omega)
      have hfactorNat : N - d ≤ c := hpoint d (by omega)
      have hfactor : ((N - d : ℕ) : ℚ) ≤ (c : ℚ) := by
        exact_mod_cast hfactorNat
      have hdesc : (0 : ℚ) ≤ (N.descFactorial d : ℚ) := by positivity
      have hc : (0 : ℚ) ≤ (c : ℚ) := by positivity
      calc
        ((N - d : ℕ) : ℚ) * (N.descFactorial d : ℚ) ≤
            (c : ℚ) * (c : ℚ) ^ d :=
          mul_le_mul hfactor hprev (by positivity) hc
        _ = (c : ℚ) ^ (d + 1) := by ring

/-- For `0 < k ≤ u`, `4d ≤ k` and `u / 2 ≤ k ≤ 2u / 3`, the ratio of Remark 2.15 satisfies
`(1/8)^(2d) ≤ choose (u - 2d) (k - d) / choose u k`. This is the bound used in equation (36). -/
theorem claim81_choose_overlap_ratio_ge_eighth
    {u k d : ℕ} (hkp : 0 < k) (hku : k ≤ u) (hdk : 4 * d ≤ k)
    (hlo : 3 * k ≤ 2 * u) (hhi : u ≤ 2 * k) :
    ((1 : ℚ) / 8) ^ (2 * d) ≤
      ((u - 2 * d).choose (k - d) : ℚ) / (u.choose k : ℚ) := by
  have hdu : d ≤ u - k := by omega
  have h2du : 2 * d ≤ u := by omega
  have hratio := claim81_choose_overlap_ratio_eq_descFactorial hku
    (by omega) hdu
  have hK : ((k : ℚ) / 4) ^ d ≤ (k.descFactorial d : ℚ) := by
    apply claim81_descFactorial_lower_of_pointwise (by omega)
    intro i hi
    omega
  have hB : ((k : ℚ) / 4) ^ d ≤ ((u - k).descFactorial d : ℚ) := by
    apply claim81_descFactorial_lower_of_pointwise hdu
    intro i hi
    omega
  have hU : (u.descFactorial (2 * d) : ℚ) ≤
      ((2 * k : ℕ) : ℚ) ^ (2 * d) := by
    apply claim81_descFactorial_upper_of_pointwise
      (N := u) (d := 2 * d) (c := 2 * k)
    intro i hi
    omega
  have hnum :
      ((k : ℚ) / 4) ^ d * ((k : ℚ) / 4) ^ d ≤
        (k.descFactorial d : ℚ) * ((u - k).descFactorial d : ℚ) := by
    exact mul_le_mul hK hB (by positivity) (by positivity)
  have hden : (0 : ℚ) < (u.descFactorial (2 * d) : ℚ) := by
    exact_mod_cast (Nat.descFactorial_pos.mpr h2du)
  have hleft :
      (((k : ℚ) / 4) ^ d * ((k : ℚ) / 4) ^ d) /
          ((2 * k : ℕ) : ℚ) ^ (2 * d) ≤
        ((k.descFactorial d : ℚ) * ((u - k).descFactorial d : ℚ)) /
          ((2 * k : ℕ) : ℚ) ^ (2 * d) :=
    div_le_div_of_nonneg_right hnum (by positivity)
  have hright :
      ((k.descFactorial d : ℚ) * ((u - k).descFactorial d : ℚ)) /
          ((2 * k : ℕ) : ℚ) ^ (2 * d) ≤
        ((k.descFactorial d : ℚ) * ((u - k).descFactorial d : ℚ)) /
          (u.descFactorial (2 * d) : ℚ) := by
    apply div_le_div_of_nonneg_left
    · positivity
    · exact hden
    · exact hU
  rw [hratio]
  have hkq : (k : ℚ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt hkp)
  have hbase :
      ((1 : ℚ) / 8) ^ 2 =
        (((k : ℚ) / 4) ^ 2) / ((2 * k : ℕ) : ℚ) ^ 2 := by
    field_simp [hkq]
    rw [Nat.cast_mul]
    ring
  have hnumPow :
      (((k : ℚ) / 4) ^ 2) ^ d =
        (k : ℚ) ^ (2 * d) / (4 : ℚ) ^ (2 * d) := by
    rw [← div_pow, ← pow_mul]
  have hdenPow :
      (((2 * k : ℕ) : ℚ) ^ 2) ^ d =
        ((2 * k : ℕ) : ℚ) ^ (2 * d) := by
    rw [← pow_mul]
  have hprodPow :
      ((k : ℚ) / 4) ^ d * ((k : ℚ) / 4) ^ d =
        ((k : ℚ) / 4) ^ (2 * d) := by
    rw [← pow_add]
    congr 1
    omega
  calc
    ((1 : ℚ) / 8) ^ (2 * d) =
        (((1 : ℚ) / 8) ^ 2) ^ d := by rw [pow_mul]
    _ = ((((k : ℚ) / 4) ^ 2) / ((2 * k : ℕ) : ℚ) ^ 2) ^ d := by
      rw [hbase]
    _ = (((k : ℚ) / 4) ^ 2) ^ d /
        (((2 * k : ℕ) : ℚ) ^ 2) ^ d := by rw [div_pow]
    _ = ((k : ℚ) / 4) ^ (2 * d) /
        ((2 * k : ℕ) : ℚ) ^ (2 * d) := by rw [hnumPow, hdenPow, div_pow]
    _ = (((k : ℚ) / 4) ^ d * ((k : ℚ) / 4) ^ d) /
        ((2 * k : ℕ) : ℚ) ^ (2 * d) := by rw [hprodPow]
    _ ≤ _ := hleft.trans hright

/-- For `0 < k ≤ N`, `4d ≤ k` and `N / 2 ≤ k ≤ 2N / 3`, two polynomials of degree at most `d`
that differ somewhere on `Slice N k` disagree with probability at least `(1/8)^(2d)` at a uniform
point of `Slice N k`. -/
theorem claim81_slice_disagreement_eventProb_ge_eighth
    {N k d : ℕ} {G : Type*} [AddCommGroup G]
    (hkp : 0 < k) (hku : k ≤ N) (hdk : 4 * d ≤ k)
    (hlo : 3 * k ≤ 2 * N) (hhi : N ≤ 2 * k)
    (p q : GroupPolynomial (Fin N) G)
    (hp : p.HasDegreeAtMost d) (hq : q.HasDegreeAtMost d)
    (hne : ∃ x : Slice N k,
      GroupPolynomial.eval p sliceCoordinate x ≠
        GroupPolynomial.eval q sliceCoordinate x) :
    ((1 : ℝ) / 8) ^ (2 * d) ≤
      Probability.eventProb (fun x : Slice N k =>
        GroupPolynomial.eval p sliceCoordinate x ≠
          GroupPolynomial.eval q sliceCoordinate x) := by
  have hratio := claim81_slice_disagreement_ratio_ge
    (N := N) (r := k) (d := d)
    (by omega) (by omega) p q hp hq hne
  have huniform := claim81_choose_overlap_ratio_ge_eighth
    hkp hku hdk hlo hhi
  have hratio' :
      ((1 : ℚ) / 8) ^ (2 * d) ≤
        ((Finset.filter (fun x : Slice N k =>
          GroupPolynomial.eval p sliceCoordinate x ≠
            GroupPolynomial.eval q sliceCoordinate x) Finset.univ).card : ℚ) /
          (Fintype.card (Slice N k) : ℚ) := by
    exact huniform.trans hratio
  have hratioR0 :
      (((((1 : ℚ) / 8) ^ (2 * d) : ℚ) : ℝ)) ≤
        (((Finset.filter (fun x : Slice N k =>
          GroupPolynomial.eval p sliceCoordinate x ≠
            GroupPolynomial.eval q sliceCoordinate x) Finset.univ).card : ℚ) : ℝ) /
          ((Fintype.card (Slice N k) : ℚ) : ℝ) := by
    exact_mod_cast hratio'
  have hratioR :
      ((1 : ℝ) / 8) ^ (2 * d) ≤
        ((Finset.filter (fun x : Slice N k =>
          GroupPolynomial.eval p sliceCoordinate x ≠
            GroupPolynomial.eval q sliceCoordinate x) Finset.univ).card : ℝ) /
          (Fintype.card (Slice N k) : ℝ) := by
    simpa using hratioR0
  rw [Probability.eventProb_eq_filter_card_div]
  simpa [slice_card_eq_choose] using hratioR

/-- If the event `E ω` has probability at least `c` whenever `Bad ω` holds, then
`c · Pr[Bad] ≤ E_ω Pr[E ω]`. This passes from the conditional bound in equation (36) to the joint
probability. -/
lemma claim81_avg_dependentEventProb_ge_mul
    {Ω : Type*} [Fintype Ω]
    {β : Ω → Type*} [∀ ω, Fintype (β ω)]
    (Bad : Ω → Prop) (E : ∀ ω, β ω → Prop) (c : ℝ)
    (hpoint : ∀ ω, Bad ω → c ≤ Probability.eventProb (E ω)) :
    c * Probability.eventProb Bad ≤
      Probability.avg (fun ω => Probability.eventProb (E ω)) := by
  have hindicator :
      ∀ ω, c * (if Bad ω then (1 : ℝ) else 0) ≤
        Probability.eventProb (E ω) := by
    intro ω
    by_cases hω : Bad ω
    · simpa [hω] using hpoint ω hω
    · simpa [hω] using Probability.eventProb_nonneg (E ω)
  have havg := Probability.avg_le_avg hindicator
  calc
    c * Probability.eventProb Bad =
        c * Probability.avg (fun ω => if Bad ω then (1 : ℝ) else 0) := by
      rfl
    _ = Probability.avg (fun ω => c * (if Bad ω then (1 : ℝ) else 0)) := by
      rw [Probability.avg_mul_left]
    _ ≤ Probability.avg (fun ω => Probability.eventProb (E ω)) := havg

end
end Slice.LowDegreeTest
