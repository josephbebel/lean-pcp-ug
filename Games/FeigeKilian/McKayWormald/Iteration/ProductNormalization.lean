import Games.FeigeKilian.McKayWormald.Iteration.DegreeRegrouping

/-!
# McKay--Wormald: mixed-chain product normalization

This file performs the exact product split needed after iterating the one-edge switching bounds
along a mixed list of prescribed loops and non-loop edges.  The residual-degree, cell-multiplicity
and residual edge-count products are kept as separate factors; the correction product is bounded
below by its terminal value but not estimated further here.  The finite upper and lower bounds are
those of Theorems 3.3 and 3.6 of McKay, *Asymptotics for symmetric 0-1 matrices with prescribed
row sums*.
-/

namespace Games.FeigeKilian
section

noncomputable section

open Classical
open Filter
open scoped BigOperators

/-- The ordered collision-adjusted residual denominator in the finite Theorem 3.3 upper bound:
the product, over the prescribed occurrences in the list, of `M - |H + pre|` minus the loop
collision scale (for a loop) or minus the close-switching `Δ` (for a non-loop edge), where `pre`
is the prefix already added. -/
def mckayWormaldMixedUpperResidualProduct {n : ℕ}
    (L : MckayWormaldSupportGraph (Fin n))
    (k : Fin n → ℕ) (M : ℕ)
    (H : MckayWormaldMultigraph (Fin n))
    (pre : List (mckayWormaldPrescribedEdge n)) :
    List (mckayWormaldPrescribedEdge n) → ℕ
  | [] => 1
  | Sum.inl i :: es =>
      (M - mckayWormaldMultigraphEdgeCount (mckayWormaldEdgeFold H pre) -
          mckayWormaldLoopUpperCollisionScale L k) *
        mckayWormaldMixedUpperResidualProduct L k M H
          (pre ++ ([Sum.inl i] : List (mckayWormaldPrescribedEdge n))) es
  | Sum.inr e :: es =>
      (M - mckayWormaldMultigraphEdgeCount (mckayWormaldEdgeFold H pre) -
          mckayWormaldCloseSwitchingDelta L k) *
        mckayWormaldMixedUpperResidualProduct L k M H
          (pre ++ ([Sum.inr e] : List (mckayWormaldPrescribedEdge n))) es

theorem mckayWormaldCloseSwitchingDelta_le_loopUpperCollisionScale {n : ℕ}
    (L : MckayWormaldSupportGraph (Fin n)) (k : Fin n → ℕ) :
    mckayWormaldCloseSwitchingDelta L k ≤
      mckayWormaldLoopUpperCollisionScale L k := by
  unfold mckayWormaldCloseSwitchingDelta
  unfold mckayWormaldLoopUpperCollisionScale
  have hsub :
      mckayWormaldDegreeMaximum k +
          mckayWormaldSupportDegreeMaximum L - 3 ≤
        mckayWormaldDegreeMaximum k +
          mckayWormaldSupportDegreeMaximum L := Nat.sub_le _ _
  have hmul := Nat.mul_le_mul_left (mckayWormaldDegreeMaximum k) hsub
  nlinarith

/-- When `g (g + ℓ - 3) ≥ 1` (`g`, `ℓ` the maximum degrees of `k` and of `L`), the loop collision
scale is at most `2 g (g + ℓ)`, the order stated in Theorem 3.3. -/
theorem mckayWormaldLoopUpperCollisionScale_le_two_mul_degreeScale {n : ℕ}
    (L : MckayWormaldSupportGraph (Fin n)) (k : Fin n → ℕ)
    (hbranch : 1 ≤ mckayWormaldDegreeMaximum k *
      (mckayWormaldDegreeMaximum k +
        mckayWormaldSupportDegreeMaximum L - 3)) :
    mckayWormaldLoopUpperCollisionScale L k ≤
      2 * (mckayWormaldDegreeMaximum k *
        (mckayWormaldDegreeMaximum k +
          mckayWormaldSupportDegreeMaximum L)) := by
  let g := mckayWormaldDegreeMaximum k
  let ell := mckayWormaldSupportDegreeMaximum L
  have hg : 1 ≤ g := by
    by_contra h
    have hg0 : g = 0 := by omega
    simp [g, hg0] at hbranch
  have hfactor : 1 ≤ g + ell - 3 := by
    by_contra h
    have hz : g + ell - 3 = 0 := by omega
    simp [g, ell, hz] at hbranch
  have hsum : 4 ≤ g + ell := by omega
  have honeg : 1 + g ≤ g * (g + ell) := by nlinarith
  dsimp [mckayWormaldLoopUpperCollisionScale, g, ell]
  nlinarith [honeg]

/-- In the little-o regime (`M → ∞`, `|H| = o(M)`, `g (g + ℓ) |J| = o(M)`), eventually the
half-port count is positive and the two finite smallness conditions used by the upper residual
bound hold.  The half-port count is integral because a nonempty source class contains a
fixed-point-free involution of the ports. -/
theorem mckayWormald_eventually_upperResidual_smallness
    {ι : Type*} (l : Filter ι)
    (n : ι → ℕ)
    (k : ∀ i, Fin (n i) → ℕ)
    (L : ∀ i, MckayWormaldSupportGraph (Fin (n i)))
    (H J : ∀ i, MckayWormaldMultigraph (Fin (n i)))
    (hM : Tendsto
      (fun i => ((∑ v : Fin (n i), k i v) : ℝ)) l atTop)
    (hHsmall :
      (fun i => (mckayWormaldMultigraphEdgeCount (H i) : ℝ)) =o[l]
        (fun i => ((∑ v : Fin (n i), k i v) : ℝ)))
    (hJsmall :
      (fun i =>
        (mckayWormaldDegreeMaximum (k i) : ℝ) *
          ((mckayWormaldDegreeMaximum (k i) : ℝ) +
            (mckayWormaldSupportDegreeMaximum (L i) : ℝ)) *
            (mckayWormaldMultigraphEdgeCount (J i) : ℝ)) =o[l]
        (fun i => ((∑ v : Fin (n i), k i v) : ℝ)))
    (hbranch : ∀ᶠ i in l,
      1 ≤ mckayWormaldDegreeMaximum (k i) *
          (mckayWormaldDegreeMaximum (k i) +
            mckayWormaldSupportDegreeMaximum (L i) - 3) ∧
        1 ≤ mckayWormaldMultigraphEdgeCount (J i))
    (hnonempty : ∀ᶠ i in l,
      0 < Fintype.card (mckayWormaldGraphClass (L i) (H i) (k i))) :
    ∀ᶠ i in l,
      0 < (∑ v : Fin (n i), k i v) / 2 ∧
      2 * (mckayWormaldMultigraphEdgeCount (H i) +
        mckayWormaldLoopUpperCollisionScale (L i) (k i) +
          mckayWormaldMultigraphEdgeCount (J i)) ≤
        (∑ v : Fin (n i), k i v) / 2 ∧
      2 * mckayWormaldLoopUpperCollisionScale (L i) (k i) *
          mckayWormaldMultigraphEdgeCount (J i) ≤
        (∑ v : Fin (n i), k i v) / 2 := by
  have hparity : ∀ᶠ i in l, 2 ∣ ∑ v : Fin (n i), k i v := by
    filter_upwards [hnonempty] with i hi
    obtain ⟨p⟩ := Fintype.card_pos_iff.mp hi
    have hEven : Even (Fintype.card (mckayWormaldPort (k i))) :=
      mckayWormald_finitePairingOn_card_even p.1
    rw [even_iff_two_dvd] at hEven
    simpa [mckayWormaldPort, Fintype.card_sigma] using hEven
  have hHbound := hHsmall.bound (by norm_num : (0 : ℝ) < 1 / 16)
  have hJbound := hJsmall.bound (by norm_num : (0 : ℝ) < 1 / 16)
  have hSpos : ∀ᶠ i in l,
      (0 : ℝ) < ((∑ v : Fin (n i), k i v) : ℝ) :=
    hM.eventually_gt_atTop 0
  filter_upwards [hparity, hHbound, hJbound, hSpos, hbranch] with
    i hpar hHb hJb hSp hb
  let S := ∑ v : Fin (n i), k i v
  let h := mckayWormaldMultigraphEdgeCount (H i)
  let g := mckayWormaldDegreeMaximum (k i)
  let ell := mckayWormaldSupportDegreeMaximum (L i)
  let j := mckayWormaldMultigraphEdgeCount (J i)
  let q := g * (g + ell)
  let P := q * j
  let Gamma := mckayWormaldLoopUpperCollisionScale (L i) (k i)
  have hS : 0 < S := by
    exact_mod_cast hSp
  have hcastS : (S : ℝ) = ∑ v : Fin (n i), (k i v : ℝ) := by
    simp [S]
  change ‖(h : ℝ)‖ ≤
    (1 / 16 : ℝ) * ‖∑ v : Fin (n i), (k i v : ℝ)‖ at hHb
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), Real.norm_eq_abs,
    abs_of_nonneg (by positivity), ← hcastS] at hHb
  have hH16 : 16 * h ≤ S := by
    exact_mod_cast (show (16 : ℝ) * h ≤ S by nlinarith [hHb])
  change ‖(g : ℝ) * ((g : ℝ) + (ell : ℝ)) * (j : ℝ)‖ ≤
    (1 / 16 : ℝ) * ‖∑ v : Fin (n i), (k i v : ℝ)‖ at hJb
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), Real.norm_eq_abs,
    abs_of_nonneg (by positivity), ← hcastS] at hJb
  have hP16 : 16 * P ≤ S := by
    have hcastP : (P : ℝ) =
        (g : ℝ) * ((g : ℝ) + (ell : ℝ)) * (j : ℝ) := by
      simp [P, q]
    rw [← hcastP] at hJb
    have hr : (16 : ℝ) * P ≤ S := by nlinarith [hJb]
    exact_mod_cast hr
  have hGamma : Gamma ≤ 2 * q := by
    dsimp [Gamma, q, g, ell]
    exact mckayWormaldLoopUpperCollisionScale_le_two_mul_degreeScale
      (L i) (k i) hb.1
  have hq : 1 ≤ q := by
    dsimp [q, g, ell]
    have hg : 1 ≤ mckayWormaldDegreeMaximum (k i) := by
      by_contra hn
      have hz : mckayWormaldDegreeMaximum (k i) = 0 := by omega
      simp [hz] at hb
    nlinarith
  have hj : 1 ≤ j := by
    simpa [j] using hb.2
  have hjP : j ≤ P := by
    dsimp [P]
    nlinarith
  have hGammaP : Gamma ≤ 2 * P := by
    have hqP : q ≤ P := by
      dsimp [P]
      nlinarith
    omega
  have hGammaMulP : Gamma * j ≤ 2 * P := by
    dsimp [P]
    simpa [Nat.mul_assoc] using Nat.mul_le_mul_right j hGamma
  have hmass4 : 4 * (h + Gamma + j) ≤ S := by omega
  have hprod8 : 2 * (2 * Gamma * j) ≤ S := by
    calc
      2 * (2 * Gamma * j) = 4 * (Gamma * j) := by ring
      _ ≤ 4 * (2 * P) := Nat.mul_le_mul_left 4 hGammaMulP
      _ ≤ 16 * P := by omega
      _ ≤ S := hP16
  have hparS : 2 ∣ S := by
    simpa [S] using hpar
  obtain ⟨T, hT⟩ := hparS
  have hhalf : S / 2 = T := by omega
  have hMpos : 0 < S / 2 := by omega
  have hmass : 2 * (h + Gamma + j) ≤ S / 2 := by omega
  have hprod : 2 * Gamma * j ≤ S / 2 := by omega
  simpa [S, h, Gamma, j] using
    And.intro hMpos (And.intro hmass hprod)

/-- The finite upper residual error `4 · (collision scale) · |J| / M` is
`O(g (g + ℓ) |J| / ∑ k)`, the error scale stated in Theorem 3.3. -/
theorem mckayWormald_upperResidualError_isBigO_degreeScale
    {ι : Type*} (l : Filter ι)
    (n : ι → ℕ)
    (k : ∀ i, Fin (n i) → ℕ)
    (L : ∀ i, MckayWormaldSupportGraph (Fin (n i)))
    (H J : ∀ i, MckayWormaldMultigraph (Fin (n i)))
    (hM : Tendsto
      (fun i => ((∑ v : Fin (n i), k i v) : ℝ)) l atTop)
    (hbranch : ∀ᶠ i in l,
      1 ≤ mckayWormaldDegreeMaximum (k i) *
        (mckayWormaldDegreeMaximum (k i) +
          mckayWormaldSupportDegreeMaximum (L i) - 3))
    (hnonempty : ∀ᶠ i in l,
      0 < Fintype.card (mckayWormaldGraphClass (L i) (H i) (k i))) :
    (fun i =>
      4 * ((mckayWormaldLoopUpperCollisionScale (L i) (k i) : ℝ) *
        (mckayWormaldMultigraphEdgeCount (J i) : ℝ)) /
        ((∑ v : Fin (n i), k i v) / 2 : ℕ)) =O[l]
      (fun i =>
        ((mckayWormaldDegreeMaximum (k i) : ℝ) *
          ((mckayWormaldDegreeMaximum (k i) : ℝ) +
            (mckayWormaldSupportDegreeMaximum (L i) : ℝ)) *
          (mckayWormaldMultigraphEdgeCount (J i) : ℝ)) /
          ((∑ v : Fin (n i), k i v) : ℝ)) := by
  have hparity : ∀ᶠ i in l, 2 ∣ ∑ v : Fin (n i), k i v := by
    filter_upwards [hnonempty] with i hi
    obtain ⟨p⟩ := Fintype.card_pos_iff.mp hi
    have hEven : Even (Fintype.card (mckayWormaldPort (k i))) :=
      mckayWormald_finitePairingOn_card_even p.1
    rw [even_iff_two_dvd] at hEven
    simpa [mckayWormaldPort, Fintype.card_sigma] using hEven
  have hSpos : ∀ᶠ i in l,
      (0 : ℝ) < ((∑ v : Fin (n i), k i v) : ℝ) :=
    hM.eventually_gt_atTop 0
  apply Asymptotics.IsBigO.of_bound 16
  filter_upwards [hparity, hSpos, hbranch] with i hpar hSp hb
  let S := ∑ v : Fin (n i), k i v
  let M := S / 2
  let g := mckayWormaldDegreeMaximum (k i)
  let ell := mckayWormaldSupportDegreeMaximum (L i)
  let j := mckayWormaldMultigraphEdgeCount (J i)
  let q := g * (g + ell)
  let Gamma := mckayWormaldLoopUpperCollisionScale (L i) (k i)
  have hS : 0 < S := by
    exact_mod_cast hSp
  have hMnat : 0 < M := by
    dsimp [M, S]
    omega
  have hGamma : Gamma ≤ 2 * q := by
    dsimp [Gamma, q, g, ell]
    exact mckayWormaldLoopUpperCollisionScale_le_two_mul_degreeScale
      (L i) (k i) hb
  have hparS : 2 ∣ S := by
    simpa [S] using hpar
  have hSM : S = 2 * M := by
    dsimp [M]
    omega
  have hSr : (0 : ℝ) < S := by
    exact_mod_cast hS
  have hMr : (0 : ℝ) < M := by
    exact_mod_cast hMnat
  have hGammaR : (Gamma : ℝ) ≤ 2 * (q : ℝ) := by
    exact_mod_cast hGamma
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), Real.norm_eq_abs,
    abs_of_nonneg (by positivity)]
  have hineq : 4 * ((Gamma : ℝ) * (j : ℝ)) / (M : ℝ) ≤
      16 * (((q : ℝ) * (j : ℝ)) / (S : ℝ)) := by
    rw [show 16 * (((q : ℝ) * (j : ℝ)) / (S : ℝ)) =
      (16 * (q : ℝ) * (j : ℝ)) / (S : ℝ) by ring]
    rw [div_le_div_iff₀ hMr hSr]
    have hSMr : (S : ℝ) = 2 * (M : ℝ) := by
      exact_mod_cast hSM
    rw [hSMr]
    have hmul : (Gamma : ℝ) * (j : ℝ) * (M : ℝ) ≤
        (2 * (q : ℝ)) * (j : ℝ) * (M : ℝ) := by
      gcongr
    nlinarith
  simpa [Gamma, j, M, S, q, g, ell] using hineq

/-- The ordered upper residual product dominates one uniformly shifted falling factorial. -/
theorem mckayWormaldMixedUpperResidualProduct_ge_descFactorial {n : ℕ}
    (L : MckayWormaldSupportGraph (Fin n))
    (k : Fin n → ℕ) (M : ℕ)
    (H : MckayWormaldMultigraph (Fin n))
    (pre es : List (mckayWormaldPrescribedEdge n)) :
    (M - mckayWormaldMultigraphEdgeCount (mckayWormaldEdgeFold H pre) -
        mckayWormaldLoopUpperCollisionScale L k).descFactorial es.length ≤
      mckayWormaldMixedUpperResidualProduct L k M H pre es := by
  induction es generalizing pre with
  | nil =>
      simp [mckayWormaldMixedUpperResidualProduct]
  | cons e es ih =>
      let a := M - mckayWormaldMultigraphEdgeCount
        (mckayWormaldEdgeFold H pre) -
          mckayWormaldLoopUpperCollisionScale L k
      have hnext := mckayWormaldEdgeFold_append_singleton H pre e
      have hcount := congrArg mckayWormaldMultigraphEdgeCount hnext
      have htail :
          (a - 1).descFactorial es.length ≤
            mckayWormaldMixedUpperResidualProduct L k M H (pre ++ [e]) es := by
        have hih := ih (pre := pre ++ [e])
        rw [hcount, mckayWormaldMultigraphEdgeCount_add,
          mckayWormaldPrescribedEdgeMultigraph_edgeCount_eq_one] at hih
        have hsub :
            M - (mckayWormaldMultigraphEdgeCount
                (mckayWormaldEdgeFold H pre) + 1) -
                mckayWormaldLoopUpperCollisionScale L k = a - 1 := by
          dsimp [a]
          omega
        rw [hsub] at hih
        exact hih
      rw [List.length_cons, ← mckayWormald_mul_descFactorial_sub_one]
      cases e with
      | inl i =>
          rw [mckayWormaldMixedUpperResidualProduct]
          exact Nat.mul_le_mul_left a htail
      | inr e =>
          rw [mckayWormaldMixedUpperResidualProduct]
          have hscale :=
            mckayWormaldCloseSwitchingDelta_le_loopUpperCollisionScale L k
          have hfactor :
              a ≤ M - mckayWormaldMultigraphEdgeCount
                (mckayWormaldEdgeFold H pre) -
                  mckayWormaldCloseSwitchingDelta L k := by
            dsimp [a]
            omega
          exact Nat.mul_le_mul hfactor htail

theorem mckayWormaldMixedUpperResidualProduct_canonical_ge_descFactorial {n : ℕ}
    (L : MckayWormaldSupportGraph (Fin n))
    (k : Fin n → ℕ) (M : ℕ)
    (H J : MckayWormaldMultigraph (Fin n)) :
    (M - mckayWormaldMultigraphEdgeCount H -
        mckayWormaldLoopUpperCollisionScale L k).descFactorial
          (mckayWormaldMultigraphEdgeCount J) ≤
      mckayWormaldMixedUpperResidualProduct L k M H []
        (mckayWormaldCanonicalEdgeList J) := by
  simpa [mckayWormaldEdgeFold, mckayWormaldCanonicalEdgeList_length] using
    mckayWormaldMixedUpperResidualProduct_ge_descFactorial
      L k M H [] (mckayWormaldCanonicalEdgeList J)

/-- The quotient of an unshifted falling factorial by a uniformly shifted one is at most the
`m`-th power of the worst (terminal) relative loss: for `C + m ≤ A`,
`A^{(m)} / (A - C)^{(m)} ≤ (1 + C / (A - C - m + 1))^m`.  This is the finite product comparison
used in the upper-error half of Theorem 3.3. -/
theorem mckayWormald_descFactorial_ratio_le_shifted_power (A C m : ℕ)
    (hACm : C + m ≤ A) :
    (A.descFactorial m : ℝ) / ((A - C).descFactorial m : ℝ) ≤
      (1 + (C : ℝ) / (A - C - m + 1 : ℕ)) ^ m := by
  rw [Nat.descFactorial_eq_prod_range, Nat.descFactorial_eq_prod_range]
  simp only [Nat.cast_prod]
  rw [← Finset.prod_div_distrib]
  have hprod :
      (∏ i ∈ Finset.range m, ((A - i : ℕ) : ℝ) / (A - C - i : ℕ)) ≤
        ∏ _i ∈ Finset.range m,
          (1 + (C : ℝ) / (A - C - m + 1 : ℕ)) := by
    apply Finset.prod_le_prod₀
    · intro i hi
      positivity
    · intro i hi
      have him : i < m := Finset.mem_range.mp hi
      have hdenNat : 0 < A - C - i := by omega
      have hbaseNat : A - i = (A - C - i) + C := by omega
      have hminNat : A - C - m + 1 ≤ A - C - i := by omega
      have hdenR : (0 : ℝ) < (A - C - i : ℕ) := by
        exact_mod_cast hdenNat
      have hminR : (0 : ℝ) < (A - C - m + 1 : ℕ) := by
        exact_mod_cast (show 0 < A - C - m + 1 by omega)
      have horderR : ((A - C - m + 1 : ℕ) : ℝ) ≤
          (A - C - i : ℕ) := by
        exact_mod_cast hminNat
      have hfrac : (C : ℝ) / (A - C - i : ℕ) ≤
          (C : ℝ) / (A - C - m + 1 : ℕ) := by
        exact div_le_div_of_nonneg_left (by positivity) hminR horderR
      calc
        ((A - i : ℕ) : ℝ) / (A - C - i : ℕ) =
            1 + (C : ℝ) / (A - C - i : ℕ) := by
          rw [hbaseNat]
          push_cast
          rw [add_div, div_self (ne_of_gt hdenR)]
        _ ≤ 1 + (C : ℝ) / (A - C - m + 1 : ℕ) :=
          add_le_add_right hfrac 1
  simpa using hprod

/-- The canonical upper residual denominator incurs at most the terminal uniform collision loss
at each prescribed edge occurrence. -/
theorem mckayWormald_descFactorial_div_mixedUpperResidualProduct_le_shifted_power {n : ℕ}
    (L : MckayWormaldSupportGraph (Fin n))
    (k : Fin n → ℕ) (M : ℕ)
    (H J : MckayWormaldMultigraph (Fin n))
    (hcapacity : mckayWormaldMultigraphEdgeCount H +
        mckayWormaldLoopUpperCollisionScale L k +
          mckayWormaldMultigraphEdgeCount J ≤ M) :
    ((M - mckayWormaldMultigraphEdgeCount H).descFactorial
          (mckayWormaldMultigraphEdgeCount J) : ℝ) /
        (mckayWormaldMixedUpperResidualProduct L k M H []
          (mckayWormaldCanonicalEdgeList J) : ℝ) ≤
      (1 + (mckayWormaldLoopUpperCollisionScale L k : ℝ) /
        (M - mckayWormaldMultigraphEdgeCount H -
          mckayWormaldLoopUpperCollisionScale L k -
            mckayWormaldMultigraphEdgeCount J + 1 : ℕ)) ^
        mckayWormaldMultigraphEdgeCount J := by
  let A := M - mckayWormaldMultigraphEdgeCount H
  let C := mckayWormaldLoopUpperCollisionScale L k
  let m := mckayWormaldMultigraphEdgeCount J
  have hACm : C + m ≤ A := by
    dsimp [A, C, m]
    omega
  have hlowerNat :=
    mckayWormaldMixedUpperResidualProduct_canonical_ge_descFactorial L k M H J
  have hshiftPosNat : 0 < (A - C).descFactorial m :=
    Nat.descFactorial_pos.mpr (by omega)
  have hlowerR : ((A - C).descFactorial m : ℝ) ≤
      (mckayWormaldMixedUpperResidualProduct L k M H []
        (mckayWormaldCanonicalEdgeList J) : ℝ) := by
    exact_mod_cast hlowerNat
  have hquotient :
      (A.descFactorial m : ℝ) /
          (mckayWormaldMixedUpperResidualProduct L k M H []
            (mckayWormaldCanonicalEdgeList J) : ℝ) ≤
        (A.descFactorial m : ℝ) / ((A - C).descFactorial m : ℝ) := by
    exact div_le_div_of_nonneg_left (by positivity)
      (by exact_mod_cast hshiftPosNat) hlowerR
  exact hquotient.trans
    (mckayWormald_descFactorial_ratio_le_shifted_power A C m hACm)

/-- For `0 ≤ x` and `m x ≤ 1`, `(1 + x)^m - 1 ≤ 2 m x`. -/
theorem mckayWormald_one_add_pow_sub_one_le (x : ℝ) (m : ℕ)
    (hx : 0 ≤ x) (hsmall : (m : ℝ) * x ≤ 1) :
    (1 + x) ^ m - 1 ≤ 2 * (m : ℝ) * x := by
  have hbase : 1 + x ≤ Real.exp x := by
    simpa [add_comm] using Real.add_one_le_exp x
  have hpow : (1 + x) ^ m ≤ Real.exp x ^ m :=
    pow_le_pow_left₀ (by positivity) hbase m
  have hexp : Real.exp ((m : ℝ) * x) = Real.exp x ^ m :=
    Real.exp_natCast_mul m x
  have hmx0 : 0 ≤ (m : ℝ) * x := mul_nonneg (by positivity) hx
  have habsArg : |(m : ℝ) * x| ≤ 1 := by
    rw [abs_of_nonneg hmx0]
    exact hsmall
  have habs := Real.abs_exp_sub_one_le habsArg
  have hexpBound : Real.exp ((m : ℝ) * x) - 1 ≤
      2 * ((m : ℝ) * x) := by
    rw [abs_of_nonneg hmx0] at habs
    exact (le_abs_self _).trans habs
  rw [← hexp] at hpow
  nlinarith

/-- The canonical upper residual quotient has error linear in its accumulated shift. -/
theorem mckayWormald_descFactorial_div_mixedUpperResidualProduct_sub_one_le {n : ℕ}
    (L : MckayWormaldSupportGraph (Fin n))
    (k : Fin n → ℕ) (M : ℕ)
    (H J : MckayWormaldMultigraph (Fin n))
    (hcapacity : mckayWormaldMultigraphEdgeCount H +
        mckayWormaldLoopUpperCollisionScale L k +
          mckayWormaldMultigraphEdgeCount J ≤ M)
    (hsmall : (mckayWormaldMultigraphEdgeCount J : ℝ) *
        ((mckayWormaldLoopUpperCollisionScale L k : ℝ) /
          (M - mckayWormaldMultigraphEdgeCount H -
            mckayWormaldLoopUpperCollisionScale L k -
              mckayWormaldMultigraphEdgeCount J + 1 : ℕ)) ≤ 1) :
    ((M - mckayWormaldMultigraphEdgeCount H).descFactorial
          (mckayWormaldMultigraphEdgeCount J) : ℝ) /
        (mckayWormaldMixedUpperResidualProduct L k M H []
          (mckayWormaldCanonicalEdgeList J) : ℝ) - 1 ≤
      2 * (mckayWormaldMultigraphEdgeCount J : ℝ) *
        ((mckayWormaldLoopUpperCollisionScale L k : ℝ) /
          (M - mckayWormaldMultigraphEdgeCount H -
            mckayWormaldLoopUpperCollisionScale L k -
              mckayWormaldMultigraphEdgeCount J + 1 : ℕ)) := by
  let x : ℝ := (mckayWormaldLoopUpperCollisionScale L k : ℝ) /
    (M - mckayWormaldMultigraphEdgeCount H -
      mckayWormaldLoopUpperCollisionScale L k -
        mckayWormaldMultigraphEdgeCount J + 1 : ℕ)
  let m := mckayWormaldMultigraphEdgeCount J
  have hx : 0 ≤ x := by positivity
  have hratio :=
    mckayWormald_descFactorial_div_mixedUpperResidualProduct_le_shifted_power
      L k M H J hcapacity
  have hpower := mckayWormald_one_add_pow_sub_one_le x m hx
    (by simpa [x, m] using hsmall)
  dsimp [x, m] at hpower
  exact (sub_le_sub_right hratio 1).trans hpower

/-- If `2 (|H| + C + |J|) ≤ M` and `2 C |J| ≤ M`, where `C` is the loop collision scale, then the
canonical upper residual quotient exceeds `1` by at most `4 C |J| / M`. -/
theorem mckayWormald_descFactorial_div_mixedUpperResidualProduct_sub_one_le_div {n : ℕ}
    (L : MckayWormaldSupportGraph (Fin n))
    (k : Fin n → ℕ) (M : ℕ)
    (H J : MckayWormaldMultigraph (Fin n))
    (hM : 0 < M)
    (hmass : 2 * (mckayWormaldMultigraphEdgeCount H +
        mckayWormaldLoopUpperCollisionScale L k +
          mckayWormaldMultigraphEdgeCount J) ≤ M)
    (hproduct : 2 * mckayWormaldLoopUpperCollisionScale L k *
        mckayWormaldMultigraphEdgeCount J ≤ M) :
    ((M - mckayWormaldMultigraphEdgeCount H).descFactorial
          (mckayWormaldMultigraphEdgeCount J) : ℝ) /
        (mckayWormaldMixedUpperResidualProduct L k M H []
          (mckayWormaldCanonicalEdgeList J) : ℝ) - 1 ≤
      4 * ((mckayWormaldLoopUpperCollisionScale L k : ℝ) *
        (mckayWormaldMultigraphEdgeCount J : ℝ)) / M := by
  let h := mckayWormaldMultigraphEdgeCount H
  let C := mckayWormaldLoopUpperCollisionScale L k
  let m := mckayWormaldMultigraphEdgeCount J
  let d := M - h - C - m + 1
  have hcapacity : h + C + m ≤ M := by omega
  have hxBound : (C : ℝ) / d ≤ 2 * (C : ℝ) / M := by
    dsimp [d]
    have hdenNat : 0 < M - h - C - m + 1 := by omega
    have hdenScaleNat : M ≤ 2 * (M - h - C - m + 1) := by omega
    have hden : (0 : ℝ) < (M - h - C - m + 1 : ℕ) := by
      exact_mod_cast hdenNat
    have hMR : (0 : ℝ) < M := by
      exact_mod_cast hM
    rw [div_le_div_iff₀ hden hMR]
    have hdenScale : (M : ℝ) ≤ 2 * (M - h - C - m + 1 : ℕ) := by
      exact_mod_cast hdenScaleNat
    nlinarith [show (0 : ℝ) ≤ C by positivity]
  have hproductR : 2 * (C : ℝ) * (m : ℝ) ≤ M := by
    exact_mod_cast hproduct
  have hsmall : (m : ℝ) * ((C : ℝ) / d) ≤ 1 := by
    have hm0 : (0 : ℝ) ≤ m := by positivity
    have hmul := mul_le_mul_of_nonneg_left hxBound hm0
    have hMpos : (0 : ℝ) < M := by
      exact_mod_cast hM
    calc
      (m : ℝ) * ((C : ℝ) / d) ≤ (m : ℝ) * (2 * (C : ℝ) / M) := hmul
      _ = (2 * (C : ℝ) * (m : ℝ)) / M := by ring
      _ ≤ 1 := (div_le_one hMpos).mpr hproductR
  have hfinite :=
    mckayWormald_descFactorial_div_mixedUpperResidualProduct_sub_one_le
      L k M H J (by simpa [h, C, m] using hcapacity)
        (by simpa [h, C, m, d] using hsmall)
  calc
    _ ≤ 2 * (m : ℝ) * ((C : ℝ) / d) := by
      simpa [h, C, m, d] using hfinite
    _ ≤ 2 * (m : ℝ) * (2 * (C : ℝ) / M) := by
      exact mul_le_mul_of_nonneg_left hxBound (by positivity)
    _ = 4 * ((C : ℝ) * (m : ℝ)) / M := by ring

/-! ## Theorem 3.6: normalized lower factors -/
/-- Normalizes the shifted denominator and the correction power in Theorem 3.6 together: for
`m < A` and `x ≤ 1`, `1 - m x ≤ (A^{(m)} / (A - 1)^{(m)}) · (1 - x)^m`, where `A^{(m)}` is the
falling factorial. -/
theorem mckayWormald_lowerNormalizedFactor_ge_linear (A m : ℕ) (x : ℝ)
    (hm : m < A) (hx : x ≤ 1) :
    1 - (m : ℝ) * x ≤
      ((A.descFactorial m : ℝ) / ((A - 1).descFactorial m : ℝ)) *
        (1 - x) ^ m := by
  have hd : (0 : ℝ) < ((A - 1).descFactorial m : ℝ) := by
    exact_mod_cast (Nat.descFactorial_pos.mpr (show m ≤ A - 1 by omega))
  have hmono : ((A - 1).descFactorial m : ℝ) ≤ (A.descFactorial m : ℝ) := by
    exact_mod_cast (Nat.descFactorial_le m (Nat.sub_le A 1))
  have hr : (1 : ℝ) ≤ (A.descFactorial m : ℝ) /
      ((A - 1).descFactorial m : ℝ) := (one_le_div hd).mpr hmono
  have hb := one_add_mul_le_pow (a := -x) (by linarith : (-2 : ℝ) ≤ -x) m
  have hbern : 1 - (m : ℝ) * x ≤ (1 - x) ^ m := by
    simpa [sub_eq_add_neg] using hb
  calc
    1 - (m : ℝ) * x ≤ (1 - x) ^ m := hbern
    _ ≤ _ := le_mul_of_one_le_left (pow_nonneg (by linarith) _) hr

/-- The Theorem 3.6 normalized lower factor at its final inverse-pair-count error scale. -/
theorem mckayWormald_lowerNormalizedFactor_ge_one_sub_div
    (M h m D D' : ℕ) (hM : 0 < M)
    (hmass : 2 * (h + m + D') ≤ M) (hD : D ≤ M) :
    1 - (D : ℝ) * (m : ℝ) / M ≤
      (((M - h).descFactorial m : ℝ) /
        ((M - h - 1).descFactorial m : ℝ)) *
      (1 - (D : ℝ) / (2 * (M - h - m - D' : ℕ))) ^ m := by
  have hdNat : 0 < M - h - m - D' := by omega
  have hscaleNat : M ≤ 2 * (M - h - m - D') := by omega
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM
  have hscale : (M : ℝ) ≤ 2 * (M - h - m - D' : ℕ) := by
    exact_mod_cast hscaleNat
  have hratio : (D : ℝ) / (2 * (M - h - m - D' : ℕ)) ≤ (D : ℝ) / M :=
    div_le_div_of_nonneg_left (by positivity) hMr hscale
  have hDr : (D : ℝ) ≤ M := by exact_mod_cast hD
  have hx : (D : ℝ) / (2 * (M - h - m - D' : ℕ)) ≤ 1 :=
    hratio.trans ((div_le_one hMr).mpr hDr)
  have hlinear := mckayWormald_lowerNormalizedFactor_ge_linear
    (M - h) m ((D : ℝ) / (2 * (M - h - m - D' : ℕ))) (by omega) hx
  have hmul := mul_le_mul_of_nonneg_left hratio (show (0 : ℝ) ≤ m by positivity)
  have hloss : (m : ℝ) * ((D : ℝ) / (2 * (M - h - m - D' : ℕ))) ≤
      (D : ℝ) * (m : ℝ) / M := by
    calc
      _ ≤ (m : ℝ) * ((D : ℝ) / M) := hmul
      _ = _ := by ring
  exact (sub_le_sub_left hloss 1).trans hlinear

/-- Theorem 3.6's normalized lower factor in the eventual small-degree regime. -/
theorem mckayWormald_eventually_lowerNormalizedFactor_ge_one_sub_div
    {ι : Type*} (l : Filter ι) (n : ι → ℕ)
    (k : ∀ i, Fin (n i) → ℕ)
    (L : ∀ i, MckayWormaldSupportGraph (Fin (n i)))
    (H J : ∀ i, MckayWormaldMultigraph (Fin (n i)))
    (hM : Tendsto (fun i => ((∑ v : Fin (n i), k i v) : ℝ)) l atTop)
    (hHsmall : (fun i => (mckayWormaldMultigraphEdgeCount (H i) : ℝ)) =o[l]
      (fun i => ((∑ v : Fin (n i), k i v) : ℝ)))
    (hJsmall : (fun i =>
      (mckayWormaldDegreeMaximum (k i) : ℝ) *
        ((mckayWormaldDegreeMaximum (k i) : ℝ) +
          (mckayWormaldSupportDegreeMaximum (L i) : ℝ)) *
        (mckayWormaldMultigraphEdgeCount (J i) : ℝ)) =o[l]
      (fun i => ((∑ v : Fin (n i), k i v) : ℝ)))
    (hbranch : ∀ᶠ i in l,
      1 ≤ mckayWormaldDegreeMaximum (k i) *
        (mckayWormaldDegreeMaximum (k i) +
          mckayWormaldSupportDegreeMaximum (L i) - 3) ∧
      1 ≤ mckayWormaldMultigraphEdgeCount (J i))
    (hnonempty : ∀ᶠ i in l,
      0 < Fintype.card (mckayWormaldGraphClass (L i) (H i) (k i))) :
    ∀ᶠ i in l,
      let M := (∑ v : Fin (n i), k i v) / 2
      let h := mckayWormaldMultigraphEdgeCount (H i)
      let m := mckayWormaldMultigraphEdgeCount (J i)
      let D := mckayWormaldCloseSwitchingDelta (L i) (k i)
      let D' := mckayWormaldCloseSwitchingDeltaPrime (L i) (k i)
      1 - (D : ℝ) * (m : ℝ) / M ≤
        (((M - h).descFactorial m : ℝ) /
          ((M - h - 1).descFactorial m : ℝ)) *
        (1 - (D : ℝ) / (2 * (M - h - m - D' : ℕ))) ^ m := by
  have hsmall := mckayWormald_eventually_upperResidual_smallness
    l n k L H J hM hHsmall hJsmall hbranch hnonempty
  filter_upwards [hsmall, hbranch] with i hi hb
  dsimp only
  have hg : 1 ≤ mckayWormaldDegreeMaximum (k i) := by
    by_contra hn
    have hz : mckayWormaldDegreeMaximum (k i) = 0 := by omega
    simp [hz] at hb
  have hprime : mckayWormaldCloseSwitchingDeltaPrime (L i) (k i) ≤
      mckayWormaldLoopUpperCollisionScale (L i) (k i) := by
    unfold mckayWormaldCloseSwitchingDeltaPrime mckayWormaldLoopUpperCollisionScale
    have hsub : mckayWormaldDegreeMaximum (k i) +
        mckayWormaldSupportDegreeMaximum (L i) - 1 ≤
        mckayWormaldDegreeMaximum (k i) +
          mckayWormaldSupportDegreeMaximum (L i) := Nat.sub_le _ _
    have hm := Nat.mul_le_mul_left (mckayWormaldDegreeMaximum (k i)) hsub
    nlinarith
  have hdelta := mckayWormaldCloseSwitchingDelta_le_loopUpperCollisionScale (L i) (k i)
  apply mckayWormald_lowerNormalizedFactor_ge_one_sub_div
  · exact hi.1
  · omega
  · omega

/-- A positive non-loop lower switching factor forces existence of the next graph class. -/
theorem mckayWormaldGraphClass_add_singleEdge_card_pos_of_residual
    {n : ℕ} {L : MckayWormaldSupportGraph (Fin n)}
    {H : MckayWormaldMultigraph (Fin n)} {k : Fin n → ℕ}
    {i j : Fin n} (hij : i < j)
    (hHsupport : mckayWormaldMultigraphSupportedBy H L)
    (hKsupport : mckayWormaldMultigraphSupportedBy
      (mckayWormaldMultigraphAdd H (closeSwitchingSingleEdge i j)) L)
    (M : ℕ) (hport : Fintype.card (mckayWormaldPort k) = 2 * M)
    (hg : 1 ≤ mckayWormaldDegreeMaximum k)
    (hden : mckayWormaldMultigraphEdgeCount H +
      mckayWormaldCloseSwitchingDeltaPrime L k < M)
    (hcorrection : mckayWormaldCloseSwitchingDelta L k <
      2 * (M - mckayWormaldMultigraphEdgeCount H -
        mckayWormaldCloseSwitchingDeltaPrime L k))
    (hi : mckayWormaldMultigraphDegree H i < k i)
    (hj : mckayWormaldMultigraphDegree H j < k j)
    (hcard : 0 < Fintype.card (mckayWormaldGraphClass L H k)) :
    0 < Fintype.card (mckayWormaldGraphClass L
      (mckayWormaldMultigraphAdd H (closeSwitchingSingleEdge i j)) k) := by
  have hratio := mckayWormaldGraphClass_add_singleEdge_normalized_ratio_ge_lemma35
    hij hHsupport hKsupport M hport hg hden hcard
  have hprime : 1 ≤ mckayWormaldCloseSwitchingDeltaPrime L k := by
    unfold mckayWormaldCloseSwitchingDeltaPrime
    omega
  have hremaining : 0 < M - mckayWormaldMultigraphEdgeCount H - 1 := by omega
  have hterminal : (0 : ℝ) < 2 * (M - mckayWormaldMultigraphEdgeCount H -
      mckayWormaldCloseSwitchingDeltaPrime L k : ℕ) := by
    exact_mod_cast (show 0 < 2 * (M - mckayWormaldMultigraphEdgeCount H -
      mckayWormaldCloseSwitchingDeltaPrime L k) by omega)
  have hcorrR : (mckayWormaldCloseSwitchingDelta L k : ℝ) <
      2 * (M - mckayWormaldMultigraphEdgeCount H -
        mckayWormaldCloseSwitchingDeltaPrime L k : ℕ) := by exact_mod_cast hcorrection
  have hcorrPos : (0 : ℝ) < 1 - (mckayWormaldCloseSwitchingDelta L k : ℝ) /
      (2 * (M - mckayWormaldMultigraphEdgeCount H -
        mckayWormaldCloseSwitchingDeltaPrime L k : ℕ)) :=
    sub_pos.mpr ((div_lt_one hterminal).mpr hcorrR)
  have hiPos : 0 < k i - mckayWormaldMultigraphDegree H i := Nat.sub_pos_of_lt hi
  have hjPos : 0 < k j - mckayWormaldMultigraphDegree H j := Nat.sub_pos_of_lt hj
  have hpos := lt_of_lt_of_le (by positivity) hratio
  have hsource : (0 : ℝ) < (Fintype.card (mckayWormaldGraphClass L H k) : ℝ) := by
    exact_mod_cast hcard
  have htarget := (div_pos_iff_of_pos_right hsource).mp hpos
  exact_mod_cast htarget

/-- Two residual ports and a positive loop switching factor force the next class to exist. -/
theorem mckayWormaldGraphClass_add_singleLoop_card_pos_of_residual
    {n : ℕ} {L : MckayWormaldSupportGraph (Fin n)}
    {H : MckayWormaldMultigraph (Fin n)} {k : Fin n → ℕ}
    {i : Fin n}
    (hHsupport : mckayWormaldMultigraphSupportedBy H L)
    (hKsupport : mckayWormaldMultigraphSupportedBy
      (mckayWormaldMultigraphAdd H (closeSwitchingSingleEdge i i)) L)
    (M : ℕ) (hport : Fintype.card (mckayWormaldPort k) = 2 * M)
    (hg : 1 ≤ mckayWormaldDegreeMaximum k)
    (hden : mckayWormaldMultigraphEdgeCount H +
      mckayWormaldCloseSwitchingDeltaPrime L k < M)
    (hcorrection : mckayWormaldCloseSwitchingDelta L k <
      2 * (M - mckayWormaldMultigraphEdgeCount H -
        mckayWormaldCloseSwitchingDeltaPrime L k))
    (hi : 2 ≤ k i - mckayWormaldMultigraphDegree H i)
    (hcard : 0 < Fintype.card (mckayWormaldGraphClass L H k)) :
    0 < Fintype.card (mckayWormaldGraphClass L
      (mckayWormaldMultigraphAdd H (closeSwitchingSingleEdge i i)) k) := by
  have hratio := mckayWormaldGraphClass_add_singleLoop_normalized_ratio_ge_lemma35
    hHsupport hKsupport M hport hg hden hcard
  have hprime : 1 ≤ mckayWormaldCloseSwitchingDeltaPrime L k := by
    unfold mckayWormaldCloseSwitchingDeltaPrime
    omega
  have hremaining : 0 < M - mckayWormaldMultigraphEdgeCount H - 1 := by omega
  have hterminal : (0 : ℝ) < 2 * (M - mckayWormaldMultigraphEdgeCount H -
      mckayWormaldCloseSwitchingDeltaPrime L k : ℕ) := by
    exact_mod_cast (show 0 < 2 * (M - mckayWormaldMultigraphEdgeCount H -
      mckayWormaldCloseSwitchingDeltaPrime L k) by omega)
  have hcorrR : (mckayWormaldCloseSwitchingDelta L k : ℝ) <
      2 * (M - mckayWormaldMultigraphEdgeCount H -
        mckayWormaldCloseSwitchingDeltaPrime L k : ℕ) := by exact_mod_cast hcorrection
  have hcorrPos : (0 : ℝ) < 1 - (mckayWormaldCloseSwitchingDelta L k : ℝ) /
      (2 * (M - mckayWormaldMultigraphEdgeCount H -
        mckayWormaldCloseSwitchingDeltaPrime L k : ℕ)) :=
    sub_pos.mpr ((div_lt_one hterminal).mpr hcorrR)
  have hiPos : 0 < Nat.choose (k i - mckayWormaldMultigraphDegree H i) 2 :=
    Nat.choose_pos hi
  have hpos := lt_of_lt_of_le (by positivity) hratio
  have hsource : (0 : ℝ) < (Fintype.card (mckayWormaldGraphClass L H k) : ℝ) := by
    exact_mod_cast hcard
  have htarget := (div_pos_iff_of_pos_right hsource).mp hpos
  exact_mod_cast htarget

/-- Full prescribed capacity reserves enough ports for the next canonical occurrence. -/
theorem mckayWormaldCanonicalPrefix_next_incidence_le_residual
    {n : ℕ} (H J : MckayWormaldMultigraph (Fin n)) (k : Fin n → ℕ)
    (l : List (mckayWormaldPrescribedEdge n)) (e : mckayWormaldPrescribedEdge n)
    (hp : l ++ [e] <+: mckayWormaldCanonicalEdgeList J)
    (hcapacity : ∀ v, mckayWormaldMultigraphDegree H v +
      mckayWormaldMultigraphDegree J v ≤ k v) (v : Fin n) :
    mckayWormaldPrescribedEdgeIncidence e v ≤
      k v - mckayWormaldMultigraphDegree (mckayWormaldEdgeFold H l) v := by
  have happ : ∀ a b : List (mckayWormaldPrescribedEdge n),
      mckayWormaldEdgeListIncidence v (a ++ b) =
        mckayWormaldEdgeListIncidence v a + mckayWormaldEdgeListIncidence v b := by
    intro a b
    induction a with
    | nil => simp [mckayWormaldEdgeListIncidence]
    | cons x xs ih => simp [mckayWormaldEdgeListIncidence, ih, Nat.add_assoc]
  obtain ⟨tail, htail⟩ := hp
  have hdegree := mckayWormaldCanonicalEdgeList_incidence_degree J v
  rw [← htail, happ, happ] at hdegree
  simp only [mckayWormaldEdgeListIncidence, Nat.add_zero] at hdegree
  rw [mckayWormaldEdgeFold_degree]
  have hc := hcapacity v
  omega

/-- Construct nonempty canonical prefix classes by the positive switching lower bounds. -/
theorem mckayWormaldGraphClass_canonicalPrefix_card_pos
    {n : ℕ} (L : MckayWormaldSupportGraph (Fin n))
    (H J : MckayWormaldMultigraph (Fin n)) (k : Fin n → ℕ) (M : ℕ)
    (hport : Fintype.card (mckayWormaldPort k) = 2 * M)
    (hg : 1 ≤ mckayWormaldDegreeMaximum k)
    (hcapacity : ∀ v, mckayWormaldMultigraphDegree H v +
      mckayWormaldMultigraphDegree J v ≤ k v)
    (hfullSupport : mckayWormaldMultigraphSupportedBy
      (mckayWormaldMultigraphAdd H J) L)
    (hendpointBound : mckayWormaldMultigraphEdgeCount H +
      mckayWormaldMultigraphEdgeCount J +
      mckayWormaldCloseSwitchingDeltaPrime L k < M)
    (hendpointCorrection : mckayWormaldCloseSwitchingDelta L k <
      2 * (M - mckayWormaldMultigraphEdgeCount H -
        mckayWormaldMultigraphEdgeCount J -
        mckayWormaldCloseSwitchingDeltaPrime L k))
    (hcard : 0 < Fintype.card (mckayWormaldGraphClass L H k)) :
    ∀ l, l <+: mckayWormaldCanonicalEdgeList J →
      0 < Fintype.card (mckayWormaldGraphClass L (mckayWormaldEdgeFold H l) k) := by
  have hsupport (l : List (mckayWormaldPrescribedEdge n))
      (hp : l <+: mckayWormaldCanonicalEdgeList J) :
      mckayWormaldMultigraphSupportedBy (mckayWormaldEdgeFold H l) L := by
    intro u v huv
    apply hfullSupport
    have hmono (a : ℕ) (t : List (mckayWormaldPrescribedEdge n)) :
        a ≤ List.foldl (fun x e => x +
          (mckayWormaldPrescribedEdgeMultigraph e).multiplicity u v) a t := by
      induction t generalizing a with
      | nil => exact le_rfl
      | cons e t ih =>
        exact le_trans (Nat.le_add_right _ _) (ih _)
    obtain ⟨t, ht⟩ := hp
    have hfull := congrArg (fun G : MckayWormaldMultigraph (Fin n) =>
        G.multiplicity u v) (mckayWormaldEdgeFold_canonical_eq_add H J)
    rw [← ht, mckayWormaldEdgeFold_multiplicity, List.foldl_append] at hfull
    have hle := hmono
      (List.foldl (fun x e => x +
        (mckayWormaldPrescribedEdgeMultigraph e).multiplicity u v)
        (H.multiplicity u v) l) t
    rw [hfull] at hle
    rw [mckayWormaldEdgeFold_multiplicity] at huv
    omega
  have hprefixCount (l : List (mckayWormaldPrescribedEdge n))
      (hp : l <+: mckayWormaldCanonicalEdgeList J) :
      mckayWormaldMultigraphEdgeCount (mckayWormaldEdgeFold H l) ≤
        mckayWormaldMultigraphEdgeCount H + mckayWormaldMultigraphEdgeCount J := by
    have hlen := hp.length_le
    rw [mckayWormaldCanonicalEdgeList_length] at hlen
    rw [mckayWormaldEdgeFold_edgeCount]
    omega
  have hbound (l : List (mckayWormaldPrescribedEdge n))
      (hp : l <+: mckayWormaldCanonicalEdgeList J) :
      mckayWormaldMultigraphEdgeCount (mckayWormaldEdgeFold H l) +
        mckayWormaldCloseSwitchingDeltaPrime L k < M := by
    have := hprefixCount l hp
    omega
  have hcorrection (l : List (mckayWormaldPrescribedEdge n))
      (hp : l <+: mckayWormaldCanonicalEdgeList J) :
      mckayWormaldCloseSwitchingDelta L k <
        2 * (M - mckayWormaldMultigraphEdgeCount (mckayWormaldEdgeFold H l) -
          mckayWormaldCloseSwitchingDeltaPrime L k) := by
    have := hprefixCount l hp
    omega
  intro l
  induction l using List.reverseRecOn with
  | nil =>
      intro hp
      exact hcard
  | append_singleton l e ih =>
      intro hp
      have hl := (List.prefix_append l [e]).trans hp
      have hsource := ih hl
      have hnext := hsupport (l ++ [e]) hp
      rw [mckayWormaldEdgeFold_append_singleton] at hnext ⊢
      have hports := mckayWormaldCanonicalPrefix_next_incidence_le_residual
        H J k l e hp hcapacity
      cases e with
      | inl i =>
          have hi := hports i
          simp [mckayWormaldPrescribedEdgeIncidence] at hi
          exact mckayWormaldGraphClass_add_singleLoop_card_pos_of_residual
            (hsupport l hl) hnext M hport hg (hbound l hl) (hcorrection l hl) hi hsource
      | inr e =>
          have hi := hports e.1.1
          have hj := hports e.1.2
          have hne : e.1.2 ≠ e.1.1 := ne_of_gt e.2
          simp [mckayWormaldPrescribedEdgeIncidence] at hi
          simp [mckayWormaldPrescribedEdgeIncidence, hne] at hj
          exact mckayWormaldGraphClass_add_singleEdge_card_pos_of_residual
            e.2 (hsupport l hl) hnext M hport hg (hbound l hl) (hcorrection l hl)
            (by omega) (by omega) hsource

theorem mckayWormaldMixedEdgeUpperChainFactor_eq_regrouped {n : ℕ}
    (L : MckayWormaldSupportGraph (Fin n))
    (k : Fin n → ℕ) (M : ℕ)
    (H : MckayWormaldMultigraph (Fin n))
    (pre es : List (mckayWormaldPrescribedEdge n)) :
    mckayWormaldMixedEdgeUpperChainFactor L k M
        (fun l => mckayWormaldEdgeFold H (pre ++ l)) es =
      (mckayWormaldResidualFactorProduct k H pre es : ℝ) /
        (((2 : ℝ) ^ es.length) *
          (mckayWormaldMultiplicityFactorProduct H pre es : ℝ) *
          (mckayWormaldMixedUpperResidualProduct L k M H pre es : ℝ)) := by
  induction es generalizing pre with
  | nil =>
      simp [mckayWormaldMixedEdgeUpperChainFactor,
        mckayWormaldResidualFactorProduct,
        mckayWormaldMultiplicityFactorProduct,
        mckayWormaldMixedUpperResidualProduct]
  | cons e es ih =>
      have htail :
          mckayWormaldMixedEdgeUpperChainFactor L k M
              (fun l => mckayWormaldEdgeFold H ((pre ++ [e]) ++ l)) es =
            (mckayWormaldResidualFactorProduct k H (pre ++ [e]) es : ℝ) /
              (((2 : ℝ) ^ es.length) *
                (mckayWormaldMultiplicityFactorProduct H (pre ++ [e]) es : ℝ) *
                (mckayWormaldMixedUpperResidualProduct L k M H
                  (pre ++ [e]) es : ℝ)) := by
        exact ih (pre := pre ++ [e])
      have htail' :
          mckayWormaldMixedEdgeUpperChainFactor L k M
              (fun l => mckayWormaldEdgeFold H (pre ++ e :: l)) es =
            (mckayWormaldResidualFactorProduct k H (pre ++ [e]) es : ℝ) /
              (((2 : ℝ) ^ es.length) *
                (mckayWormaldMultiplicityFactorProduct H (pre ++ [e]) es : ℝ) *
                (mckayWormaldMixedUpperResidualProduct L k M H
                  (pre ++ [e]) es : ℝ)) := by
        convert htail using 1
        simp [List.append_assoc]
      rw [mckayWormaldMixedEdgeUpperChainFactor]
      have hfactor :
          mckayWormaldMixedEdgeUpperRatioFactor L k M
              (fun l => mckayWormaldEdgeFold H (pre ++ l)) [] e =
            (mckayWormaldResidualFactorProduct k H pre [e] : ℝ) /
              ((2 : ℝ) *
                ((mckayWormaldPrescribedEdgeCellMultiplicity
                  (mckayWormaldEdgeFold H pre) e + 1 : ℕ) : ℝ) *
                (mckayWormaldMixedUpperResidualProduct L k M H pre [e] : ℝ)) := by
        cases e with
        | inl i =>
            unfold mckayWormaldMixedEdgeUpperRatioFactor
            unfold mckayWormaldLoopEdgeUpperRatioFactor
            simp only [mckayWormaldResidualFactorProduct,
              mckayWormaldMixedUpperResidualProduct,
              mckayWormaldPrescribedEdgeCellMultiplicity,
              mckayWormaldPrescribedEdgeCellEndpoints, List.append_nil,
              mul_one]
            rw [← mckayWormaldChooseTwo_mul_two]
            by_cases hres :
                M - mckayWormaldMultigraphEdgeCount
                    (mckayWormaldEdgeFold H pre) -
                  mckayWormaldLoopUpperCollisionScale L k = 0
            · simp [hres]
            · have hresR :
                  (((M - mckayWormaldMultigraphEdgeCount
                      (mckayWormaldEdgeFold H pre) -
                    mckayWormaldLoopUpperCollisionScale L k : ℕ) : ℝ)) ≠ 0 := by
                exact_mod_cast hres
              have hmultR :
                  (((mckayWormaldEdgeFold H pre).multiplicity i i + 1 : ℕ) : ℝ) ≠ 0 := by
                positivity
              field_simp [hresR, hmultR]
              push_cast
              ring
        | inr q =>
            simp [mckayWormaldMixedEdgeUpperRatioFactor,
              mckayWormaldResidualFactorProduct,
              mckayWormaldMixedUpperResidualProduct,
              mckayWormaldPrescribedEdgeCellMultiplicity,
              mckayWormaldPrescribedEdgeCellEndpoints]
            ring
      rw [hfactor, htail', div_mul_div_comm]
      have hnum :
          (mckayWormaldResidualFactorProduct k H pre [e] : ℝ) *
              (mckayWormaldResidualFactorProduct k H (pre ++ [e]) es : ℝ) =
            (mckayWormaldResidualFactorProduct k H pre (e :: es) : ℝ) := by
        cases e <;> simp [mckayWormaldResidualFactorProduct]
      have hden :
          ((2 : ℝ) *
              ((mckayWormaldPrescribedEdgeCellMultiplicity
                (mckayWormaldEdgeFold H pre) e + 1 : ℕ) : ℝ) *
              (mckayWormaldMixedUpperResidualProduct L k M H pre [e] : ℝ)) *
            (((2 : ℝ) ^ es.length) *
              (mckayWormaldMultiplicityFactorProduct H (pre ++ [e]) es : ℝ) *
              (mckayWormaldMixedUpperResidualProduct L k M H
                (pre ++ [e]) es : ℝ)) =
          ((2 : ℝ) ^ (e :: es).length) *
            (mckayWormaldMultiplicityFactorProduct H pre (e :: es) : ℝ) *
            (mckayWormaldMixedUpperResidualProduct L k M H pre (e :: es) : ℝ) := by
        rw [List.length_cons, pow_succ]
        cases e <;>
          simp [mckayWormaldMultiplicityFactorProduct,
            mckayWormaldMixedUpperResidualProduct] <;>
          ring
      rw [hnum, hden]

/-- The product of the prefix-dependent correction factors in Theorem 3.6. -/
def mckayWormaldMixedCorrectionProduct {n : ℕ}
    (L : MckayWormaldSupportGraph (Fin n))
    (k : Fin n → ℕ) (M : ℕ)
    (H : MckayWormaldMultigraph (Fin n))
    (pre : List (mckayWormaldPrescribedEdge n)) :
    List (mckayWormaldPrescribedEdge n) → ℝ
  | [] => 1
  | e :: es =>
      (1 - (mckayWormaldCloseSwitchingDelta L k : ℝ) /
        (2 * ((M - mckayWormaldMultigraphEdgeCount
          (mckayWormaldEdgeFold H pre) -
          mckayWormaldCloseSwitchingDeltaPrime L k : ℕ) : ℝ))) *
        mckayWormaldMixedCorrectionProduct L k M H (pre ++ [e]) es

/-- The mixed lower chain factor is exactly the product of its residual-degree numerator, the
correction product, and three denominator factors.  The profile is indexed by `pre ++ l`, so the
statement keeps the ordered prefix rather than a pointwise bound. -/
theorem mckayWormaldMixedEdgeLowerChainFactor_eq_regrouped {n : ℕ}
    (L : MckayWormaldSupportGraph (Fin n))
    (k : Fin n → ℕ) (M : ℕ)
    (H : MckayWormaldMultigraph (Fin n))
    (pre es : List (mckayWormaldPrescribedEdge n)) :
    mckayWormaldMixedEdgeLowerChainFactor L k M
        (fun l => mckayWormaldEdgeFold H (pre ++ l)) es =
      ((mckayWormaldResidualFactorProduct k H pre es : ℝ) *
          mckayWormaldMixedCorrectionProduct L k M H pre es) /
        (((2 : ℝ) ^ es.length) *
          (mckayWormaldMultiplicityFactorProduct H pre es : ℝ) *
          (mckayWormaldResidualEdgeCountProduct M H pre es)) := by
  induction es generalizing pre with
  | nil =>
      simp [mckayWormaldMixedEdgeLowerChainFactor,
        mckayWormaldResidualFactorProduct,
        mckayWormaldMultiplicityFactorProduct,
        mckayWormaldResidualEdgeCountProduct,
        mckayWormaldMixedCorrectionProduct]
  | cons e es ih =>
      have htail :
          mckayWormaldMixedEdgeLowerChainFactor L k M
              (fun l => mckayWormaldEdgeFold H ((pre ++ [e]) ++ l)) es =
            ((mckayWormaldResidualFactorProduct k H (pre ++ [e]) es : ℝ) *
              mckayWormaldMixedCorrectionProduct L k M H (pre ++ [e]) es) /
              (((2 : ℝ) ^ es.length) *
                (mckayWormaldMultiplicityFactorProduct H (pre ++ [e]) es : ℝ) *
                (mckayWormaldResidualEdgeCountProduct M H (pre ++ [e]) es)) := by
        exact ih (pre := pre ++ [e])
      have htail' :
          mckayWormaldMixedEdgeLowerChainFactor L k M
              (fun l => mckayWormaldEdgeFold H (pre ++ e :: l)) es =
            ((mckayWormaldResidualFactorProduct k H (pre ++ [e]) es : ℝ) *
              mckayWormaldMixedCorrectionProduct L k M H (pre ++ [e]) es) /
              (((2 : ℝ) ^ es.length) *
                (mckayWormaldMultiplicityFactorProduct H (pre ++ [e]) es : ℝ) *
                (mckayWormaldResidualEdgeCountProduct M H (pre ++ [e]) es)) := by
        convert htail using 1
        simp [List.append_assoc]
      rw [mckayWormaldMixedEdgeLowerChainFactor]
      have hfactor :
          mckayWormaldMixedEdgeLowerRatioFactor L k M
              (fun l => mckayWormaldEdgeFold H (pre ++ l)) [] e =
            (((mckayWormaldResidualFactorProduct k H pre [e] : ℕ) : ℝ) *
              (1 - (mckayWormaldCloseSwitchingDelta L k : ℝ) /
                (2 * ((M - mckayWormaldMultigraphEdgeCount
                  (mckayWormaldEdgeFold H pre) -
                  mckayWormaldCloseSwitchingDeltaPrime L k : ℕ) : ℝ)))) /
              ((2 : ℝ) *
                ((mckayWormaldPrescribedEdgeCellMultiplicity
                  (mckayWormaldEdgeFold H pre) e + 1 : ℕ) : ℝ) *
                ((mckayWormaldResidualEdgeCountProduct M H pre [e] : ℕ) : ℝ)) := by
        cases e with
        | inl i =>
            simp [mckayWormaldMixedEdgeLowerRatioFactor,
              mckayWormaldResidualFactorProduct,
              mckayWormaldResidualEdgeCountProduct,
              mckayWormaldPrescribedEdgeCellMultiplicity,
              mckayWormaldPrescribedEdgeCellEndpoints]
        | inr q =>
            simp [mckayWormaldMixedEdgeLowerRatioFactor,
              mckayWormaldResidualFactorProduct,
              mckayWormaldResidualEdgeCountProduct,
              mckayWormaldPrescribedEdgeCellMultiplicity,
              mckayWormaldPrescribedEdgeCellEndpoints]
      rw [hfactor, htail']
      rw [div_mul_div_comm]
      have hnum :
          (((mckayWormaldResidualFactorProduct k H pre [e] : ℕ) : ℝ) *
              (1 - (mckayWormaldCloseSwitchingDelta L k : ℝ) /
                (2 * ((M - mckayWormaldMultigraphEdgeCount
                  (mckayWormaldEdgeFold H pre) -
                  mckayWormaldCloseSwitchingDeltaPrime L k : ℕ) : ℝ)))) *
              (((mckayWormaldResidualFactorProduct k H (pre ++ [e]) es : ℕ) : ℝ) *
              mckayWormaldMixedCorrectionProduct L k M H (pre ++ [e]) es) =
            ((mckayWormaldResidualFactorProduct k H pre (e :: es) : ℕ) : ℝ) *
              mckayWormaldMixedCorrectionProduct L k M H pre (e :: es) := by
        cases e <;>
          simp [mckayWormaldResidualFactorProduct,
            mckayWormaldMixedCorrectionProduct] <;>
          ring
      have hden :
          ((2 : ℝ) *
              ((mckayWormaldPrescribedEdgeCellMultiplicity
                (mckayWormaldEdgeFold H pre) e + 1 : ℕ) : ℝ) *
              ((mckayWormaldResidualEdgeCountProduct M H pre [e] : ℕ) : ℝ)) *
            (((2 : ℝ) ^ es.length) *
              (mckayWormaldMultiplicityFactorProduct H (pre ++ [e]) es : ℝ) *
              (mckayWormaldResidualEdgeCountProduct M H (pre ++ [e]) es : ℝ)) =
          ((2 : ℝ) ^ (e :: es).length) *
            (mckayWormaldMultiplicityFactorProduct H pre (e :: es) : ℝ) *
            (mckayWormaldResidualEdgeCountProduct M H pre (e :: es) : ℝ) := by
        simp [mckayWormaldMultiplicityFactorProduct,
          mckayWormaldResidualEdgeCountProduct, List.length_cons]
        ring
      rw [hnum, hden]

/-- The prefix correction product is bounded below by the terminal correction of Theorem 3.6.
The range and correction hypotheses are stated relative to each prefix, as in the mixed
graph-class iteration theorem. -/
theorem mckayWormaldMixedCorrectionProduct_ge_terminal {n : ℕ}
    (L : MckayWormaldSupportGraph (Fin n))
    (k : Fin n → ℕ) (M : ℕ)
    (H : MckayWormaldMultigraph (Fin n))
    (pre es : List (mckayWormaldPrescribedEdge n))
    (hbound : ∀ l : List (mckayWormaldPrescribedEdge n), l <+: es →
      mckayWormaldMultigraphEdgeCount
          (mckayWormaldEdgeFold H (pre ++ l)) +
          mckayWormaldCloseSwitchingDeltaPrime L k < M)
    (hcorrection : ∀ l : List (mckayWormaldPrescribedEdge n), l <+: es →
      mckayWormaldCloseSwitchingDelta L k ≤
        2 * (M - mckayWormaldMultigraphEdgeCount
          (mckayWormaldEdgeFold H (pre ++ l)) -
          mckayWormaldCloseSwitchingDeltaPrime L k)) :
    mckayWormaldMixedCorrectionProduct L k M H pre es ≥
      (1 - (mckayWormaldCloseSwitchingDelta L k : ℝ) /
        (2 * ((M - mckayWormaldMultigraphEdgeCount
          (mckayWormaldEdgeFold H (pre ++ es)) -
          mckayWormaldCloseSwitchingDeltaPrime L k : ℕ) : ℝ))) ^ es.length := by
  induction es generalizing pre with
  | nil =>
      simp [mckayWormaldMixedCorrectionProduct]
  | cons e es ih =>
      have hfactor_nonneg :
          ∀ l : List (mckayWormaldPrescribedEdge n), l <+: e :: es →
            0 ≤ 1 - (mckayWormaldCloseSwitchingDelta L k : ℝ) /
              (2 * ((M - mckayWormaldMultigraphEdgeCount
                (mckayWormaldEdgeFold H (pre ++ l)) -
                mckayWormaldCloseSwitchingDeltaPrime L k : ℕ) : ℝ)) := by
        intro l hl
        have hbound_l := hbound l hl
        have hdenNat :
            0 < 2 * (M - mckayWormaldMultigraphEdgeCount
              (mckayWormaldEdgeFold H (pre ++ l)) -
              mckayWormaldCloseSwitchingDeltaPrime L k) := by
          omega
        have hdenR :
            (0 : ℝ) <
              2 * ((M - mckayWormaldMultigraphEdgeCount
                (mckayWormaldEdgeFold H (pre ++ l)) -
                mckayWormaldCloseSwitchingDeltaPrime L k : ℕ) : ℝ) := by
          exact_mod_cast hdenNat
        have hcorrR :
            (mckayWormaldCloseSwitchingDelta L k : ℝ) ≤
              2 * ((M - mckayWormaldMultigraphEdgeCount
                (mckayWormaldEdgeFold H (pre ++ l)) -
                mckayWormaldCloseSwitchingDeltaPrime L k : ℕ) : ℝ) := by
          exact_mod_cast hcorrection l hl
        apply sub_nonneg.mpr
        apply (div_le_iff₀ hdenR).2
        simpa using hcorrR
      have htailBound :
          ∀ l : List (mckayWormaldPrescribedEdge n), l <+: es →
            mckayWormaldMultigraphEdgeCount
                (mckayWormaldEdgeFold H ((pre ++ [e]) ++ l)) +
                mckayWormaldCloseSwitchingDeltaPrime L k < M := by
        intro l hl
        rcases hl with ⟨t, ht⟩
        simpa [List.append_assoc] using hbound (e :: l)
          ⟨t, by simpa using congrArg (List.cons e) ht⟩
      have htailCorrection :
          ∀ l : List (mckayWormaldPrescribedEdge n), l <+: es →
            mckayWormaldCloseSwitchingDelta L k ≤
              2 * (M - mckayWormaldMultigraphEdgeCount
                (mckayWormaldEdgeFold H ((pre ++ [e]) ++ l)) -
                mckayWormaldCloseSwitchingDeltaPrime L k) := by
        intro l hl
        rcases hl with ⟨t, ht⟩
        simpa [List.append_assoc] using hcorrection (e :: l)
          ⟨t, by simpa using congrArg (List.cons e) ht⟩
      have htail := ih (pre := pre ++ [e]) htailBound htailCorrection
      have htail' :
          mckayWormaldMixedCorrectionProduct L k M H (pre ++ [e]) es ≥
            (1 - (mckayWormaldCloseSwitchingDelta L k : ℝ) /
              (2 * ((M - mckayWormaldMultigraphEdgeCount
                (mckayWormaldEdgeFold H (pre ++ e :: es)) -
                mckayWormaldCloseSwitchingDeltaPrime L k : ℕ) : ℝ))) ^ es.length := by
        simpa [List.append_assoc] using htail
      have hcount :
          mckayWormaldMultigraphEdgeCount
              (mckayWormaldEdgeFold H pre) ≤
            mckayWormaldMultigraphEdgeCount
              (mckayWormaldEdgeFold H (pre ++ e :: es)) := by
        rw [mckayWormaldEdgeFold_edgeCount, mckayWormaldEdgeFold_edgeCount]
        simp [List.length_append]
      have hbound_final := hbound (e :: es) (by simp)
      have hdenFinalNat :
          0 < 2 * (M - mckayWormaldMultigraphEdgeCount
              (mckayWormaldEdgeFold H (pre ++ e :: es)) -
              mckayWormaldCloseSwitchingDeltaPrime L k) := by
        omega
      have hdenOrderNat :
          2 * (M - mckayWormaldMultigraphEdgeCount
              (mckayWormaldEdgeFold H (pre ++ e :: es)) -
              mckayWormaldCloseSwitchingDeltaPrime L k) ≤
            2 * (M - mckayWormaldMultigraphEdgeCount
              (mckayWormaldEdgeFold H pre) -
              mckayWormaldCloseSwitchingDeltaPrime L k) := by
        have hsub0 :
            M - mckayWormaldMultigraphEdgeCount
                (mckayWormaldEdgeFold H (pre ++ e :: es)) ≤
              M - mckayWormaldMultigraphEdgeCount
                (mckayWormaldEdgeFold H pre) :=
          Nat.sub_le_sub_left hcount M
        have hsub := Nat.sub_le_sub_right hsub0
          (mckayWormaldCloseSwitchingDeltaPrime L k)
        exact Nat.mul_le_mul_left 2 hsub
      have hdenFinalR :
          (0 : ℝ) <
            2 * ((M - mckayWormaldMultigraphEdgeCount
                (mckayWormaldEdgeFold H (pre ++ e :: es)) -
                mckayWormaldCloseSwitchingDeltaPrime L k : ℕ) : ℝ) := by
        exact_mod_cast hdenFinalNat
      have hdenOrderR :
          2 * ((M - mckayWormaldMultigraphEdgeCount
                (mckayWormaldEdgeFold H (pre ++ e :: es)) -
                mckayWormaldCloseSwitchingDeltaPrime L k : ℕ) : ℝ) ≤
            2 * ((M - mckayWormaldMultigraphEdgeCount
                (mckayWormaldEdgeFold H pre) -
                mckayWormaldCloseSwitchingDeltaPrime L k : ℕ) : ℝ) := by
        exact_mod_cast hdenOrderNat
      have hdiv :
          (mckayWormaldCloseSwitchingDelta L k : ℝ) /
              (2 * ((M - mckayWormaldMultigraphEdgeCount
                (mckayWormaldEdgeFold H pre) -
                mckayWormaldCloseSwitchingDeltaPrime L k : ℕ) : ℝ)) ≤
            (mckayWormaldCloseSwitchingDelta L k : ℝ) /
              (2 * ((M - mckayWormaldMultigraphEdgeCount
                (mckayWormaldEdgeFold H (pre ++ e :: es)) -
                mckayWormaldCloseSwitchingDeltaPrime L k : ℕ) : ℝ)) := by
        exact div_le_div_of_nonneg_left (by positivity) hdenFinalR hdenOrderR
      have hhead :
          (1 - (mckayWormaldCloseSwitchingDelta L k : ℝ) /
              (2 * ((M - mckayWormaldMultigraphEdgeCount
                (mckayWormaldEdgeFold H (pre ++ e :: es)) -
                mckayWormaldCloseSwitchingDeltaPrime L k : ℕ) : ℝ))) ≤
            1 - (mckayWormaldCloseSwitchingDelta L k : ℝ) /
              (2 * ((M - mckayWormaldMultigraphEdgeCount
                (mckayWormaldEdgeFold H pre) -
                mckayWormaldCloseSwitchingDeltaPrime L k : ℕ) : ℝ)) := by
        exact sub_le_sub_left hdiv 1
      have hterminal_nonneg :
          0 ≤ 1 - (mckayWormaldCloseSwitchingDelta L k : ℝ) /
            (2 * ((M - mckayWormaldMultigraphEdgeCount
              (mckayWormaldEdgeFold H (pre ++ e :: es)) -
              mckayWormaldCloseSwitchingDeltaPrime L k : ℕ) : ℝ)) := by
        exact hfactor_nonneg (e :: es) (by simp)
      have hpow_nonneg :
          0 ≤ (1 - (mckayWormaldCloseSwitchingDelta L k : ℝ) /
            (2 * ((M - mckayWormaldMultigraphEdgeCount
              (mckayWormaldEdgeFold H (pre ++ e :: es)) -
              mckayWormaldCloseSwitchingDeltaPrime L k : ℕ) : ℝ))) ^ es.length :=
        pow_nonneg hterminal_nonneg _
      have hhead_nonneg :
          0 ≤ 1 - (mckayWormaldCloseSwitchingDelta L k : ℝ) /
            (2 * ((M - mckayWormaldMultigraphEdgeCount
              (mckayWormaldEdgeFold H pre) -
              mckayWormaldCloseSwitchingDeltaPrime L k : ℕ) : ℝ)) := by
        simpa using hfactor_nonneg [] (by simp)
      rw [mckayWormaldMixedCorrectionProduct]
      calc
        (1 - (mckayWormaldCloseSwitchingDelta L k : ℝ) /
            (2 * ((M - mckayWormaldMultigraphEdgeCount
              (mckayWormaldEdgeFold H (pre ++ e :: es)) -
              mckayWormaldCloseSwitchingDeltaPrime L k : ℕ) : ℝ))) ^
              (e :: es).length =
            (1 - (mckayWormaldCloseSwitchingDelta L k : ℝ) /
            (2 * ((M - mckayWormaldMultigraphEdgeCount
              (mckayWormaldEdgeFold H (pre ++ e :: es)) -
              mckayWormaldCloseSwitchingDeltaPrime L k : ℕ) : ℝ))) *
              (1 - (mckayWormaldCloseSwitchingDelta L k : ℝ) /
            (2 * ((M - mckayWormaldMultigraphEdgeCount
              (mckayWormaldEdgeFold H (pre ++ e :: es)) -
              mckayWormaldCloseSwitchingDeltaPrime L k : ℕ) : ℝ))) ^ es.length := by
                rw [List.length_cons, pow_succ]
                ring
        _ ≤ (1 - (mckayWormaldCloseSwitchingDelta L k : ℝ) /
            (2 * ((M - mckayWormaldMultigraphEdgeCount
              (mckayWormaldEdgeFold H pre) -
              mckayWormaldCloseSwitchingDeltaPrime L k : ℕ) : ℝ))) *
              mckayWormaldMixedCorrectionProduct L k M H (pre ++ [e]) es := by
                exact mul_le_mul hhead htail' hpow_nonneg hhead_nonneg

/-- The number of loops in a list of raw prescribed edges. -/
def mckayWormaldRawLoopCount {n : ℕ} :
    List (mckayWormaldPrescribedEdgeRaw n) → ℕ
  | [] => 0
  | Sum.inl _ :: es => mckayWormaldRawLoopCount es + 1
  | Sum.inr _ :: es => mckayWormaldRawLoopCount es

lemma mckayWormaldPrescribedLoopCount_map_raw_step {n : ℕ}
    (e : mckayWormaldPrescribedEdgeRaw n)
    (es : List (mckayWormaldPrescribedEdgeRaw n))
    (ih : mckayWormaldPrescribedEdgeLoopCount
        (es.map mckayWormaldRawToPrescribed) =
      mckayWormaldRawLoopCount es) :
    mckayWormaldPrescribedEdgeLoopCount
        ((e :: es).map mckayWormaldRawToPrescribed) =
      mckayWormaldRawLoopCount (e :: es) := by
  rw [List.map_cons]
  cases e with
  | inl i =>
      change mckayWormaldPrescribedEdgeLoopCount
          ((@Sum.inl (Fin n) (mckayWormaldNonloopCellPair n) i :
            mckayWormaldPrescribedEdge n) ::
            es.map mckayWormaldRawToPrescribed) =
        mckayWormaldRawLoopCount
          ((@Sum.inl (Fin n) (mckayWormaldNonloopCellPair n) i :
            mckayWormaldPrescribedEdgeRaw n) :: es)
      change mckayWormaldPrescribedEdgeLoopCount
          (es.map mckayWormaldRawToPrescribed) + 1 =
        mckayWormaldRawLoopCount es + 1
      rw [ih]
  | inr q =>
      change mckayWormaldPrescribedEdgeLoopCount
          ((@Sum.inr (Fin n) (mckayWormaldNonloopCellPair n) q :
            mckayWormaldPrescribedEdge n) ::
            es.map mckayWormaldRawToPrescribed) =
        mckayWormaldRawLoopCount
          ((@Sum.inr (Fin n) (mckayWormaldNonloopCellPair n) q :
            mckayWormaldPrescribedEdgeRaw n) :: es)
      change mckayWormaldPrescribedEdgeLoopCount
          (es.map mckayWormaldRawToPrescribed) =
        mckayWormaldRawLoopCount es
      exact ih

/-- The prescribed loop count agrees with the raw loop count under the canonical re-embedding. -/
theorem mckayWormaldPrescribedLoopCount_map_raw {n : ℕ}
    (l : List (mckayWormaldPrescribedEdgeRaw n)) :
    mckayWormaldPrescribedEdgeLoopCount
        (l.map mckayWormaldRawToPrescribed) =
      mckayWormaldRawLoopCount l := by
  induction l with
  | nil =>
      rfl
  | cons e es ih =>
      exact mckayWormaldPrescribedLoopCount_map_raw_step e es ih

theorem mckayWormaldRawLoopCount_append {n : ℕ}
    (l₁ l₂ : List (mckayWormaldPrescribedEdgeRaw n)) :
    mckayWormaldRawLoopCount (l₁ ++ l₂) =
      mckayWormaldRawLoopCount l₁ + mckayWormaldRawLoopCount l₂ := by
  induction l₁ with
  | nil =>
      simp [mckayWormaldRawLoopCount]
  | cons e es ih =>
      rw [List.cons_append]
      cases e with
      | inl i =>
          change mckayWormaldRawLoopCount (es ++ l₂) + 1 =
            (mckayWormaldRawLoopCount es + 1) +
              mckayWormaldRawLoopCount l₂
          rw [ih]
          omega
      | inr q =>
          change mckayWormaldRawLoopCount (es ++ l₂) =
            mckayWormaldRawLoopCount es +
              mckayWormaldRawLoopCount l₂
          exact ih

theorem mckayWormaldRawLoopCount_replicate_loop {n : ℕ}
    (m : ℕ) (i : Fin n) :
    mckayWormaldRawLoopCount
        (List.replicate m (mckayWormaldRawLoopOccurrence i)) = m := by
  induction m with
  | zero =>
      rfl
  | succ m ih =>
      rw [show m + 1 = Nat.succ m by omega, List.replicate_succ]
      change mckayWormaldRawLoopCount
          (List.replicate m (mckayWormaldRawLoopOccurrence i)) + 1 =
        Nat.succ m
      rw [ih]

theorem mckayWormaldRawLoopCount_replicate_nonloop {n : ℕ}
    (m : ℕ) (q : {uv : Fin n × Fin n // uv.1 < uv.2}) :
    mckayWormaldRawLoopCount
        (List.replicate m (mckayWormaldRawNonloopOccurrence q)) = 0 := by
  induction m with
  | zero =>
      rfl
  | succ m ih =>
      rw [show m + 1 = Nat.succ m by omega, List.replicate_succ]
      change mckayWormaldRawLoopCount
          (List.replicate m (mckayWormaldRawNonloopOccurrence q)) = 0
      exact ih

theorem mckayWormaldRawLoopCount_flatMap_loops {n : ℕ}
    (J : MckayWormaldMultigraph (Fin n)) (l : List (Fin n)) :
    mckayWormaldRawLoopCount
        (l.flatMap fun i =>
          List.replicate (J.multiplicity i i)
            (mckayWormaldRawLoopOccurrence i)) =
      (l.map (fun i => J.multiplicity i i)).sum := by
  induction l with
  | nil =>
      rfl
  | cons i is ih =>
      rw [List.flatMap_cons, mckayWormaldRawLoopCount_append,
        mckayWormaldRawLoopCount_replicate_loop, ih]
      rw [List.map_cons, List.sum_cons]

theorem mckayWormaldRawLoopCount_flatMap_nonloops {n : ℕ}
    (J : MckayWormaldMultigraph (Fin n))
    (l : List {uv : Fin n × Fin n // uv.1 < uv.2}) :
    mckayWormaldRawLoopCount
        (l.flatMap
          (fun e => List.replicate (J.multiplicity e.1.1 e.1.2)
            (mckayWormaldRawNonloopOccurrence e))) = 0 := by
  induction l with
  | nil =>
      rfl
  | cons e es ih =>
      rw [List.flatMap_cons, mckayWormaldRawLoopCount_append,
        mckayWormaldRawLoopCount_replicate_nonloop, ih]

theorem mckayWormaldRawLoopCount_canonical {n : ℕ}
    (J : MckayWormaldMultigraph (Fin n)) :
    mckayWormaldRawLoopCount (mckayWormaldCanonicalRawEdgeList J) =
      mckayWormaldMultigraphLoopCount J := by
  unfold mckayWormaldCanonicalRawEdgeList
  rw [mckayWormaldRawLoopCount_append,
    mckayWormaldRawLoopCount_flatMap_loops,
    mckayWormaldRawLoopCount_flatMap_nonloops]
  rw [Finset.sum_map_toList]
  rfl

/-- The canonical occurrence list of `J` has exactly the multigraph's loop count. -/
theorem mckayWormaldCanonicalEdgeList_loop_count {n : ℕ}
    (J : MckayWormaldMultigraph (Fin n)) :
    mckayWormaldPrescribedEdgeLoopCount
        (mckayWormaldCanonicalEdgeList J) =
      mckayWormaldMultigraphLoopCount J := by
  unfold mckayWormaldCanonicalEdgeList
  rw [mckayWormaldPrescribedLoopCount_map_raw,
    mckayWormaldRawLoopCount_canonical]

/-- Canonical form of the finite Theorem 3.3 upper product, keeping its residual correction. -/
theorem mckayWormaldMixedEdgeUpperChainFactor_canonical_eq_endpoint {n : ℕ}
    (L : MckayWormaldSupportGraph (Fin n))
    (k : Fin n → ℕ) (M : ℕ)
    (H J : MckayWormaldMultigraph (Fin n)) :
    mckayWormaldMixedEdgeUpperChainFactor L k M
        (fun l => mckayWormaldEdgeFold H l)
        (mckayWormaldCanonicalEdgeList J) =
      ((∏ v, (k v - mckayWormaldMultigraphDegree H v).descFactorial
          (mckayWormaldMultigraphDegree J v) : ℕ) : ℝ) /
        (((2 : ℝ) ^ (mckayWormaldMultigraphLoopCount J +
            mckayWormaldMultigraphEdgeCount J)) *
          (mckayWormaldMixedUpperResidualProduct L k M H []
            (mckayWormaldCanonicalEdgeList J) : ℝ) *
          (∏ f : mckayWormaldPrescribedEdge n,
            (mckayWormaldPrescribedEdgeCellMultiplicity
              (mckayWormaldMultigraphAdd H J) f).descFactorial
              (mckayWormaldPrescribedEdgeCellMultiplicity J f) : ℕ) : ℝ) := by
  let es := mckayWormaldCanonicalEdgeList J
  have hdecomp :=
    mckayWormaldMixedEdgeUpperChainFactor_eq_regrouped
      L k M H [] es
  have hdecomp' :
      mckayWormaldMixedEdgeUpperChainFactor L k M
          (fun l => mckayWormaldEdgeFold H l) es =
        (mckayWormaldResidualFactorProduct k H [] es : ℝ) /
          (((2 : ℝ) ^ es.length) *
            (mckayWormaldMultiplicityFactorProduct H [] es : ℝ) *
            (mckayWormaldMixedUpperResidualProduct L k M H [] es : ℝ)) := by
    simpa using hdecomp
  rw [hdecomp']
  have hdegree :=
    mckayWormaldResidualFactorProduct_canonical_eq_degree k H J
  have hdegreeR :
      ((2 : ℝ) ^ mckayWormaldPrescribedEdgeLoopCount es) *
          (mckayWormaldResidualFactorProduct k H [] es : ℝ) =
        ((∏ v, (k v - mckayWormaldMultigraphDegree H v).descFactorial
          (mckayWormaldMultigraphDegree J v) : ℕ) : ℝ) := by
    simpa [es, Nat.cast_mul, Nat.cast_pow] using
      congrArg (fun x : ℕ => (x : ℝ)) hdegree
  have hloop :
      mckayWormaldPrescribedEdgeLoopCount es =
        mckayWormaldMultigraphLoopCount J := by
    simpa [es] using mckayWormaldCanonicalEdgeList_loop_count J
  have hdegreeR' :
      ((2 : ℝ) ^ mckayWormaldMultigraphLoopCount J) *
          (mckayWormaldResidualFactorProduct k H [] es : ℝ) =
        ((∏ v, (k v - mckayWormaldMultigraphDegree H v).descFactorial
          (mckayWormaldMultigraphDegree J v) : ℕ) : ℝ) := by
    rw [← hloop]
    exact hdegreeR
  rw [mckayWormaldCanonicalEdgeList_length,
    mckayWormaldMultiplicityFactorProduct_canonical_eq_cell_descFactorial]
  have hp : (2 : ℝ) ^ mckayWormaldMultigraphLoopCount J ≠ 0 := by
    positivity
  let q : ℝ := (2 : ℝ) ^ mckayWormaldMultigraphEdgeCount J
  let b : ℝ :=
    mckayWormaldMixedUpperResidualProduct L k M H [] es
  let c : ℝ :=
    (∏ f : mckayWormaldPrescribedEdge n,
      (mckayWormaldPrescribedEdgeCellMultiplicity
        (mckayWormaldMultigraphAdd H J) f).descFactorial
        (mckayWormaldPrescribedEdgeCellMultiplicity J f) : ℕ)
  change (mckayWormaldResidualFactorProduct k H [] es : ℝ) /
      (q * c * b) =
    ((∏ v, (k v - mckayWormaldMultigraphDegree H v).descFactorial
      (mckayWormaldMultigraphDegree J v) : ℕ) : ℝ) /
      (((2 : ℝ) ^ (mckayWormaldMultigraphLoopCount J +
        mckayWormaldMultigraphEdgeCount J)) * b * c)
  calc
    (mckayWormaldResidualFactorProduct k H [] es : ℝ) /
        (q * c * b) =
        (mckayWormaldResidualFactorProduct k H [] es : ℝ) /
          (q * b * c) := by
            congr 1
            ring
    _ =
        ((2 : ℝ) ^ mckayWormaldMultigraphLoopCount J) *
            (mckayWormaldResidualFactorProduct k H [] es : ℝ) /
          (((2 : ℝ) ^ mckayWormaldMultigraphLoopCount J) *
            (q * b * c)) := by
            symm
            exact mul_div_mul_left
              (mckayWormaldResidualFactorProduct k H [] es : ℝ)
              (q * b * c) hp
    _ = _ := by
            rw [hdegreeR']
            dsimp [q]
            congr 1
            rw [pow_add]
            ring

/-- The finite Theorem 3.3 upper bound for the graph-class ratio `|G(L, H + J; k)| / |G(L, H; k)|`,
obtained by iterating along the canonical occurrence list of `J`. -/
theorem mckayWormaldGraphClass_add_canonicalChain_ratio_le_endpoint {n : ℕ}
    (L : MckayWormaldSupportGraph (Fin n))
    (k : Fin n → ℕ) (M : ℕ)
    (H J : MckayWormaldMultigraph (Fin n))
    (hport : Fintype.card (mckayWormaldPort k) = 2 * M)
    (hg : 1 ≤ mckayWormaldDegreeMaximum k)
    (hfullSupport : mckayWormaldMultigraphSupportedBy
      (mckayWormaldMultigraphAdd H J) L)
    (hendpoint : mckayWormaldMultigraphEdgeCount H +
      mckayWormaldMultigraphEdgeCount J +
      mckayWormaldLoopUpperCollisionScale L k < M) :
    (Fintype.card
        (mckayWormaldGraphClass L (mckayWormaldMultigraphAdd H J) k) : ℝ) /
        (Fintype.card (mckayWormaldGraphClass L H k) : ℝ) ≤
      ((∏ v, (k v - mckayWormaldMultigraphDegree H v).descFactorial
          (mckayWormaldMultigraphDegree J v) : ℕ) : ℝ) /
        (((2 : ℝ) ^ (mckayWormaldMultigraphLoopCount J +
            mckayWormaldMultigraphEdgeCount J)) *
          (mckayWormaldMixedUpperResidualProduct L k M H []
            (mckayWormaldCanonicalEdgeList J) : ℝ) *
          (∏ f : mckayWormaldPrescribedEdge n,
            (mckayWormaldPrescribedEdgeCellMultiplicity
              (mckayWormaldMultigraphAdd H J) f).descFactorial
              (mckayWormaldPrescribedEdgeCellMultiplicity J f) : ℕ) : ℝ) := by
  have hHsupport (l : List (mckayWormaldPrescribedEdge n))
      (hp : l <+: mckayWormaldCanonicalEdgeList J) :
      mckayWormaldMultigraphSupportedBy (mckayWormaldEdgeFold H l) L := by
    intro u v huv
    apply hfullSupport
    have hmono (a : ℕ) (t : List (mckayWormaldPrescribedEdge n)) :
        a ≤ List.foldl (fun x e => x +
          (mckayWormaldPrescribedEdgeMultigraph e).multiplicity u v) a t := by
      induction t generalizing a with
      | nil => exact le_rfl
      | cons e t ih =>
        exact le_trans (Nat.le_add_right _ _) (ih _)
    obtain ⟨t, ht⟩ := hp
    have hfull := congrArg (fun G : MckayWormaldMultigraph (Fin n) =>
        G.multiplicity u v) (mckayWormaldEdgeFold_canonical_eq_add H J)
    rw [← ht, mckayWormaldEdgeFold_multiplicity, List.foldl_append] at hfull
    have hle := hmono
      (List.foldl (fun x e => x +
        (mckayWormaldPrescribedEdgeMultigraph e).multiplicity u v)
        (H.multiplicity u v) l) t
    rw [hfull] at hle
    rw [mckayWormaldEdgeFold_multiplicity] at huv
    omega
  have hKsupport (l : List (mckayWormaldPrescribedEdge n))
      (e : mckayWormaldPrescribedEdge n)
      (hp : l ++ [e] <+: mckayWormaldCanonicalEdgeList J) :
      mckayWormaldMultigraphSupportedBy
        (mckayWormaldMultigraphAdd (mckayWormaldEdgeFold H l)
          (mckayWormaldPrescribedEdgeMultigraph e)) L := by
    rw [← mckayWormaldEdgeFold_append_singleton]
    exact hHsupport (l ++ [e]) hp
  have hloopBound (l : List (mckayWormaldPrescribedEdge n))
      (hp : l <+: mckayWormaldCanonicalEdgeList J) :
      mckayWormaldMultigraphEdgeCount (mckayWormaldEdgeFold H l) +
        mckayWormaldLoopUpperCollisionScale L k < M := by
    have hlen := hp.length_le
    rw [mckayWormaldCanonicalEdgeList_length] at hlen
    rw [mckayWormaldEdgeFold_edgeCount]
    omega
  have hnonloopBound (l : List (mckayWormaldPrescribedEdge n))
      (hp : l <+: mckayWormaldCanonicalEdgeList J) :
      mckayWormaldMultigraphEdgeCount (mckayWormaldEdgeFold H l) +
        mckayWormaldCloseSwitchingDelta L k + 1 ≤ M := by
    have := hloopBound l hp
    have := mckayWormaldCloseSwitchingDelta_le_loopUpperCollisionScale L k
    omega
  by_cases hz : Fintype.card
      (mckayWormaldGraphClass L (mckayWormaldMultigraphAdd H J) k) = 0
  · rw [hz, Nat.cast_zero, zero_div]
    exact div_nonneg (Nat.cast_nonneg _)
      (mul_nonneg (mul_nonneg (by positivity) (Nat.cast_nonneg _)) (Nat.cast_nonneg _))
  have hfinal := Nat.pos_of_ne_zero hz
  have hback (l : List (mckayWormaldPrescribedEdge n))
      (e : mckayWormaldPrescribedEdge n)
      (hp : l ++ [e] <+: mckayWormaldCanonicalEdgeList J)
      (hc : 0 < Fintype.card
        (mckayWormaldGraphClass L (mckayWormaldEdgeFold H (l ++ [e])) k)) :
      0 < Fintype.card (mckayWormaldGraphClass L (mckayWormaldEdgeFold H l) k) := by
    have hl := (List.prefix_append l [e]).trans hp
    have hs := hHsupport l hl
    have ht := hKsupport l e hp
    rw [mckayWormaldEdgeFold_append_singleton] at hc
    let A := mckayWormaldEdgeFold H l
    change mckayWormaldMultigraphSupportedBy A L at hs
    cases e with
    | inl i =>
      have hu := mckayWormaldLoopCloseSwitchingIncidence_card_le L A k i hs
      have hlo := mckayWormaldLoopCloseSwitchingIncidence_card_ge (k := k) hs ht
      have hcomp := le_trans hlo hu
      have hb := hloopBound l hl
      change mckayWormaldMultigraphEdgeCount A +
        (1 + mckayWormaldDegreeMaximum k + (mckayWormaldDegreeMaximum k)^2 +
          mckayWormaldDegreeMaximum k * mckayWormaldSupportDegreeMaximum L) < M at hb
      have hsafe := mckayWormaldLoopCloseSwitchingSafeChoiceCount_eq_of_range
        L A k i M hport (Nat.le_of_lt hb)
      have hd : 0 < mckayWormaldLoopCloseSwitchingSafeChoiceCount L A k i := by
        rw [hsafe]
        omega
      change Fintype.card (mckayWormaldGraphClass L
          (mckayWormaldMultigraphAdd A (closeSwitchingSingleEdge i i)) k) *
          (A.multiplicity i i + 1) *
          mckayWormaldLoopCloseSwitchingSafeChoiceCount L A k i ≤ _ at hcomp
      have hpos := Nat.mul_pos (Nat.mul_pos hc (Nat.succ_pos (A.multiplicity i i))) hd
      by_contra hn
      have hzA : Fintype.card (mckayWormaldGraphClass L A k) = 0 := by
        change ¬ 0 < Fintype.card (mckayWormaldGraphClass L A k) at hn
        omega
      rw [hzA, zero_mul, zero_mul] at hcomp
      exact (not_lt_of_ge hcomp) hpos
    | inr e =>
      have hL : L.Adj e.1.1 e.1.2 := by
        apply ht
        simp [mckayWormaldPrescribedEdgeMultigraph,
          mckayWormaldMultigraphAdd, closeSwitchingSingleEdge, ne_of_lt e.2]
      have hu := mckayWormaldCloseSwitchingIncidence_card_le
        L A k e.1.1 e.1.2 hs
      have hlo := mckayWormaldCloseSwitchingIncidence_card_ge (k := k) e.2 hs ht
      have hcomp := le_trans hlo hu
      have hb := hnonloopBound l hl
      change mckayWormaldMultigraphEdgeCount A +
        mckayWormaldDegreeMaximum k * (mckayWormaldDegreeMaximum k +
          mckayWormaldSupportDegreeMaximum L - 3) + 1 ≤ M at hb
      have hsafe := mckayWormaldCloseSwitchingSafeChoiceCount_eq_of_range
        L A k e.1.1 e.1.2 M e.2 hport hg
          (mckayWormaldSupportDegreeMaximum_three_le_of_adj L (ne_of_lt e.2) hL) (by omega)
      have hd : 0 < mckayWormaldCloseSwitchingSafeChoiceCount L A k e.1.1 e.1.2 := by
        rw [hsafe]
        omega
      change Fintype.card (mckayWormaldGraphClass L
          (mckayWormaldMultigraphAdd A (closeSwitchingSingleEdge e.1.1 e.1.2)) k) *
          (A.multiplicity e.1.1 e.1.2 + 1) *
          mckayWormaldCloseSwitchingSafeChoiceCount L A k e.1.1 e.1.2 ≤ _ at hcomp
      have hpos := Nat.mul_pos
        (Nat.mul_pos hc (Nat.succ_pos (A.multiplicity e.1.1 e.1.2))) hd
      by_contra hn
      have hzA : Fintype.card (mckayWormaldGraphClass L A k) = 0 := by
        change ¬ 0 < Fintype.card (mckayWormaldGraphClass L A k) at hn
        omega
      rw [hzA, zero_mul, zero_mul] at hcomp
      exact (not_lt_of_ge hcomp) hpos
  have hsuffix (t : List (mckayWormaldPrescribedEdge n)) :
      ∀ l, l ++ t = mckayWormaldCanonicalEdgeList J →
        0 < Fintype.card (mckayWormaldGraphClass L (mckayWormaldEdgeFold H l) k) := by
    induction t with
    | nil =>
      intro l hl
      simp only [List.append_nil] at hl
      rw [hl, mckayWormaldEdgeFold_canonical_eq_add]
      exact hfinal
    | cons e t ih =>
      intro l hl
      have heq : (l ++ [e]) ++ t = mckayWormaldCanonicalEdgeList J := by
        simp [List.append_assoc, hl]
      exact hback l e ⟨t, heq⟩ (ih (l ++ [e]) heq)
  have hcard : ∀ l : List (mckayWormaldPrescribedEdge n),
      l <+: mckayWormaldCanonicalEdgeList J →
      0 < Fintype.card (mckayWormaldGraphClass L (mckayWormaldEdgeFold H l) k) := by
    intro l ⟨t, ht⟩
    exact hsuffix t l ht
  have hstep : ∀ (l : List (mckayWormaldPrescribedEdge n))
      (e : mckayWormaldPrescribedEdge n),
      l ++ [e] <+: mckayWormaldCanonicalEdgeList J →
      mckayWormaldEdgeFold H (l ++ [e]) =
        mckayWormaldMultigraphAdd (mckayWormaldEdgeFold H l)
          (mckayWormaldPrescribedEdgeMultigraph e) :=
    fun l e _ => mckayWormaldEdgeFold_append_singleton H l e
  have hratio :=
    mckayWormaldGraphClass_add_mixedEdgeChain_ratio_le
      L k M (fun l => mckayWormaldEdgeFold H l)
        (mckayWormaldCanonicalEdgeList J)
      hport hg hstep hHsupport hKsupport hloopBound hnonloopBound hcard
  rw [mckayWormaldEdgeFold_canonical_eq_add] at hratio
  have hnil : mckayWormaldEdgeFold H [] = H := by
    rfl
  rw [hnil] at hratio
  calc
    (Fintype.card
        (mckayWormaldGraphClass L (mckayWormaldMultigraphAdd H J) k) : ℝ) /
        (Fintype.card (mckayWormaldGraphClass L H k) : ℝ) ≤
      mckayWormaldMixedEdgeUpperChainFactor L k M
        (fun l => mckayWormaldEdgeFold H l)
        (mckayWormaldCanonicalEdgeList J) := hratio
    _ = _ := mckayWormaldMixedEdgeUpperChainFactor_canonical_eq_endpoint
      L k M H J

/-- The canonical mixed lower chain factor satisfies the finite lower bound of Theorem 3.6.  The
range and correction hypotheses are those of the graph-class iteration; this theorem is the
product normalization, before the ratio is applied. -/
theorem mckayWormaldMixedEdgeLowerChainFactor_canonical_ge_endpoint {n : ℕ}
    (L : MckayWormaldSupportGraph (Fin n))
    (k : Fin n → ℕ) (M : ℕ)
    (H J : MckayWormaldMultigraph (Fin n))
    (hbound : ∀ l : List (mckayWormaldPrescribedEdge n),
      l <+: mckayWormaldCanonicalEdgeList J →
      mckayWormaldMultigraphEdgeCount
          (mckayWormaldEdgeFold H l) +
          mckayWormaldCloseSwitchingDeltaPrime L k < M)
    (hcorrection : ∀ l : List (mckayWormaldPrescribedEdge n),
      l <+: mckayWormaldCanonicalEdgeList J →
      mckayWormaldCloseSwitchingDelta L k ≤
        2 * (M - mckayWormaldMultigraphEdgeCount
          (mckayWormaldEdgeFold H l) -
          mckayWormaldCloseSwitchingDeltaPrime L k)) :
    mckayWormaldMixedEdgeLowerChainFactor L k M
        (fun l => mckayWormaldEdgeFold H l)
        (mckayWormaldCanonicalEdgeList J) ≥
      (((∏ v, (k v - mckayWormaldMultigraphDegree H v).descFactorial
          (mckayWormaldMultigraphDegree J v) : ℕ) : ℝ) /
        (((2 : ℝ) ^ (mckayWormaldMultigraphLoopCount J +
            mckayWormaldMultigraphEdgeCount J)) *
          ((M - mckayWormaldMultigraphEdgeCount H - 1).descFactorial
            (mckayWormaldMultigraphEdgeCount J) : ℕ) *
          (∏ f : mckayWormaldPrescribedEdge n,
            (mckayWormaldPrescribedEdgeCellMultiplicity
              (mckayWormaldMultigraphAdd H J) f).descFactorial
              (mckayWormaldPrescribedEdgeCellMultiplicity J f) : ℕ) : ℝ)) *
        (1 - (mckayWormaldCloseSwitchingDelta L k : ℝ) /
          (2 * ((M - mckayWormaldMultigraphEdgeCount H -
            mckayWormaldMultigraphEdgeCount J -
            mckayWormaldCloseSwitchingDeltaPrime L k : ℕ) : ℝ))) ^
          mckayWormaldMultigraphEdgeCount J := by
  let es := mckayWormaldCanonicalEdgeList J
  have hdecomp :=
    mckayWormaldMixedEdgeLowerChainFactor_eq_regrouped
      L k M H [] es
  have hdecomp' :
      mckayWormaldMixedEdgeLowerChainFactor L k M
          (fun l => mckayWormaldEdgeFold H l) es =
        ((mckayWormaldResidualFactorProduct k H [] es : ℝ) *
          mckayWormaldMixedCorrectionProduct L k M H [] es) /
        (((2 : ℝ) ^ es.length) *
          (mckayWormaldMultiplicityFactorProduct H [] es : ℝ) *
          (mckayWormaldResidualEdgeCountProduct M H [] es)) := by
    simpa using hdecomp
  have hcorr :=
    mckayWormaldMixedCorrectionProduct_ge_terminal
      L k M H [] es hbound hcorrection
  have hscaled :
      ((mckayWormaldResidualFactorProduct k H [] es : ℕ) : ℝ) /
          (((2 : ℝ) ^ es.length) *
            (mckayWormaldMultiplicityFactorProduct H [] es : ℝ) *
            mckayWormaldResidualEdgeCountProduct M H [] es) *
          (1 - (mckayWormaldCloseSwitchingDelta L k : ℝ) /
            (2 * ((M - mckayWormaldMultigraphEdgeCount
              (mckayWormaldEdgeFold H ([] ++ es)) -
              mckayWormaldCloseSwitchingDeltaPrime L k : ℕ) : ℝ))) ^ es.length
        ≤
      ((mckayWormaldResidualFactorProduct k H [] es : ℕ) : ℝ) /
          (((2 : ℝ) ^ es.length) *
            (mckayWormaldMultiplicityFactorProduct H [] es : ℝ) *
            mckayWormaldResidualEdgeCountProduct M H [] es) *
          mckayWormaldMixedCorrectionProduct L k M H [] es := by
    exact mul_le_mul_of_nonneg_left hcorr
      (div_nonneg (by positivity) (by positivity))
  have hmain :
      mckayWormaldMixedEdgeLowerChainFactor L k M
          (fun l => mckayWormaldEdgeFold H l) es ≥
        ((mckayWormaldResidualFactorProduct k H [] es : ℕ) : ℝ) /
          (((2 : ℝ) ^ es.length) *
            (mckayWormaldMultiplicityFactorProduct H [] es : ℝ) *
            mckayWormaldResidualEdgeCountProduct M H [] es) *
          (1 - (mckayWormaldCloseSwitchingDelta L k : ℝ) /
            (2 * ((M - mckayWormaldMultigraphEdgeCount
              (mckayWormaldEdgeFold H ([] ++ es)) -
              mckayWormaldCloseSwitchingDeltaPrime L k : ℕ) : ℝ))) ^ es.length := by
    rw [hdecomp']
    calc
      ((mckayWormaldResidualFactorProduct k H [] es : ℕ) : ℝ) *
            mckayWormaldMixedCorrectionProduct L k M H [] es /
          (((2 : ℝ) ^ es.length) *
            (mckayWormaldMultiplicityFactorProduct H [] es : ℝ) *
            mckayWormaldResidualEdgeCountProduct M H [] es) =
          ((mckayWormaldResidualFactorProduct k H [] es : ℕ) : ℝ) /
            (((2 : ℝ) ^ es.length) *
              (mckayWormaldMultiplicityFactorProduct H [] es : ℝ) *
              mckayWormaldResidualEdgeCountProduct M H [] es) *
            mckayWormaldMixedCorrectionProduct L k M H [] es := by
              rw [div_mul_eq_mul_div]
      _ ≥ _ := hscaled
  have hterminal :
      (1 - (mckayWormaldCloseSwitchingDelta L k : ℝ) /
          (2 * ((M - mckayWormaldMultigraphEdgeCount
            (mckayWormaldEdgeFold H ([] ++ es)) -
            mckayWormaldCloseSwitchingDeltaPrime L k : ℕ) : ℝ))) ^ es.length =
        (1 - (mckayWormaldCloseSwitchingDelta L k : ℝ) /
          (2 * ((M - mckayWormaldMultigraphEdgeCount H -
            mckayWormaldMultigraphEdgeCount J -
            mckayWormaldCloseSwitchingDeltaPrime L k : ℕ) : ℝ))) ^
          mckayWormaldMultigraphEdgeCount J := by
    simp only [List.nil_append]
    rw [mckayWormaldEdgeFold_canonical_eq_add,
      mckayWormaldMultigraphEdgeCount_add,
      mckayWormaldCanonicalEdgeList_length]
    congr 1
    congr 2
    congr 2
    omega
  have hdegree :=
    mckayWormaldResidualFactorProduct_canonical_eq_degree k H J
  have hdegreeR :
      ((2 : ℝ) ^ mckayWormaldPrescribedEdgeLoopCount es) *
          ((mckayWormaldResidualFactorProduct k H [] es : ℕ) : ℝ) =
        ((∏ v, (k v - mckayWormaldMultigraphDegree H v).descFactorial
          (mckayWormaldMultigraphDegree J v) : ℕ) : ℝ) := by
    simpa [es, Nat.cast_mul, Nat.cast_pow] using
      congrArg (fun x : ℕ => (x : ℝ)) hdegree
  have hloop :
      mckayWormaldPrescribedEdgeLoopCount es =
        mckayWormaldMultigraphLoopCount J := by
    simpa [es] using mckayWormaldCanonicalEdgeList_loop_count J
  have hdegreeR' :
      ((2 : ℝ) ^ mckayWormaldMultigraphLoopCount J) *
          ((mckayWormaldResidualFactorProduct k H [] es : ℕ) : ℝ) =
        ((∏ v, (k v - mckayWormaldMultigraphDegree H v).descFactorial
          (mckayWormaldMultigraphDegree J v) : ℕ) : ℝ) := by
    rw [← hloop]
    exact hdegreeR
  have hbase :
      ((mckayWormaldResidualFactorProduct k H [] es : ℕ) : ℝ) /
          (((2 : ℝ) ^ es.length) *
            (mckayWormaldMultiplicityFactorProduct H [] es : ℝ) *
            mckayWormaldResidualEdgeCountProduct M H [] es) =
        ((∏ v, (k v - mckayWormaldMultigraphDegree H v).descFactorial
          (mckayWormaldMultigraphDegree J v) : ℕ) : ℝ) /
          (((2 : ℝ) ^ (mckayWormaldMultigraphLoopCount J +
              mckayWormaldMultigraphEdgeCount J)) *
            ((M - mckayWormaldMultigraphEdgeCount H - 1).descFactorial
              (mckayWormaldMultigraphEdgeCount J) : ℕ) *
            (∏ f : mckayWormaldPrescribedEdge n,
              (mckayWormaldPrescribedEdgeCellMultiplicity
                (mckayWormaldMultigraphAdd H J) f).descFactorial
                (mckayWormaldPrescribedEdgeCellMultiplicity J f) : ℕ) : ℝ) := by
    rw [mckayWormaldCanonicalEdgeList_length,
      mckayWormaldResidualEdgeCountProduct_canonical_eq_descFactorial,
      mckayWormaldMultiplicityFactorProduct_canonical_eq_cell_descFactorial]
    have hp : (2 : ℝ) ^ mckayWormaldMultigraphLoopCount J ≠ 0 := by
      positivity
    let q : ℝ := (2 : ℝ) ^ mckayWormaldMultigraphEdgeCount J
    let b : ℝ :=
      ((M - mckayWormaldMultigraphEdgeCount H - 1).descFactorial
        (mckayWormaldMultigraphEdgeCount J) : ℕ)
    let c : ℝ :=
      (∏ f : mckayWormaldPrescribedEdge n,
        (mckayWormaldPrescribedEdgeCellMultiplicity
          (mckayWormaldMultigraphAdd H J) f).descFactorial
          (mckayWormaldPrescribedEdgeCellMultiplicity J f) : ℕ)
    change ((mckayWormaldResidualFactorProduct k H [] es : ℕ) : ℝ) /
        (q * c * b) =
      ((∏ v, (k v - mckayWormaldMultigraphDegree H v).descFactorial
        (mckayWormaldMultigraphDegree J v) : ℕ) : ℝ) /
        (((2 : ℝ) ^ (mckayWormaldMultigraphLoopCount J +
          mckayWormaldMultigraphEdgeCount J)) * b * c)
    calc
      ((mckayWormaldResidualFactorProduct k H [] es : ℕ) : ℝ) /
          (q * c * b) =
          ((mckayWormaldResidualFactorProduct k H [] es : ℕ) : ℝ) /
            (q * b * c) := by
              congr 1
              ring
      _ =
          ((2 : ℝ) ^ mckayWormaldMultigraphLoopCount J) *
              ((mckayWormaldResidualFactorProduct k H [] es : ℕ) : ℝ) /
            (((2 : ℝ) ^ mckayWormaldMultigraphLoopCount J) *
              (q * b * c)) := by
              symm
              exact mul_div_mul_left
                ((mckayWormaldResidualFactorProduct k H [] es : ℕ) : ℝ)
                (q * b * c) hp
      _ = _ := by
              rw [hdegreeR']
              dsimp [q]
              congr 1
              rw [pow_add]
              ring
  calc
    mckayWormaldMixedEdgeLowerChainFactor L k M
          (fun l => mckayWormaldEdgeFold H l) es ≥
        ((mckayWormaldResidualFactorProduct k H [] es : ℕ) : ℝ) /
          (((2 : ℝ) ^ es.length) *
            (mckayWormaldMultiplicityFactorProduct H [] es : ℝ) *
            mckayWormaldResidualEdgeCountProduct M H [] es) *
          (1 - (mckayWormaldCloseSwitchingDelta L k : ℝ) /
            (2 * ((M - mckayWormaldMultigraphEdgeCount
              (mckayWormaldEdgeFold H ([] ++ es)) -
              mckayWormaldCloseSwitchingDeltaPrime L k : ℕ) : ℝ))) ^ es.length := hmain
    _ = _ := by rw [hbase, hterminal]

/-- The finite Theorem 3.6 lower bound for the graph-class ratio
`|G(L, H + J; k)| / |G(L, H; k)|`, obtained by iterating along the canonical occurrence list. -/
theorem mckayWormaldGraphClass_add_canonicalChain_ratio_ge_endpoint {n : ℕ}
    (L : MckayWormaldSupportGraph (Fin n))
    (k : Fin n → ℕ) (M : ℕ)
    (H J : MckayWormaldMultigraph (Fin n))
    (hport : Fintype.card (mckayWormaldPort k) = 2 * M)
    (hg : 1 ≤ mckayWormaldDegreeMaximum k)
    (hfullSupport : mckayWormaldMultigraphSupportedBy
      (mckayWormaldMultigraphAdd H J) L)
    (hendpointBound : mckayWormaldMultigraphEdgeCount H +
      mckayWormaldMultigraphEdgeCount J +
      mckayWormaldCloseSwitchingDeltaPrime L k < M)
    (hendpointCorrection : mckayWormaldCloseSwitchingDelta L k ≤
      2 * (M - mckayWormaldMultigraphEdgeCount H -
        mckayWormaldMultigraphEdgeCount J -
        mckayWormaldCloseSwitchingDeltaPrime L k))
    (hsource : 0 < Fintype.card (mckayWormaldGraphClass L H k)) :
    (((∏ v, (k v - mckayWormaldMultigraphDegree H v).descFactorial
          (mckayWormaldMultigraphDegree J v) : ℕ) : ℝ) /
        (((2 : ℝ) ^ (mckayWormaldMultigraphLoopCount J +
            mckayWormaldMultigraphEdgeCount J)) *
          ((M - mckayWormaldMultigraphEdgeCount H - 1).descFactorial
            (mckayWormaldMultigraphEdgeCount J) : ℕ) *
          (∏ f : mckayWormaldPrescribedEdge n,
            (mckayWormaldPrescribedEdgeCellMultiplicity
              (mckayWormaldMultigraphAdd H J) f).descFactorial
              (mckayWormaldPrescribedEdgeCellMultiplicity J f) : ℕ) : ℝ)) *
        (1 - (mckayWormaldCloseSwitchingDelta L k : ℝ) /
          (2 * ((M - mckayWormaldMultigraphEdgeCount H -
            mckayWormaldMultigraphEdgeCount J -
            mckayWormaldCloseSwitchingDeltaPrime L k : ℕ) : ℝ))) ^
          mckayWormaldMultigraphEdgeCount J ≤
      (Fintype.card
        (mckayWormaldGraphClass L
          (mckayWormaldMultigraphAdd H J) k) : ℝ) /
        (Fintype.card (mckayWormaldGraphClass L H k) : ℝ) := by
  have hHsupport (l : List (mckayWormaldPrescribedEdge n))
      (hp : l <+: mckayWormaldCanonicalEdgeList J) :
      mckayWormaldMultigraphSupportedBy (mckayWormaldEdgeFold H l) L := by
    intro u v huv
    apply hfullSupport
    have hmono (a : ℕ) (t : List (mckayWormaldPrescribedEdge n)) :
        a ≤ List.foldl (fun x e => x +
          (mckayWormaldPrescribedEdgeMultigraph e).multiplicity u v) a t := by
      induction t generalizing a with
      | nil => exact le_rfl
      | cons e t ih =>
        exact le_trans (Nat.le_add_right _ _) (ih _)
    obtain ⟨t, ht⟩ := hp
    have hfull := congrArg (fun G : MckayWormaldMultigraph (Fin n) =>
        G.multiplicity u v) (mckayWormaldEdgeFold_canonical_eq_add H J)
    rw [← ht, mckayWormaldEdgeFold_multiplicity, List.foldl_append] at hfull
    have hle := hmono
      (List.foldl (fun x e => x +
        (mckayWormaldPrescribedEdgeMultigraph e).multiplicity u v)
        (H.multiplicity u v) l) t
    rw [hfull] at hle
    rw [mckayWormaldEdgeFold_multiplicity] at huv
    omega
  have hKsupport (l : List (mckayWormaldPrescribedEdge n))
      (e : mckayWormaldPrescribedEdge n)
      (hp : l ++ [e] <+: mckayWormaldCanonicalEdgeList J) :
      mckayWormaldMultigraphSupportedBy
        (mckayWormaldMultigraphAdd (mckayWormaldEdgeFold H l)
          (mckayWormaldPrescribedEdgeMultigraph e)) L := by
    rw [← mckayWormaldEdgeFold_append_singleton]
    exact hHsupport (l ++ [e]) hp
  have hprefixCount (l : List (mckayWormaldPrescribedEdge n))
      (hp : l <+: mckayWormaldCanonicalEdgeList J) :
      mckayWormaldMultigraphEdgeCount (mckayWormaldEdgeFold H l) ≤
        mckayWormaldMultigraphEdgeCount H + mckayWormaldMultigraphEdgeCount J := by
    have hlen := hp.length_le
    rw [mckayWormaldCanonicalEdgeList_length] at hlen
    rw [mckayWormaldEdgeFold_edgeCount]
    omega
  have hbound (l : List (mckayWormaldPrescribedEdge n))
      (hp : l <+: mckayWormaldCanonicalEdgeList J) :
      mckayWormaldMultigraphEdgeCount (mckayWormaldEdgeFold H l) +
        mckayWormaldCloseSwitchingDeltaPrime L k < M := by
    have := hprefixCount l hp
    omega
  have hcorrection (l : List (mckayWormaldPrescribedEdge n))
      (hp : l <+: mckayWormaldCanonicalEdgeList J) :
      mckayWormaldCloseSwitchingDelta L k ≤
        2 * (M - mckayWormaldMultigraphEdgeCount (mckayWormaldEdgeFold H l) -
          mckayWormaldCloseSwitchingDeltaPrime L k) := by
    have := hprefixCount l hp
    omega
  by_cases hbad : ∃ v, k v - mckayWormaldMultigraphDegree H v <
      mckayWormaldMultigraphDegree J v
  · obtain ⟨v, hv⟩ := hbad
    have hz : (∏ w, (k w - mckayWormaldMultigraphDegree H w).descFactorial
        (mckayWormaldMultigraphDegree J w) : ℕ) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ v) (Nat.descFactorial_eq_zero_iff_lt.mpr hv)
    rw [hz]
    simp only [Nat.cast_zero, zero_div, zero_mul]
    exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  push Not at hbad
  have hb := hbound _ (List.prefix_refl (mckayWormaldCanonicalEdgeList J))
  have hc := hcorrection _ (List.prefix_refl (mckayWormaldCanonicalEdgeList J))
  rw [mckayWormaldEdgeFold_edgeCount, mckayWormaldCanonicalEdgeList_length] at hb hc
  have hs := hHsupport _ (List.prefix_refl (mckayWormaldCanonicalEdgeList J))
  rw [mckayWormaldEdgeFold_canonical_eq_add] at hs
  by_cases hzero : mckayWormaldMultigraphEdgeCount J ≠ 0 ∧
      ¬ mckayWormaldCloseSwitchingDelta L k <
        2 * (M - mckayWormaldMultigraphEdgeCount H -
          mckayWormaldMultigraphEdgeCount J - mckayWormaldCloseSwitchingDeltaPrime L k)
  · have heq : mckayWormaldCloseSwitchingDelta L k =
        2 * (M - mckayWormaldMultigraphEdgeCount H -
          mckayWormaldMultigraphEdgeCount J - mckayWormaldCloseSwitchingDeltaPrime L k) := by
      omega
    have hr : 0 < M - mckayWormaldMultigraphEdgeCount H -
        mckayWormaldMultigraphEdgeCount J - mckayWormaldCloseSwitchingDeltaPrime L k := by
      omega
    have hfactor : (1 : ℝ) - (mckayWormaldCloseSwitchingDelta L k : ℝ) /
        (2 * (M - mckayWormaldMultigraphEdgeCount H -
          mckayWormaldMultigraphEdgeCount J -
            mckayWormaldCloseSwitchingDeltaPrime L k : ℕ)) = 0 := by
      rw [heq, Nat.cast_mul, Nat.cast_ofNat]
      have hrR : (0 : ℝ) < (M - mckayWormaldMultigraphEdgeCount H -
          mckayWormaldMultigraphEdgeCount J -
            mckayWormaldCloseSwitchingDeltaPrime L k : ℕ) := by exact_mod_cast hr
      rw [div_self (by positivity), sub_self]
    rw [hfactor, zero_pow hzero.1, mul_zero]
    exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hcard : ∀ l : List (mckayWormaldPrescribedEdge n),
      l <+: mckayWormaldCanonicalEdgeList J →
      0 < Fintype.card (mckayWormaldGraphClass L (mckayWormaldEdgeFold H l) k) := by
    by_cases hj : mckayWormaldMultigraphEdgeCount J = 0
    · intro l hp
      have hlen := hp.length_le
      rw [mckayWormaldCanonicalEdgeList_length, hj] at hlen
      have hl : l = [] := List.length_eq_zero_iff.mp (by omega)
      subst l
      exact hsource
    · have hstrict : mckayWormaldCloseSwitchingDelta L k <
          2 * (M - mckayWormaldMultigraphEdgeCount H -
            mckayWormaldMultigraphEdgeCount J -
              mckayWormaldCloseSwitchingDeltaPrime L k) := by tauto
      have hcapacity : ∀ v, mckayWormaldMultigraphDegree H v +
          mckayWormaldMultigraphDegree J v ≤ k v := by
        obtain ⟨p⟩ := Fintype.card_pos_iff.mp hsource
        intro v
        have hdeg := mckayWormaldGraphClass_degree_le
          (hHsupport [] List.nil_prefix) p v
        have := hbad v
        change mckayWormaldMultigraphDegree H v ≤ k v at hdeg
        omega
      exact mckayWormaldGraphClass_canonicalPrefix_card_pos
        L H J k M hport hg hcapacity hs hb hstrict hsource

  have hend :=
    mckayWormaldMixedEdgeLowerChainFactor_canonical_ge_endpoint
      L k M H J hbound hcorrection
  have hstep : ∀ (l : List (mckayWormaldPrescribedEdge n))
      (e : mckayWormaldPrescribedEdge n),
      l ++ [e] <+: mckayWormaldCanonicalEdgeList J →
      mckayWormaldEdgeFold H (l ++ [e]) =
        mckayWormaldMultigraphAdd (mckayWormaldEdgeFold H l)
          (mckayWormaldPrescribedEdgeMultigraph e) :=
    fun l e _ => mckayWormaldEdgeFold_append_singleton H l e
  have hratio :=
    mckayWormaldGraphClass_add_mixedEdgeChain_ratio_ge_lemma35
      L k M (fun l => mckayWormaldEdgeFold H l)
        (mckayWormaldCanonicalEdgeList J)
      hport hg hstep hHsupport hKsupport hbound hcorrection hcard
  rw [mckayWormaldEdgeFold_canonical_eq_add] at hratio
  have hnil : mckayWormaldEdgeFold H [] = H := by
    rfl
  rw [hnil] at hratio
  exact le_trans hend hratio

theorem mckayWormaldPrescribedCellProduct_eq_addedMultiplicityFactor
    {n : ℕ} (H J : MckayWormaldMultigraph (Fin n)) :
    ((∏ f : mckayWormaldPrescribedEdge n,
      (mckayWormaldPrescribedEdgeCellMultiplicity (mckayWormaldMultigraphAdd H J) f).descFactorial
        (mckayWormaldPrescribedEdgeCellMultiplicity J f) : ℕ) : ℝ) =
      mckayWormaldAddedMultiplicityFactor H J := by
  rw [Nat.cast_prod]
  change (∏ f : Fin n ⊕ mckayWormaldNonloopCellPair n, _) = _
  rw [Fintype.prod_sum_type]
  simp only [mckayWormaldPrescribedEdgeCellMultiplicity,
    mckayWormaldPrescribedEdgeCellEndpoints]
  unfold mckayWormaldAddedMultiplicityFactor
  congr 1
  exact mckayWormaldNonloopCellPair_prod_eq_nested
    (fun u v => (((mckayWormaldMultigraphAdd H J).multiplicity u v).descFactorial
      (J.multiplicity u v) : ℝ))

theorem mckayWormaldGraphClass_ratio_le_mainTerm_mul_one_add
    {n : ℕ} (L : MckayWormaldSupportGraph (Fin n))
    (k : Fin n → ℕ) (M : ℕ) (H J : MckayWormaldMultigraph (Fin n))
    (hport : Fintype.card (mckayWormaldPort k) = 2 * M)
    (hg : 1 ≤ mckayWormaldDegreeMaximum k)
    (hs : mckayWormaldMultigraphSupportedBy (mckayWormaldMultigraphAdd H J) L)
    (hM : 0 < M)
    (hmass : 2 * (mckayWormaldMultigraphEdgeCount H +
      mckayWormaldLoopUpperCollisionScale L k +
      mckayWormaldMultigraphEdgeCount J) ≤ M)
    (hproduct : 2 * mckayWormaldLoopUpperCollisionScale L k *
      mckayWormaldMultigraphEdgeCount J ≤ M) :
    (Fintype.card (mckayWormaldGraphClass L (mckayWormaldMultigraphAdd H J) k) : ℝ) /
      (Fintype.card (mckayWormaldGraphClass L H k) : ℝ) ≤
    mckayWormaldGraphClassRatioMainTerm H J k *
      (1 + 4 * ((mckayWormaldLoopUpperCollisionScale L k : ℝ) *
        (mckayWormaldMultigraphEdgeCount J : ℝ)) / M) := by
  have hgamma : 0 < mckayWormaldLoopUpperCollisionScale L k := by
    unfold mckayWormaldLoopUpperCollisionScale
    omega
  have hendpoint : mckayWormaldMultigraphEdgeCount H +
      mckayWormaldMultigraphEdgeCount J +
      mckayWormaldLoopUpperCollisionScale L k < M := by omega
  have hupper := mckayWormaldGraphClass_add_canonicalChain_ratio_le_endpoint
    L k M H J hport hg hs hendpoint
  rw [mckayWormaldPrescribedCellProduct_eq_addedMultiplicityFactor] at hupper
  have hhalf : (∑ v, k v) / 2 = M := by
    simp [mckayWormaldPort, Fintype.card_sigma] at hport
    omega
  let A : ℝ := ∏ v, ((k v - mckayWormaldMultigraphDegree H v).descFactorial
    (mckayWormaldMultigraphDegree J v) : ℝ)
  let P : ℝ := 2 ^ (mckayWormaldMultigraphLoopCount J + mckayWormaldMultigraphEdgeCount J)
  let C := mckayWormaldAddedMultiplicityFactor H J
  let F : ℝ := (M - mckayWormaldMultigraphEdgeCount H).descFactorial
    (mckayWormaldMultigraphEdgeCount J)
  let U : ℝ := mckayWormaldMixedUpperResidualProduct L k M H []
    (mckayWormaldCanonicalEdgeList J)
  have hF : F ≠ 0 := by
    have hp : 0 < (M - mckayWormaldMultigraphEdgeCount H).descFactorial
        (mckayWormaldMultigraphEdgeCount J) := Nat.descFactorial_pos.mpr (by omega)
    exact ne_of_gt (show 0 < F by
      dsimp [F]
      exact_mod_cast hp)
  have hmain : mckayWormaldGraphClassRatioMainTerm H J k = A / (P*F*C) := by
    simp [mckayWormaldGraphClassRatioMainTerm, hhalf, A, P, F, C]
  have hfactor : A / (P*F*C) * (F/U) = A / (P*U*C) := by
    simp only [div_eq_mul_inv, mul_inv_rev]
    calc
      A * (C⁻¹ * (F⁻¹ * P⁻¹)) * (F * U⁻¹) =
        A * (C⁻¹ * (U⁻¹ * P⁻¹)) * (F⁻¹ * F) := by ring
      _ = _ := by rw [inv_mul_cancel₀ hF, mul_one]
  have hmainNonneg : 0 ≤ mckayWormaldGraphClassRatioMainTerm H J k := by
    unfold mckayWormaldGraphClassRatioMainTerm mckayWormaldAddedMultiplicityFactor
    positivity
  have herr := mckayWormald_descFactorial_div_mixedUpperResidualProduct_sub_one_le_div
    L k M H J hM hmass hproduct
  have hratio : F/U ≤ 1 + 4 * ((mckayWormaldLoopUpperCollisionScale L k : ℝ) *
      (mckayWormaldMultigraphEdgeCount J : ℝ)) / M := by
    change F/U - 1 ≤ _ at herr
    linarith
  have hu : (Fintype.card (mckayWormaldGraphClass L (mckayWormaldMultigraphAdd H J) k) : ℝ) /
      (Fintype.card (mckayWormaldGraphClass L H k) : ℝ) ≤ A/(P*U*C) := by
    simpa [A, P, U, C, Nat.cast_prod] using hupper
  rw [← hfactor, ← hmain] at hu
  exact le_trans hu (mul_le_mul_of_nonneg_left hratio hmainNonneg)

theorem mckayWormaldGraphClass_mainTerm_mul_one_sub_le_ratio
    {n : ℕ} (L : MckayWormaldSupportGraph (Fin n))
    (k : Fin n → ℕ) (M : ℕ) (H J : MckayWormaldMultigraph (Fin n))
    (hport : Fintype.card (mckayWormaldPort k) = 2 * M)
    (hg : 1 ≤ mckayWormaldDegreeMaximum k)
    (hs : mckayWormaldMultigraphSupportedBy (mckayWormaldMultigraphAdd H J) L)
    (hsource : 0 < Fintype.card (mckayWormaldGraphClass L H k))
    (hM : 0 < M)
    (hmass : 2 * (mckayWormaldMultigraphEdgeCount H +
      mckayWormaldMultigraphEdgeCount J +
      mckayWormaldCloseSwitchingDeltaPrime L k) ≤ M)
    (hD : mckayWormaldCloseSwitchingDelta L k ≤ M) :
    mckayWormaldGraphClassRatioMainTerm H J k *
      (1 - (mckayWormaldCloseSwitchingDelta L k : ℝ) *
        (mckayWormaldMultigraphEdgeCount J : ℝ) / M) ≤
    (Fintype.card (mckayWormaldGraphClass L (mckayWormaldMultigraphAdd H J) k) : ℝ) /
      (Fintype.card (mckayWormaldGraphClass L H k) : ℝ) := by
  have hendpoint : mckayWormaldMultigraphEdgeCount H +
      mckayWormaldMultigraphEdgeCount J +
      mckayWormaldCloseSwitchingDeltaPrime L k < M := by omega
  have hcorrection : mckayWormaldCloseSwitchingDelta L k ≤
      2 * (M - mckayWormaldMultigraphEdgeCount H -
        mckayWormaldMultigraphEdgeCount J - mckayWormaldCloseSwitchingDeltaPrime L k) := by
    omega
  have hlower := mckayWormaldGraphClass_add_canonicalChain_ratio_ge_endpoint
    L k M H J hport hg hs hendpoint hcorrection hsource
  rw [mckayWormaldPrescribedCellProduct_eq_addedMultiplicityFactor] at hlower
  have hhalf : (∑ v, k v) / 2 = M := by
    simp [mckayWormaldPort, Fintype.card_sigma] at hport
    omega
  let A : ℝ := ∏ v, ((k v - mckayWormaldMultigraphDegree H v).descFactorial
    (mckayWormaldMultigraphDegree J v) : ℝ)
  let P : ℝ := 2 ^ (mckayWormaldMultigraphLoopCount J + mckayWormaldMultigraphEdgeCount J)
  let C := mckayWormaldAddedMultiplicityFactor H J
  let F : ℝ := (M - mckayWormaldMultigraphEdgeCount H).descFactorial
    (mckayWormaldMultigraphEdgeCount J)
  let V : ℝ := (M - mckayWormaldMultigraphEdgeCount H - 1).descFactorial
    (mckayWormaldMultigraphEdgeCount J)
  let B : ℝ := 1 - (mckayWormaldCloseSwitchingDelta L k : ℝ) /
    (2 * (M - mckayWormaldMultigraphEdgeCount H -
      mckayWormaldMultigraphEdgeCount J - mckayWormaldCloseSwitchingDeltaPrime L k : ℕ))
  have hF : F ≠ 0 := by
    have hp : 0 < (M - mckayWormaldMultigraphEdgeCount H).descFactorial
        (mckayWormaldMultigraphEdgeCount J) := Nat.descFactorial_pos.mpr (by omega)
    exact ne_of_gt (show 0 < F by
      dsimp [F]
      exact_mod_cast hp)
  have hmain : mckayWormaldGraphClassRatioMainTerm H J k = A / (P * F * C) := by
    simp [mckayWormaldGraphClassRatioMainTerm, hhalf, A, P, F, C]
  have hfactor : A / (P * F * C) * (F / V) = A / (P * V * C) := by
    simp only [div_eq_mul_inv, mul_inv_rev]
    calc
      A * (C⁻¹ * (F⁻¹ * P⁻¹)) * (F * V⁻¹) =
        A * (C⁻¹ * (V⁻¹ * P⁻¹)) * (F⁻¹ * F) := by ring
      _ = _ := by rw [inv_mul_cancel₀ hF, mul_one]
  have hmainNonneg : 0 ≤ mckayWormaldGraphClassRatioMainTerm H J k := by
    unfold mckayWormaldGraphClassRatioMainTerm mckayWormaldAddedMultiplicityFactor
    positivity
  have herr := mckayWormald_lowerNormalizedFactor_ge_one_sub_div M
    (mckayWormaldMultigraphEdgeCount H) (mckayWormaldMultigraphEdgeCount J)
    (mckayWormaldCloseSwitchingDelta L k) (mckayWormaldCloseSwitchingDeltaPrime L k)
    hM hmass hD
  have hmul := mul_le_mul_of_nonneg_left herr hmainNonneg
  change _ ≤ mckayWormaldGraphClassRatioMainTerm H J k *
    ((F / V) * B ^ mckayWormaldMultigraphEdgeCount J) at hmul
  rw [hmain, ← mul_assoc, hfactor] at hmul
  have hl : A / (P * V * C) * B ^ mckayWormaldMultigraphEdgeCount J ≤
      (Fintype.card (mckayWormaldGraphClass L (mckayWormaldMultigraphAdd H J) k) : ℝ) /
        (Fintype.card (mckayWormaldGraphClass L H k) : ℝ) := by
    simp only [Nat.cast_prod] at hlower
    exact hlower
  rw [← hmain] at hmul
  exact le_trans hmul hl

theorem mckayWormaldGraphClass_exists_relativeError
    {n : ℕ} (L : MckayWormaldSupportGraph (Fin n))
    (k : Fin n → ℕ) (M : ℕ) (H J : MckayWormaldMultigraph (Fin n))
    (hport : Fintype.card (mckayWormaldPort k) = 2 * M)
    (hg : 1 ≤ mckayWormaldDegreeMaximum k)
    (hs : mckayWormaldMultigraphSupportedBy (mckayWormaldMultigraphAdd H J) L)
    (hsource : 0 < Fintype.card (mckayWormaldGraphClass L H k))
    (hM : 0 < M)
    (hmass : 2 * (mckayWormaldMultigraphEdgeCount H +
      mckayWormaldLoopUpperCollisionScale L k +
      mckayWormaldMultigraphEdgeCount J) ≤ M)
    (hproduct : 2 * mckayWormaldLoopUpperCollisionScale L k *
      mckayWormaldMultigraphEdgeCount J ≤ M) :
    ∃ r : ℝ,
      (Fintype.card (mckayWormaldGraphClass L (mckayWormaldMultigraphAdd H J) k) : ℝ) /
        (Fintype.card (mckayWormaldGraphClass L H k) : ℝ) =
          mckayWormaldGraphClassRatioMainTerm H J k * (1 + r) ∧
      |r| ≤ 4 * ((mckayWormaldLoopUpperCollisionScale L k : ℝ) *
        (mckayWormaldMultigraphEdgeCount J : ℝ)) / M := by
  have hprime : mckayWormaldCloseSwitchingDeltaPrime L k ≤
      mckayWormaldLoopUpperCollisionScale L k := by
    unfold mckayWormaldCloseSwitchingDeltaPrime mckayWormaldLoopUpperCollisionScale
    have hsub : mckayWormaldDegreeMaximum k + mckayWormaldSupportDegreeMaximum L - 1 ≤
        mckayWormaldDegreeMaximum k + mckayWormaldSupportDegreeMaximum L := Nat.sub_le _ _
    have hm := Nat.mul_le_mul_left (mckayWormaldDegreeMaximum k) hsub
    nlinarith
  have hdelta := mckayWormaldCloseSwitchingDelta_le_loopUpperCollisionScale L k
  have hu := mckayWormaldGraphClass_ratio_le_mainTerm_mul_one_add
    L k M H J hport hg hs hM hmass hproduct
  have hl := mckayWormaldGraphClass_mainTerm_mul_one_sub_le_ratio
    L k M H J hport hg hs hsource hM (by omega) (by omega)
  let q : ℝ := (Fintype.card
      (mckayWormaldGraphClass L (mckayWormaldMultigraphAdd H J) k) : ℝ) /
    (Fintype.card (mckayWormaldGraphClass L H k) : ℝ)
  let a := mckayWormaldGraphClassRatioMainTerm H J k
  let d : ℝ := (mckayWormaldCloseSwitchingDelta L k : ℝ) *
    (mckayWormaldMultigraphEdgeCount J : ℝ) / M
  let e : ℝ := 4 * ((mckayWormaldLoopUpperCollisionScale L k : ℝ) *
    (mckayWormaldMultigraphEdgeCount J : ℝ)) / M
  have ha : 0 ≤ a := by
    dsimp [a]
    unfold mckayWormaldGraphClassRatioMainTerm mckayWormaldAddedMultiplicityFactor
    positivity
  have hq : 0 ≤ q := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have he : 0 ≤ e := by dsimp [e]; positivity
  have hde : d ≤ e := by
    have hd4 : (mckayWormaldCloseSwitchingDelta L k : ℝ) ≤
        4 * (mckayWormaldLoopUpperCollisionScale L k : ℝ) := by
      exact_mod_cast (show mckayWormaldCloseSwitchingDelta L k ≤
        4 * mckayWormaldLoopUpperCollisionScale L k by omega)
    dsimp [d, e]
    rw [← mul_assoc]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right hd4 (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
  change q ≤ a * (1 + e) at hu
  change a * (1 - d) ≤ q at hl
  change ∃ r : ℝ, q = a * (1 + r) ∧ |r| ≤ e
  by_cases hz : a = 0
  · refine ⟨0, ?_, ?_⟩
    · rw [hz] at hu ⊢
      simp only [zero_mul] at hu ⊢
      exact le_antisymm hu hq
    · simp only [abs_zero]
      exact he
  have hap : 0 < a := lt_of_le_of_ne ha (Ne.symm hz)
  refine ⟨q / a - 1, ?_, ?_⟩
  · field_simp
    ring
  · apply abs_le.mpr
    constructor
    · have hlo : 1 - d ≤ q / a := (le_div_iff₀ hap).mpr (by nlinarith [hl])
      linarith
    · have hhi : q / a ≤ 1 + e := (div_le_iff₀ hap).mpr (by nlinarith [hu])
      linarith

end
end
end Games.FeigeKilian
