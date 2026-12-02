import PCP.GoldreichSudan.Lemma56.Regular.Composition
import PCP.GoldreichSudan.Lemma56.Regular.ConcreteData

/-!
# Lemma 5.6: the regular verifier as a linear inner verifier

This file assembles the regular verifier of Lemma 5.6 of Goldreich–Sudan (built on the
Arora–Lund–Motwani–Sudan–Szegedy (ALMSS) verifier) into a `LinearInnerVerifier` with distance
`1/2` and soundness constant `10⁻⁶`, proves that a low-rejection oracle is close to the canonical
proof of one satisfying message both in relative distance and on the queried positions, and
composes it with an arbitrary linear inner verifier (`exists_almssRegularConcreteVerifier`).
-/

universe u v

namespace PCP.GoldreichSudan
section

noncomputable section

/-- A solution `(x, y)` of the width-three system `AlmssWidthThreeSat` built from `L` has
`y = almssWidthThreeAuxPositive L x`: the auxiliary table is determined by `x`. -/
theorem AlmssWidthThreeSat.eq_auxPositive
    {F : Type*} [Field F] [Fintype F] {q : ℕ} (hq : 0 < q)
    (L : LinearConditions F q) (x : Fin q → F) (y : Fin q → Fin q → F)
    (h : AlmssWidthThreeSat hq L x y) :
    y = almssWidthThreeAuxPositive L x := by
  cases q with
  | zero => omega
  | succ n =>
      have h' : AlmssWidthThreeSat (Nat.succ_pos n) L x y := by simpa using h
      have hy := (almssWidthThreeSat_iff_aux_eq_and_sat L x y).mp h' |>.1
      rw [hy]
      rfl

set_option maxHeartbeats 4000000 in
/-- The regular ALMSS verifier as a linear inner verifier, assuming `m' ≤ h`, `p + 1 ≤ h` and
`|K| ≥ 10⁵ (d + 1)³`. There are restriction nodes `alpha` such that, for every injective `scalar`
and the stated batch-size bounds, there is a `LinearInnerVerifier` `V` over `F₂` with `p + 3`
queries, distance `1/2` and soundness constant `10⁻⁶`, whose data is
`almssRegularSupportedVerifierData`, with the stated input length, proof length and number of
random strings, such that:

* if `V.rejProb L X ≤ 10⁻⁶`, some satisfying `x` has `V.epsilon L X x ≤ 49 · V.rejProb L X` and
  the queried view of `X` differs from that of the canonical proof of `x` with probability at most
  `49 · V.rejProb L X`;
* for every linear inner verifier `W2` with `p + 3` input blocks of length `ℓ'' · k`, there is a
  composed linear inner verifier with distance `δ₂/2`, soundness constant `10⁻⁶ · γ₂δ₂/6` and the
  composed lengths and randomness. -/
theorem exists_almssRegularConcreteVerifier
    {K : Type} [Field K] [Fintype K] [DecidableEq K]
    [CharP K 2] [Algebra (ZMod 2) K]
    {p ell h m k : ℕ} {H : Finset K}
    (enum : Fin h ≃ H) (levelTag : Fin (mPrime m + 2) ↪ K)
    (blockTag : Fin (p + 1) ↪ H) (Eorig : Fin ell ↪ (Fin m → H))
    (Eaux : (Fin (p * ell) × Fin (p * ell)) ↪ (Fin m → H))
    (hzero : (0 : K) ∈ H) (hone : (1 : K) ∈ H)
    (hq : 0 < p * ell) (b : Module.Basis (Fin k) (ZMod 2) K)
    (hh : 0 < h) (hm : mPrime m ≤ h) (hp : p + 1 ≤ h)
    (nodesTwo : Fin 2 → K) (hnodesTwo : Function.Injective nodesTwo)
    (nodesFirst : Fin (mPrime m + 3) → K)
    (hnodesFirst : Function.Injective nodesFirst)
    (hfield : 100000 * (dParam h m + 1) ^ 3 ≤ Fintype.card K) :
    ∃ alpha : Fin (h - 1 + 2) ↪ K,
      let hEq : h - 1 + 2 = h + 1 := by omega
      let nodesRestrict : Fin (h + 1) → K :=
        fun j => alpha (Fin.cast hEq.symm j)
      let _hnodesRestrict : Function.Injective nodesRestrict :=
        alpha.injective.comp (Fin.cast_injective hEq.symm)
      ∀ (scalar : AlmssAnchoredBatchNode.{u, v} p h m ↪ K)
        (_hcard : Fintype.card (AlmssBatchNode.{u} p h m) ≤ wParam h m)
        (_hfresh : Fintype.card (AlmssBatchNode.{u} p h m) < Fintype.card K),
        ∃ V : LinearInnerVerifier (ZMod 2) p ell (p + 3) (ellPP h m * k)
            (1 / 2) (1 / 1000000),
          V.toLinearInnerVerifierData =
              almssRegularSupportedVerifierData enum levelTag blockTag Eorig Eaux hzero hone hq
                b hh nodesTwo nodesFirst hnodesFirst nodesRestrict _hnodesRestrict scalar _hcard
                  _hfresh ∧
          V.n = Fintype.card (Fin m → K) ∧
          V.N = Fintype.card
            (AlmssSupportedProofAddress levelTag blockTag enum nodesTwo nodesFirst nodesRestrict
              scalar) ∧
          Fintype.card V.Rand =
            Fintype.card (AlmssRegularVerifierRandomness K p h m scalar) ∧
          (∀ (L : LinearConditions (ZMod 2) (p * ell))
            (X : OracleIdx p V.n V.N → Sym (ZMod 2) (ellPP h m * k)),
            V.rejProb L X ≤ 1 / 1000000 →
            ∃ x : Fin p → Sym (ZMod 2) ell,
              L.Sat (flatten x) ∧
              V.epsilon L X x ≤ 49 * V.rejProb L X ∧
              Probability.eventProb (fun R : V.Rand =>
                (fun s : Fin (p + 3) => X (V.query L R s)) ≠
                  fun s : Fin (p + 3) => (V.canonical L x) (V.query L R s)) ≤
                49 * V.rejProb L X) ∧
          ∀ {p'' ell'' : ℕ} {delta2 gamma2 : ℝ}
            (W2 : LinearInnerVerifier (ZMod 2) (p + 3) (ellPP h m * k)
              p'' ell'' delta2 gamma2),
            0 < ellPP h m * k →
            ∃ W : LinearInnerVerifier (ZMod 2) p ell p'' ell''
                ((1 / 2) * delta2) ((1 / 1000000) * gamma2 * delta2 / 6),
              W.n = V.n * W2.n ∧
              W.N = V.N * W2.n + Fintype.card V.Rand * W2.N ∧
              Fintype.card W.Rand = Fintype.card V.Rand * Fintype.card W2.Rand := by
  classical
  obtain ⟨alpha, hdata⟩ :=
    exists_almssRegularConcreteData_sameWitness_of_lowRejection enum levelTag blockTag Eorig Eaux
      hzero hone hq b hh hm hp nodesTwo hnodesTwo nodesFirst hnodesFirst hfield
  refine ⟨alpha, ?_⟩
  dsimp only
  let hEq : h - 1 + 2 = h + 1 := by omega
  let nodesRestrict : Fin (h + 1) → K :=
    fun j => alpha (Fin.cast hEq.symm j)
  let hnodesRestrict : Function.Injective nodesRestrict :=
    alpha.injective.comp (Fin.cast_injective hEq.symm)
  intro scalar hcard hfresh
  let D := almssRegularSupportedVerifierData enum levelTag blockTag Eorig Eaux hzero hone hq b hh
    nodesTwo nodesFirst hnodesFirst nodesRestrict hnodesRestrict scalar hcard hfresh
  obtain ⟨hn, hN, hEdist, hcomplete, hlow⟩ := hdata scalar hcard hfresh
  have haugmented : ∀ (L : LinearConditions (ZMod 2) (p * ell))
      (X : OracleIdx p D.n D.N → Sym (ZMod 2) (ellPP h m * k)),
      (1 / 1000000 : ℝ) * min ((1 / 2 : ℝ) / 2) (D.minEpsilon L X) ≤
        D.rejProb L X := by
    intro L X
    by_cases hrej : D.rejProb L X ≤ 1 / 1000000
    · obtain ⟨x, y, P, hsat, hP, hdist, hwidth, hPmerged⟩ := hlow L X hrej
      have hy : y = almssWidthThreeAuxPositive L (flatten x) :=
        hwidth.eq_auxPositive
      have hPcanonical : P = almssHonestMergedPolynomial H enum blockTag Eorig Eaux hzero hone
          hq L (flatten x) (almssWidthThreeAuxPositive L (flatten x)) levelTag := by
        simpa [hy] using hPmerged
      have hepsilon :=
        almssRegularSupportedVerifierData_epsilon_le_rejection enum levelTag blockTag Eorig Eaux
          hzero hone hq b hh hm hp nodesTwo hnodesTwo nodesFirst hnodesFirst nodesRestrict
          hnodesRestrict scalar hcard hfresh hfield L x X P hP hPcanonical hrej hdist
      have hmin : D.minEpsilon L X ≤ D.epsilon L X x :=
        Finset.inf'_le _ (mem_satTuples.mpr hsat)
      have hr : 0 ≤ D.rejProb L X := Probability.eventProb_nonneg _
      calc
        (1 / 1000000 : ℝ) * min ((1 / 2 : ℝ) / 2) (D.minEpsilon L X) ≤
            (1 / 1000000 : ℝ) * D.minEpsilon L X := by
          gcongr
          exact min_le_right _ _
        _ ≤ (1 / 1000000 : ℝ) * D.epsilon L X x := by gcongr
        _ ≤ (1 / 1000000 : ℝ) * (49 * D.rejProb L X) := by gcongr
        _ ≤ D.rejProb L X := by nlinarith
    · have hrej' : (1 / 1000000 : ℝ) < D.rejProb L X := lt_of_not_ge hrej
      calc
        (1 / 1000000 : ℝ) * min ((1 / 2 : ℝ) / 2) (D.minEpsilon L X) ≤
            (1 / 1000000 : ℝ) * ((1 / 2 : ℝ) / 2) := by
          gcongr
          exact min_le_left _ _
        _ ≤ D.rejProb L X := by
          have : (1 / 1000000 : ℝ) * ((1 / 2 : ℝ) / 2) < D.rejProb L X := by
            norm_num at hrej' ⊢
            linarith
          exact this.le
  let V : LinearInnerVerifier (ZMod 2) p ell (p + 3) (ellPP h m * k)
      (1 / 2) (1 / 1000000) :=
    almssRegularLinearInnerVerifier enum levelTag blockTag Eorig Eaux hzero hone hq b hh nodesTwo
      nodesFirst hnodesFirst nodesRestrict hnodesRestrict scalar hcard hfresh hEdist hcomplete
        haugmented
  have hclose : ∀ (L : LinearConditions (ZMod 2) (p * ell))
      (X : OracleIdx p V.n V.N → Sym (ZMod 2) (ellPP h m * k)),
      V.rejProb L X ≤ 1 / 1000000 →
      ∃ x : Fin p → Sym (ZMod 2) ell,
        L.Sat (flatten x) ∧ V.epsilon L X x ≤ 49 * V.rejProb L X ∧
        Probability.eventProb (fun R : V.Rand =>
          (fun s : Fin (p + 3) => X (V.query L R s)) ≠
            fun s : Fin (p + 3) => (V.canonical L x) (V.query L R s)) ≤
          49 * V.rejProb L X := by
    intro L X hrej
    obtain ⟨x, y, P, hsat, hP, hdist, hwidth, hPmerged⟩ := hlow L X (by
      simpa [V, D, almssRegularLinearInnerVerifier] using hrej)
    have hy : y = almssWidthThreeAuxPositive L (flatten x) :=
      hwidth.eq_auxPositive
    have hPcanonical : P = almssHonestMergedPolynomial H enum blockTag Eorig Eaux hzero hone
        hq L (flatten x) (almssWidthThreeAuxPositive L (flatten x)) levelTag := by
      simpa [hy] using hPmerged
    have hepsilon :=
      almssRegularSupportedVerifierData_epsilon_le_rejection enum levelTag blockTag Eorig Eaux
        hzero hone hq b hh hm hp nodesTwo hnodesTwo nodesFirst hnodesFirst nodesRestrict
        hnodesRestrict scalar hcard hfresh hfield L x X P hP hPcanonical (by
          simpa [V, D, almssRegularLinearInnerVerifier] using hrej) hdist
    have htuple :=
      almssRegularSupportedVerifierData_localBinaryTuple_eventProb_le enum levelTag blockTag Eorig
        Eaux hzero hone hq b hh hm hp nodesTwo nodesFirst hnodesFirst nodesRestrict
        hnodesRestrict scalar hcard hfresh hfield L x X P hP hPcanonical (by
          simpa [V, D, almssRegularLinearInnerVerifier] using hrej) hdist
    refine ⟨x, hsat, ?_, ?_⟩
    · simpa [V, D, almssRegularLinearInnerVerifier] using hepsilon
    · change Probability.eventProb (fun R : D.Rand =>
          (fun s : Fin (p + 3) => X (D.query L R s)) ≠
            fun s : Fin (p + 3) => (D.canonical L x) (D.query L R s)) ≤
          49 * D.rejProb L X
      exact htuple
  refine ⟨V, rfl, ?_, ?_, rfl, hclose, ?_⟩
  · simpa [V, D, almssRegularLinearInnerVerifier] using hn
  · simpa [V, D, almssRegularLinearInnerVerifier] using hN
  · intro p'' ell'' delta2 gamma2 W2 hanswer
    have hsound := almssRegular_composed_augmented_soundness enum levelTag blockTag Eorig Eaux
      hzero hone hq b hh nodesTwo hnodesTwo nodesFirst hnodesFirst nodesRestrict
        hnodesRestrict scalar hcard hfresh hEdist hcomplete haugmented V rfl hclose W2 hanswer
    let W := IVComp.composeWithAugmentedSoundness V W2 hsound
    refine ⟨W, rfl, rfl, ?_⟩
    exact IVComp.data_card_rand V.toLinearInnerVerifierData W2.toLinearInnerVerifierData

end

end
end PCP.GoldreichSudan
