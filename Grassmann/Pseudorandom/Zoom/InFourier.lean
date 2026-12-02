import Grassmann.HGraph.ZoomIn
import Grassmann.Pseudorandom.Fourier.Level

/-!
# Zoom-in densities of Fourier levels

The Fourier form of the character-level zoom-in calculation behind Lemma 3.12 of
Khot–Minzer–Safra, *Pseudorandom sets in Grassmann graph have near-perfect expansion* (ECCC
TR18-006): zooming into one Fourier level keeps exactly those frequency tuples whose tail
coordinates vanish. Consequently the Fourier coefficients of a zoom-in density are the ambient
coefficients with zero tail, and zooming in commutes with projection onto a Fourier level.
-/

noncomputable section

namespace Grassmann.Pseudorandom

open Boolean

universe u

/-- Appending a zero tail to a frequency tuple does not change its span. -/
theorem span_range_append_zero_frequency {r n : ℕ} {V : Type u}
    [AddCommGroup V] [Module F2 V] (S : Fin r → V) :
    Submodule.span F2 (Set.range (Fin.append S (fun _ : Fin n => 0))) =
      Submodule.span F2 (Set.range S) := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro v ⟨j, rfl⟩
    refine Fin.addCases (fun i => ?_) (fun i => ?_) j
    · simpa using (Submodule.subset_span ⟨i, rfl⟩ : S i ∈ Submodule.span F2 (Set.range S))
    · simp
  · apply Submodule.span_le.mpr
    rintro v ⟨i, rfl⟩
    exact Submodule.subset_span ⟨Fin.castAdd n i, by simp⟩

/-- Appending a zero tail to a frequency tuple preserves its Fourier rank. -/
@[simp] theorem frequencyRank_append_zero {r n : ℕ} {V : Type u}
    [AddCommGroup V] [Module F2 V] (S : Fin r → V) :
    frequencyRank (Fin.append S (fun _ : Fin n => 0)) = frequencyRank S := by
  unfold frequencyRank
  rw [span_range_append_zero_frequency S]

/--
Rank-`i` prefix frequency tuples are equivalent to rank-`i` full frequency tuples
whose tail is zero.
-/
def prefixFrequencyTailZeroEquiv (r n i : ℕ) (V : Type u)
    [AddCommGroup V] [Module F2 V] :
    {S : Fin r → V // frequencyRank S = i} ≃
      {T : {T : Fin (r + n) → V // frequencyRank T = i} //
        ∀ j : Fin n, tailFrequency r n T.1 j = 0} where
  toFun S :=
    ⟨⟨Fin.append S.1 (fun _ : Fin n => 0), by simp [S.2]⟩, by
      intro j
      simp [tailFrequency]⟩
  invFun T :=
    ⟨prefixFrequency r n T.1.1, by
      have happend :
          Fin.append (prefixFrequency r n T.1.1) (fun _ : Fin n => 0) = T.1.1 := by
        ext k
        refine Fin.addCases (fun j => ?_) (fun j => ?_) k
        · simp [prefixFrequency]
        · simpa [tailFrequency] using (T.2 j).symm
      have hrank_append :
          frequencyRank (Fin.append (prefixFrequency r n T.1.1) (fun _ : Fin n => 0)) = i := by
        rw [happend]
        exact T.1.2
      rw [← frequencyRank_append_zero (n := n) (S := prefixFrequency r n T.1.1)]
      exact hrank_append⟩
  left_inv S := by
    apply Subtype.ext
    simp
  right_inv T := by
    apply Subtype.ext
    apply Subtype.ext
    change Fin.append (prefixFrequency r n T.1.1) (fun _ : Fin n => 0) = T.1.1
    ext k
    refine Fin.addCases (fun j => ?_) (fun j => ?_) k
    · simp [prefixFrequency]
    · simpa [tailFrequency] using (T.2 j).symm

/--
Pointwise formula for the zoom-in density of one Fourier level.  This is the
direct finite-character expansion behind the left-to-right direction of
TR18-006 Lemma 3.12.
-/
theorem zoomInDensity_fourierLevel_apply {r n i : ℕ} {V : Type u}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (B : Pairing V) (hB : PairingOrthogonal B)
    (F : HVertex (Fin (r + n)) V → ℝ) (x : HVertex (Fin r) V) :
    zoomInDensity (r := r) (n := n) (V := V) (fourierLevel B F i) x =
      ∑ T : {T : Fin (r + n) → V // frequencyRank T = i},
        fourierCoeff B F T.1 *
          (if ∀ j : Fin n, tailFrequency r n T.1 j = 0 then
            hCharacter B (prefixFrequency r n T.1) x
          else
            0) := by
  classical
  change zoomInDensity (r := r) (n := n) (V := V)
      (hCharacterCombination B
        (fun T : {T : Fin (r + n) → V // frequencyRank T = i} => fourierCoeff B F T.1)
        (fun T : {T : Fin (r + n) → V // frequencyRank T = i} => T.1)) x =
    ∑ T : {T : Fin (r + n) → V // frequencyRank T = i},
      fourierCoeff B F T.1 *
        (if ∀ j : Fin n, tailFrequency r n T.1 j = 0 then
          hCharacter B (prefixFrequency r n T.1) x
        else
          0)
  exact zoomInDensity_hCharacterCombination B hB
    (fun T : {T : Fin (r + n) → V // frequencyRank T = i} => fourierCoeff B F T.1)
    (fun T : {T : Fin (r + n) → V // frequencyRank T = i} => T.1) x

/--
Reindexed form of `zoomInDensity_fourierLevel_apply`: only zero-tail frequencies
survive, so the result is a prefix-frequency character combination.
-/
theorem zoomInDensity_fourierLevel_apply_reindex {r n i : ℕ} {V : Type u}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (B : Pairing V) (hB : PairingOrthogonal B)
    (F : HVertex (Fin (r + n)) V → ℝ) (x : HVertex (Fin r) V) :
    zoomInDensity (r := r) (n := n) (V := V) (fourierLevel B F i) x =
      ∑ S : {S : Fin r → V // frequencyRank S = i},
        fourierCoeff B F (Fin.append S.1 (fun _ : Fin n => 0)) *
          hCharacter B S.1 x := by
  classical
  rw [zoomInDensity_fourierLevel_apply B hB F x]
  let tailZero :
      {T : Fin (r + n) → V // frequencyRank T = i} → Prop :=
    fun T => ∀ j : Fin n, tailFrequency r n T.1 j = 0
  calc
    (∑ T : {T : Fin (r + n) → V // frequencyRank T = i},
      fourierCoeff B F T.1 *
        (if ∀ j : Fin n, tailFrequency r n T.1 j = 0 then
          hCharacter B (prefixFrequency r n T.1) x
        else
          0))
        = ∑ T : {T : {T : Fin (r + n) → V // frequencyRank T = i} // tailZero T},
            fourierCoeff B F T.1.1 *
              hCharacter B (prefixFrequency r n T.1.1) x := by
          simp only [mul_ite, mul_zero]
          rw [← Finset.sum_filter]
          rw [← Finset.sum_subtype_eq_sum_filter]
          have hfinset :
              Finset.subtype tailZero
                  (Finset.univ : Finset {T : Fin (r + n) → V // frequencyRank T = i}) =
                (Finset.univ : Finset
                  {T : {T : Fin (r + n) → V // frequencyRank T = i} // tailZero T}) := by
            ext T
            simp [tailZero]
          rw [hfinset]
    _ = ∑ S : {S : Fin r → V // frequencyRank S = i},
        fourierCoeff B F (Fin.append S.1 (fun _ : Fin n => 0)) *
          hCharacter B S.1 x := by
          let e := prefixFrequencyTailZeroEquiv r n i V
          let f :
              {T : {T : Fin (r + n) → V // frequencyRank T = i} // tailZero T} → ℝ :=
            fun T => fourierCoeff B F T.1.1 *
              hCharacter B (prefixFrequency r n T.1.1) x
          calc
            (∑ T : {T : {T : Fin (r + n) → V // frequencyRank T = i} // tailZero T},
              fourierCoeff B F T.1.1 *
                hCharacter B (prefixFrequency r n T.1.1) x)
                = ∑ T, f T := by
                  rfl
            _ = ∑ S : {S : Fin r → V // frequencyRank S = i}, f (e S) := by
                  exact (Equiv.sum_comp e f).symm
            _ = ∑ S : {S : Fin r → V // frequencyRank S = i},
                fourierCoeff B F (Fin.append S.1 (fun _ : Fin n => 0)) *
                  hCharacter B S.1 x := by
                  apply Finset.sum_congr rfl
                  intro S _
                  simp [e, f, prefixFrequencyTailZeroEquiv]

/--
Fourier coefficients of a zoom-in density are ambient Fourier coefficients whose
tail frequency is zero.
-/
theorem fourierCoeff_zoomInDensity {r n : ℕ} {V : Type u}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (B : Pairing V) (F : HVertex (Fin (r + n)) V → ℝ) (S : Fin r → V) :
    fourierCoeff B (fun x : HVertex (Fin r) V => zoomInDensity F x) S =
      fourierCoeff B F (Fin.append S (fun _ : Fin n => 0)) := by
  classical
  have : Nonempty (HVertex (Fin r) V) := ⟨fun _ => 0⟩
  have : Nonempty (HVertex (Fin n) V) := ⟨fun _ => 0⟩
  let prodFunction : HVertex (Fin r) V → HVertex (Fin n) V → ℝ := fun x z =>
    F (Fin.append x z) * hCharacter B S x
  have hleft :
      fourierCoeff B (fun x : HVertex (Fin r) V => zoomInDensity F x) S =
        Probability.avg (fun x : HVertex (Fin r) V =>
          Probability.avg (fun z : HVertex (Fin n) V => prodFunction x z)) := by
    unfold fourierCoeff zoomInDensity prodFunction
    apply Probability.avg_eq_of_const
    intro x
    calc
      Probability.avg (fun z : HVertex (Fin n) V => F (Fin.append x z)) * hCharacter B S x
          = hCharacter B S x *
              Probability.avg (fun z : HVertex (Fin n) V => F (Fin.append x z)) := by
            ring
      _ = Probability.avg (fun z : HVertex (Fin n) V =>
            hCharacter B S x * F (Fin.append x z)) := by
            rw [Probability.avg_mul_left]
      _ = Probability.avg (fun z : HVertex (Fin n) V =>
            F (Fin.append x z) * hCharacter B S x) := by
            apply Probability.avg_eq_of_const
            intro z
            ring
  have hright :
      fourierCoeff B F (Fin.append S (fun _ : Fin n => 0)) =
        Probability.avg (fun p : HVertex (Fin r) V × HVertex (Fin n) V =>
          prodFunction p.1 p.2) := by
    unfold fourierCoeff prodFunction
    calc
      Probability.avg (fun y : HVertex (Fin (r + n)) V =>
          F y * hCharacter B (Fin.append S (fun _ : Fin n => 0)) y)
          = Probability.avg (fun p : HVertex (Fin r) V × HVertex (Fin n) V =>
              F (Fin.append p.1 p.2) *
                hCharacter B (Fin.append S (fun _ : Fin n => 0)) (Fin.append p.1 p.2)) := by
            exact (avg_comp_equiv (Fin.appendEquiv r n)
              (fun y : HVertex (Fin (r + n)) V =>
                F y * hCharacter B (Fin.append S (fun _ : Fin n => 0)) y)).symm
      _ = Probability.avg (fun p : HVertex (Fin r) V × HVertex (Fin n) V =>
          F (Fin.append p.1 p.2) * hCharacter B S p.1) := by
            apply Probability.avg_eq_of_const
            intro p
            rw [hCharacter_append]
            simp [hCharacter_zero]
  rw [hleft, hright]
  exact (Probability.avg_prod_eq_avg_avg prodFunction).symm

/--
Zoom-in commutes pointwise with projection onto a Fourier level: the zoom-in density of
`F^{=i}` equals the level-`i` part of the zoom-in density of `F`. This is the Fourier form of the
zoom-in calculation behind Lemma 3.12.
-/
theorem zoomInDensity_fourierLevel_eq_fourierLevel_zoomInDensity_apply
    {r n i : ℕ} {V : Type u}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (B : Pairing V) (hB : PairingOrthogonal B)
    (F : HVertex (Fin (r + n)) V → ℝ) (x : HVertex (Fin r) V) :
    zoomInDensity (r := r) (n := n) (V := V) (fourierLevel B F i) x =
      fourierLevel B (fun y : HVertex (Fin r) V => zoomInDensity F y) i x := by
  classical
  rw [zoomInDensity_fourierLevel_apply_reindex B hB F x]
  rw [fourierLevel_apply]
  apply Finset.sum_congr rfl
  intro S _
  rw [fourierCoeff_zoomInDensity]

/--
Function-valued form of `zoomInDensity_fourierLevel_eq_fourierLevel_zoomInDensity_apply`.
-/
theorem zoomInDensity_fourierLevel_eq_fourierLevel_zoomInDensity
    {r n i : ℕ} {V : Type u}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (B : Pairing V) (hB : PairingOrthogonal B)
    (F : HVertex (Fin (r + n)) V → ℝ) :
    (fun x : HVertex (Fin r) V =>
      zoomInDensity (r := r) (n := n) (V := V) (fourierLevel B F i) x) =
      fourierLevel B (fun y : HVertex (Fin r) V => zoomInDensity F y) i := by
  funext x
  exact zoomInDensity_fourierLevel_eq_fourierLevel_zoomInDensity_apply B hB F x

end Grassmann.Pseudorandom
