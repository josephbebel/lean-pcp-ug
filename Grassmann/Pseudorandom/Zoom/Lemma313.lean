import Grassmann.Pseudorandom.Fourier.CoeffLinear
import Grassmann.Pseudorandom.Fourier.Inversion
import Grassmann.Pseudorandom.Zoom.LiftOrbit
import Grassmann.Pseudorandom.Zoom.InFourier
import Grassmann.Pseudorandom.Zoom.Levels

/-!
# Lemma 3.13: averaged zoom levels are Fourier levels

Lemma 3.13 of Khot–Minzer–Safra, *Pseudorandom sets in Grassmann graph have near-perfect
expansion* (ECCC TR18-006), identifies the averaged recursive zoom levels with Fourier rank
projections. This file first treats the rank-one case, where the recursive definition reduces to
subtracting the global mean from the zoom-in density, then proves the general statement
(`averageLift_zoomLevel_eq_fourierLevel`) from the beta-weighted decomposition of averaged
zoom-in densities (`averageLift_zoomInDensity_eq_sum_beta_mul_fourierLevel`).
-/

noncomputable section

namespace Grassmann.Pseudorandom


open Grassmann.FullRowRankMap Boolean

universe u

/-- Fourier levels commute with recasting tuple-coordinate length along equality. -/
theorem fourierLevel_recastTupleFunction {m l i : ℕ} {V : Type u}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (h : m = l) (B : Pairing V) (F : HVertex (Fin l) V → ℝ) :
    fourierLevel B (recastTupleFunction h F) i =
      recastTupleFunction h (fourierLevel B F i) := by
  cases h
  rfl

/-- Averaged lifts commute with recasting the target tuple-coordinate length. -/
theorem averageLift_recastTupleFunction_target {κ : Type*} {m l : ℕ} {V : Type u}
    [Fintype κ] [DecidableEq κ] [Fintype V] [AddCommMonoid V] [Module F2 V]
    (h : m = l) (f : HVertex κ V → ℝ) :
    FullRowRankMap.averageLift (κ := κ) (ι := Fin m) (V := V) f =
      recastTupleFunction h
        (FullRowRankMap.averageLift (κ := κ) (ι := Fin l) (V := V) f) := by
  cases h
  rfl

/-- The zero-level averaged-lift case of TR18-006 Lemma 3.13. -/
theorem averageLift_zoomLevel_zero_eq_fourierLevel_zero {n : ℕ} {V : Type u}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (B : Pairing V) (F : HVertex (Fin (0 + n)) V → ℝ) :
    FullRowRankMap.averageLift (κ := Fin 0) (ι := Fin (0 + n)) (V := V)
        (zoomLevel 0 n F) =
      fourierLevel B F 0 := by
  classical
  let sourceDefault : FullRowRankMap (Fin 0) (Fin 0) :=
    finPrefixFullRowRankMap (Nat.zero_le 0)
  let targetDefault : FullRowRankMap (Fin 0) (Fin (0 + n)) :=
    finPrefixFullRowRankMap (Nat.zero_le (0 + n))
  have : Unique (FullRowRankMap (Fin 0) (Fin 0)) := {
    default := sourceDefault
    uniq := fun A => Subsingleton.elim A sourceDefault }
  have : Unique (FullRowRankMap (Fin 0) (Fin (0 + n))) := {
    default := targetDefault
    uniq := fun A => Subsingleton.elim A targetDefault }
  funext x
  rw [fourierLevel_zero_apply]
  simp [FullRowRankMap.averageLift]

/--
The first zoom level is the rank-one Fourier projection of the zoom-in density.
This is the coefficient-level base case for TR18-006 Lemma 3.13.
-/
theorem zoomLevel_one_eq_fourierLevel_zoomInDensity {n : ℕ} {V : Type u}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (B : Pairing V) (hB : PairingOrthogonal B)
    (F : HVertex (Fin (1 + n)) V → ℝ) :
    zoomLevel 1 n F =
      fourierLevel B (fun x : HVertex (Fin 1) V => zoomInDensity F x) 1 := by
  classical
  have : Nonempty V := ⟨0⟩
  apply eq_of_fourierCoeff_eq B hB
  intro T
  have hzoom :
      zoomLevel 1 n F =
        fun x : HVertex (Fin 1) V => zoomInDensity F x - Probability.avg F := by
    funext x
    exact zoomLevel_one F x
  rw [hzoom]
  rw [fourierCoeff_sub B (fun x : HVertex (Fin 1) V => zoomInDensity F x)
    (fun _ : HVertex (Fin 1) V => Probability.avg F) T]
  by_cases hT1 : frequencyRank T = 1
  · rw [fourierCoeff_fourierLevel_of_rank B hB
      (fun x : HVertex (Fin 1) V => zoomInDensity F x) 1 T hT1]
    have hTnonzero : ¬ ∀ i, T i = 0 := by
      intro hzero
      have hT0 : frequencyRank T = 0 :=
        (frequencyRank_eq_zero_iff_forall_eq_zero T).2 hzero
      omega
    rw [fourierCoeff_const_eq_zero_of_not_forall_eq_zero B hB (Probability.avg F) hTnonzero]
    ring
  · have hT0 : frequencyRank T = 0 := by
      have hle : frequencyRank T ≤ 1 := by
        have h := frequencyRank_le_card T
        simpa using h
      omega
    have hzero : ∀ i, T i = 0 :=
      (frequencyRank_eq_zero_iff_forall_eq_zero T).1 hT0
    have hTzero : T = fun _ : Fin 1 => (0 : V) := by
      funext i
      exact hzero i
    rw [fourierCoeff_fourierLevel_eq_zero_of_rank_ne B hB
      (fun x : HVertex (Fin 1) V => zoomInDensity F x) 1 T hT1]
    rw [hTzero]
    rw [fourierCoeff_zeroFrequency]
    rw [fourierCoeff_const_zeroFrequency B hB]
    rw [avg_zoomInDensity]
    ring

/-- Basis-invariance is preserved by taking the zoom-in density. -/
theorem zoomInDensity_basisInvariant {r n : ℕ} {V : Type u}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    {F : HVertex (Fin (r + n)) V → ℝ} (hF : BasisInvariant F) :
    BasisInvariant (fun x : HVertex (Fin r) V => zoomInDensity F x) := by
  intro E x
  let M : FullRowRankMap (Fin r) (Fin r) := ⟨E.toLinearMap, E.injective⟩
  have hzoom := zoomInDensity_basisInvariant_prefix (F := F) hF M x
  have haction :
      tupleLinearEquivAction E x =
        tupleLinearMapAction (M : (Fin r → F2) →ₗ[F2] (Fin r → F2)) x := by
    rfl
  rw [haction]
  exact hzoom

/--
Zooming into `i` coordinates and then into another `r` coordinates is the same
as one zoom-in with an `r + n` coordinate tail.
-/
theorem zoomInDensity_zoomInDensity_apply {i r n : ℕ} {V : Type u}
    [Fintype V] [Nonempty V] (F : HVertex (Fin ((i + r) + n)) V → ℝ)
    (x : HVertex (Fin i) V) :
    zoomInDensity (r := i) (n := r) (V := V)
        (fun y : HVertex (Fin (i + r)) V =>
          zoomInDensity (r := i + r) (n := n) (V := V) F y) x =
      zoomInDensity (r := i) (n := r + n) (V := V)
        (recastTupleFunction (Nat.add_assoc i r n).symm F) x := by
  classical
  unfold zoomInDensity
  rw [← Probability.avg_prod_eq_avg_avg
    (fun y : HVertex (Fin r) V => fun z : HVertex (Fin n) V =>
      F (Fin.append (Fin.append x y) z))]
  rw [← avg_comp_equiv (Fin.appendEquiv r n)
    (fun yz : HVertex (Fin (r + n)) V =>
      recastTupleFunction (Nat.add_assoc i r n).symm F (Fin.append x yz))]
  apply Probability.avg_eq_of_const
  intro yz
  congr 1
  ext j
  simp [finTupleCast, Fin.appendEquiv, Fin.append_assoc]

/--
The top Fourier level of a zoom-in density averages back to the corresponding
ambient Fourier level.
-/
theorem averageLift_fourierLevel_zoomInDensity_eq_fourierLevel
    {i n : ℕ} {V : Type u}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (B : Pairing V) (hB : PairingOrthogonal B)
    {F : HVertex (Fin (i + n)) V → ℝ} (hF : BasisInvariant F) :
    FullRowRankMap.averageLift (κ := Fin i) (ι := Fin (i + n)) (V := V)
        (fourierLevel B (fun x : HVertex (Fin i) V => zoomInDensity F x) i) =
      fourierLevel B F i := by
  classical
  have hG : BasisInvariant (fun x : HVertex (Fin i) V => zoomInDensity F x) :=
    zoomInDensity_basisInvariant hF
  apply eq_of_fourierCoeff_eq B hB
  intro S
  by_cases hS : frequencyRank S = i
  · rcases
      exists_fourierCoeff_averageLift_fourierLevel_eq_fourierCoeff_of_frequencyRank_eq
        B hB hG hS with
      ⟨T₀, _hT₀rank, hspan, hcoeff⟩
    rw [hcoeff]
    rw [fourierCoeff_fourierLevel_of_rank B hB F i S hS]
    rw [fourierCoeff_zoomInDensity]
    have hspanAppend :
        Submodule.span F2 (Set.range (Fin.append T₀ (fun _ : Fin n => (0 : V)))) =
          Submodule.span F2 (Set.range T₀) :=
      span_range_append_zero_frequency T₀
    have hspanFull :
        Submodule.span F2 (Set.range (Fin.append T₀ (fun _ : Fin n => (0 : V)))) =
          Submodule.span F2 (Set.range S) := by
      rw [hspanAppend, hspan]
    exact fourierCoeff_eq_of_span_eq B hF hspanFull
  · rw [FullRowRankMap.fourierCoeff_averageLift_fourierLevel_eq_zero_of_targetRank_ne
      B hB (fun x : HVertex (Fin i) V => zoomInDensity F x) i S hS]
    rw [fourierCoeff_fourierLevel_eq_zero_of_rank_ne B hB F i S hS]

/--
Rank-`j` components of a `k`-coordinate zoom-in density average back to the
ambient rank-`j` component with the beta weight from TR18-006 equation (7).
-/
theorem averageLift_fourierLevel_zoomInDensity_of_le_eq_beta_mul_fourierLevel
    {j k n : ℕ} {V : Type u}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (hjk : j ≤ k) (B : Pairing V) (hB : PairingOrthogonal B)
    {F : HVertex (Fin (k + n)) V → ℝ} (hF : BasisInvariant F) :
    FullRowRankMap.averageLift (κ := Fin k) (ι := Fin (k + n)) (V := V)
        (fourierLevel B (fun x : HVertex (Fin k) V => zoomInDensity F x) j) =
      fun x : HVertex (Fin (k + n)) V =>
        ((beta j k : ℝ) / (beta k k : ℝ)) *
          ((beta k (k + n) : ℝ) / (beta j (k + n) : ℝ)) *
            fourierLevel B F j x := by
  classical
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hjk
  let G : HVertex (Fin (j + t)) V → ℝ :=
    fun y => zoomInDensity (r := j + t) (n := n) (V := V) F y
  have hG : BasisInvariant G :=
    zoomInDensity_basisInvariant hF
  have hsource :
      FullRowRankMap.averageLift (κ := Fin j) (ι := Fin (j + t)) (V := V)
          (fourierLevel B (fun x : HVertex (Fin j) V => zoomInDensity G x) j) =
        fourierLevel B G j :=
    averageLift_fourierLevel_zoomInDensity_eq_fourierLevel B hB hG
  have hdouble :
      (fun x : HVertex (Fin j) V => zoomInDensity G x) =
        fun x : HVertex (Fin j) V =>
          zoomInDensity (r := j) (n := t + n) (V := V)
            (recastTupleFunction (Nat.add_assoc j t n).symm F) x := by
    funext x
    exact zoomInDensity_zoomInDensity_apply F x
  let H : HVertex (Fin j) V → ℝ :=
    fourierLevel B
      (fun x : HVertex (Fin j) V =>
        zoomInDensity (r := j) (n := t + n) (V := V)
          (recastTupleFunction (Nat.add_assoc j t n).symm F) x) j
  have hsourceH :
      FullRowRankMap.averageLift (κ := Fin j) (ι := Fin (j + t)) (V := V) H =
        fourierLevel B G j := by
    rw [← hsource]
    dsimp [H]
    rw [hdouble]
  have hdirect :
      FullRowRankMap.averageLift (κ := Fin j) (ι := Fin (j + (t + n))) (V := V) H =
        fourierLevel B (recastTupleFunction (Nat.add_assoc j t n).symm F) j := by
    dsimp [H]
    exact averageLift_fourierLevel_zoomInDensity_eq_fourierLevel B hB
      (recastTupleFunction_basisInvariant (Nat.add_assoc j t n).symm hF)
  have hdirectTarget :
      FullRowRankMap.averageLift (κ := Fin j) (ι := Fin ((j + t) + n)) (V := V) H =
        fourierLevel B F j := by
    rw [averageLift_recastTupleFunction_target (Nat.add_assoc j t n) H]
    rw [hdirect]
    rw [fourierLevel_recastTupleFunction (Nat.add_assoc j t n).symm B F]
    rw [recastTupleFunction_recastTupleFunction]
    simp
  change FullRowRankMap.averageLift (κ := Fin (j + t)) (ι := Fin ((j + t) + n)) (V := V)
      (fourierLevel B G j) =
    fun x : HVertex (Fin ((j + t) + n)) V =>
      ((beta j (j + t) : ℝ) / (beta (j + t) (j + t) : ℝ)) *
        ((beta (j + t) ((j + t) + n) : ℝ) / (beta j ((j + t) + n) : ℝ)) *
          fourierLevel B F j x
  rw [← hsourceH]
  funext x
  rw [FullRowRankMap.averageLift_averageLift_fin
    (i := j) (r := j + t) (l := (j + t) + n) (V := V) (by omega) H x]
  rw [hdirectTarget]

/--
The averaged lift of a zoom-in density decomposes as the beta-weighted sum of
ambient Fourier levels up to the zoom-in rank.
-/
theorem averageLift_zoomInDensity_eq_sum_beta_mul_fourierLevel
    {k n : ℕ} {V : Type u}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (B : Pairing V) (hB : PairingOrthogonal B)
    {F : HVertex (Fin (k + n)) V → ℝ} (hF : BasisInvariant F) :
    FullRowRankMap.averageLift (κ := Fin k) (ι := Fin (k + n)) (V := V)
        (fun x : HVertex (Fin k) V => zoomInDensity F x) =
      fun x : HVertex (Fin (k + n)) V =>
        ∑ j : Fin (Fintype.card (Fin k) + 1),
          ((beta j.1 k : ℝ) / (beta k k : ℝ)) *
            ((beta k (k + n) : ℝ) / (beta j.1 (k + n) : ℝ)) *
              fourierLevel B F j.1 x := by
  classical
  let G : HVertex (Fin k) V → ℝ :=
    fun x => zoomInDensity F x
  have hsum :
      (fun x : HVertex (Fin k) V =>
        ∑ j : Fin (Fintype.card (Fin k) + 1), fourierLevel B G j.1 x) = G :=
    sum_fourierLevel_eq B hB G
  change FullRowRankMap.averageLift (κ := Fin k) (ι := Fin (k + n)) (V := V) G =
    fun x : HVertex (Fin (k + n)) V =>
      ∑ j : Fin (Fintype.card (Fin k) + 1),
        ((beta j.1 k : ℝ) / (beta k k : ℝ)) *
          ((beta k (k + n) : ℝ) / (beta j.1 (k + n) : ℝ)) *
            fourierLevel B F j.1 x
  rw [← hsum]
  funext x
  rw [FullRowRankMap.averageLift_sum]
  apply Finset.sum_congr rfl
  intro j _
  have hjk : j.1 ≤ k := by
    have hcard : Fintype.card (Fin k) = k := Fintype.card_fin k
    omega
  exact congr_fun
    (averageLift_fourierLevel_zoomInDensity_of_le_eq_beta_mul_fourierLevel
      hjk B hB hF) x

/--
Averaging the rank-one Fourier level of the zoom-in density back to the ambient
space recovers the ambient rank-one Fourier level.
-/
theorem averageLift_fourierLevel_zoomInDensity_one_eq_fourierLevel
    {n : ℕ} {V : Type u}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (B : Pairing V) (hB : PairingOrthogonal B)
    {F : HVertex (Fin (1 + n)) V → ℝ} (hF : BasisInvariant F) :
    FullRowRankMap.averageLift (κ := Fin 1) (ι := Fin (1 + n)) (V := V)
        (fourierLevel B (fun x : HVertex (Fin 1) V => zoomInDensity F x) 1) =
      fourierLevel B F 1 := by
  classical
  have hG : BasisInvariant (fun x : HVertex (Fin 1) V => zoomInDensity F x) :=
    zoomInDensity_basisInvariant hF
  apply eq_of_fourierCoeff_eq B hB
  intro S
  by_cases hS : frequencyRank S = 1
  · rcases
      exists_fourierCoeff_averageLift_fourierLevel_eq_fourierCoeff_of_frequencyRank_eq
        B hB hG hS with
      ⟨T₀, _hT₀rank, hspan, hcoeff⟩
    rw [hcoeff]
    rw [fourierCoeff_fourierLevel_of_rank B hB F 1 S hS]
    rw [fourierCoeff_zoomInDensity]
    have hspanAppend :
        Submodule.span F2 (Set.range (Fin.append T₀ (fun _ : Fin n => (0 : V)))) =
          Submodule.span F2 (Set.range T₀) :=
      span_range_append_zero_frequency T₀
    have hspanFull :
        Submodule.span F2 (Set.range (Fin.append T₀ (fun _ : Fin n => (0 : V)))) =
          Submodule.span F2 (Set.range S) := by
      rw [hspanAppend, hspan]
    exact fourierCoeff_eq_of_span_eq B hF hspanFull
  · rw [FullRowRankMap.fourierCoeff_averageLift_fourierLevel_eq_zero_of_targetRank_ne
      B hB (fun x : HVertex (Fin 1) V => zoomInDensity F x) 1 S hS]
    rw [fourierCoeff_fourierLevel_eq_zero_of_rank_ne B hB F 1 S hS]

/--
The rank-one case of TR18-006 Lemma 3.13: averaged first zoom levels are exactly
ambient rank-one Fourier levels.
-/
theorem averageLift_zoomLevel_one_eq_fourierLevel {n : ℕ} {V : Type u}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (B : Pairing V) (hB : PairingOrthogonal B)
    {F : HVertex (Fin (1 + n)) V → ℝ} (hF : BasisInvariant F) :
    FullRowRankMap.averageLift (κ := Fin 1) (ι := Fin (1 + n)) (V := V)
        (zoomLevel 1 n F) =
      fourierLevel B F 1 := by
  rw [zoomLevel_one_eq_fourierLevel_zoomInDensity B hB F]
  exact averageLift_fourierLevel_zoomInDensity_one_eq_fourierLevel B hB hF

/-- TR18-006 Lemma 3.13: for an orthogonal pairing `B` and a basis-invariant `F`, the averaged
lift of the recursive zoom level `zoomLevel r n F` equals the rank-`r` Fourier level
`fourierLevel B F r`. The proof is by strong induction on `r`. -/
theorem averageLift_zoomLevel_eq_fourierLevel {r n : ℕ} {V : Type u}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (B : Pairing V) (hB : PairingOrthogonal B)
    {F : HVertex (Fin (r + n)) V → ℝ} (hF : BasisInvariant F) :
    FullRowRankMap.averageLift (κ := Fin r) (ι := Fin (r + n)) (V := V)
        (zoomLevel r n F) =
      fourierLevel B F r := by
  classical
  let P : ℕ → Prop := fun r =>
    ∀ n (F : HVertex (Fin (r + n)) V → ℝ), BasisInvariant F →
      FullRowRankMap.averageLift (κ := Fin r) (ι := Fin (r + n)) (V := V)
          (zoomLevel r n F) =
        fourierLevel B F r
  suffices hP : P r by
    exact hP n F hF
  refine Nat.strong_induction_on r ?_
  intro r ih n F hF
  cases r with
  | zero =>
      exact averageLift_zoomLevel_zero_eq_fourierLevel_zero B F
  | succ r =>
      let k := r + 1
      let l := (r + 1) + n
      have hlower (d : Fin (r + 1)) :
          FullRowRankMap.averageLift (κ := Fin d.1) (ι := Fin l) (V := V)
              (zoomLevel d.1 (l - d.1)
                (recastTupleFunction (Nat.add_sub_of_le
                  (Nat.le_trans (Nat.le_of_lt d.2)
                    (Nat.le_add_right (r + 1) n))) F)) =
            fourierLevel B F d.1 := by
        let hLen : d.1 + (l - d.1) = l :=
          Nat.add_sub_of_le
            (Nat.le_trans (Nat.le_of_lt d.2) (Nat.le_add_right (r + 1) n))
        let G : HVertex (Fin (d.1 + (l - d.1))) V → ℝ :=
          recastTupleFunction hLen F
        let Z : HVertex (Fin d.1) V → ℝ :=
          zoomLevel d.1 (l - d.1) G
        have hih :
            FullRowRankMap.averageLift
                (κ := Fin d.1) (ι := Fin (d.1 + (l - d.1))) (V := V) Z =
              fourierLevel B G d.1 :=
          ih d.1 d.2 (l - d.1) G (recastTupleFunction_basisInvariant hLen hF)
        have htarget :
            FullRowRankMap.averageLift
                (κ := Fin d.1) (ι := Fin (d.1 + (l - d.1))) (V := V) Z =
              recastTupleFunction hLen
                (FullRowRankMap.averageLift (κ := Fin d.1) (ι := Fin l) (V := V) Z) :=
          averageLift_recastTupleFunction_target hLen Z
        rw [htarget] at hih
        rw [fourierLevel_recastTupleFunction hLen B F] at hih
        dsimp [Z, G] at hih ⊢
        have hcancel := congrArg
          (fun H : HVertex (Fin (d.1 + (l - d.1))) V → ℝ =>
            recastTupleFunction hLen.symm H) hih
        rw [recastTupleFunction_recastTupleFunction] at hcancel
        rw [recastTupleFunction_recastTupleFunction] at hcancel
        simp at hcancel
        exact hcancel
      funext x
      rw [averageLift_zoomLevel_succ_beta F x]
      rw [averageLift_zoomInDensity_eq_sum_beta_mul_fourierLevel B hB hF]
      have hlowerSum :
          (∑ d : Fin (r + 1),
            ((beta d.1 (r + 1) : ℝ) / (beta (r + 1) (r + 1) : ℝ)) *
              ((beta (r + 1) l : ℝ) / (beta d.1 l : ℝ)) *
                FullRowRankMap.averageLift (κ := Fin d.1) (ι := Fin l) (V := V)
                  (zoomLevel d.1 (l - d.1)
                    (recastTupleFunction (Nat.add_sub_of_le
                      (Nat.le_trans (Nat.le_of_lt d.2)
                        (Nat.le_add_right (r + 1) n))) F)) x) =
            ∑ d : Fin (r + 1),
              ((beta d.1 (r + 1) : ℝ) / (beta (r + 1) (r + 1) : ℝ)) *
                ((beta (r + 1) l : ℝ) / (beta d.1 l : ℝ)) *
                  fourierLevel B F d.1 x := by
        apply Finset.sum_congr rfl
        intro d _
        rw [congr_fun (hlower d) x]
      rw [hlowerSum]
      change
        (∑ j : Fin (Fintype.card (Fin (r + 1)) + 1),
          ((beta j.1 (r + 1) : ℝ) / (beta (r + 1) (r + 1) : ℝ)) *
            ((beta (r + 1) l : ℝ) / (beta j.1 l : ℝ)) *
              fourierLevel B F j.1 x) -
          (∑ d : Fin (r + 1),
            ((beta d.1 (r + 1) : ℝ) / (beta (r + 1) (r + 1) : ℝ)) *
              ((beta (r + 1) l : ℝ) / (beta d.1 l : ℝ)) *
                fourierLevel B F d.1 x) =
            fourierLevel B F (r + 1) x
      rw [show Fintype.card (Fin (r + 1)) = r + 1 by exact Fintype.card_fin (r + 1)]
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]
      have hbetaSelf : (beta (r + 1) (r + 1) : ℝ) ≠ 0 := by
        exact_mod_cast beta_self_ne_zero (r + 1)
      have hbetaTarget : (beta (r + 1) l : ℝ) ≠ 0 := by
        exact_mod_cast Nat.ne_of_gt
          (beta_pos_of_le (Nat.le_add_right (r + 1) n))
      have htop :
          ((beta (r + 1) (r + 1) : ℝ) / (beta (r + 1) (r + 1) : ℝ)) *
              ((beta (r + 1) l : ℝ) / (beta (r + 1) l : ℝ)) = 1 := by
        field_simp [hbetaSelf, hbetaTarget]
      rw [htop]
      ring

end Grassmann.Pseudorandom
