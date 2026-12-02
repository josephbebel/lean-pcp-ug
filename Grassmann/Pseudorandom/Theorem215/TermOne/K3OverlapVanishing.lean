import Grassmann.Pseudorandom.Theorem215.TermOne.ReprCoefficientMap

/-!
# First-factor K₃ overlap vanishing

Part of the proof of Lemma 7.2 of Khot–Minzer–Safra, *Pseudorandom sets in Grassmann graph have
near-perfect expansion* (ECCC TR18-006), the bound on `Term₁` of equation (30), which pairs
`λ₁` on `M₁` (frequencies `T1`) with `λ₃` on `M₃` (frequencies `T3`). A role assignment is a
pair `(shared, left)` of frequency blocks of (29), `shared = (W, Y, D)` and `left = (Q, N, P, T)`;
`(Z, B)` is the residual block. `K₁` and `K₃ = (a, (p+q)_{Δ₀∪Δ₁})` are the §7 live variables of
`M₁` and `M₃`; since `M₃` reads `p + q`, each `(p+q)` coordinate of `K₃` has a `P`-copy and a
`Q`-copy target among the live coordinates. The file evaluates the Term₁ live frequencies built
from role blocks on the K₁ and K₃ target coordinates. It proves that the sum of the first-factor
overlaps of two role assignments on the third-factor `P`-copy K₃ slots vanishes exactly when
their role blocks `Q`, `D`, `N` agree, that the third-factor frequency takes equal values on
matched `P`- and `Q`-copy slots and determines the shared and `(Z,B)` blocks, and that the range
of the K₃ source role map is cut out by the forced zeros `S0 = X1 = 0`.
-/

noncomputable section

namespace Grassmann.Pseudorandom


open Fourier.NormalForm
open scoped BigOperators
open Boolean

universe u v


/--
The sum of the first-factor overlaps of two role assignments on the third-factor `P`-copy K₃
slots vanishes if and only if the overlapping role blocks agree: `Q₁ = Q₂`, `D₁ = D₂` and
`N₁ = N₂`. This is used once the M₃ matched-`P/Q` geometry identifies the row-2 `P`- and
`Q`-copy readouts.
-/
theorem termOneK1OnK3TargetP_sum_eq_zero_iff_QDN_eq
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (shared1 shared2 : Eq29.ClearedFrequency.TermOneShared V
      data.HN.carriers.sigma1 data.HN.carriers.sigma2 data.HN.carriers.d0Right)
    (left1 left2 : Eq29.ClearedFrequency.TermOneLeft V
      data.HN.carriers.psi7a data.HN.carriers.delta1 data.HN.carriers.phi5
      data.HN.carriers.phi6) :
    ((fun k =>
        termOneK1OnK3TargetPOfRoles data shared1 left1 k +
          termOneK1OnK3TargetPOfRoles data shared2 left2 k) = fun _ => 0) ↔
      left1.Q = left2.Q ∧ shared1.D = shared2.D ∧ left1.N = left2.N := by
  classical
  constructor
  · intro hzero
    have hslot :
        ∀ k,
          termOneK1OnK3TargetPOfRoles data shared1 left1 k +
              termOneK1OnK3TargetPOfRoles data shared2 left2 k = 0 :=
      fun k => congrFun hzero k
    have hQ : left1.Q = left2.Q := by
      funext i
      exact (add_eq_zero_iff_eq_of_f2 (left1.Q i) (left2.Q i)).mp
        (by
          simpa [termOneK1OnK3TargetPOfRoles] using
            hslot (Sum.inr (Sum.inl (Sum.inl i))))
    have hD : shared1.D = shared2.D := by
      funext i
      exact (add_eq_zero_iff_eq_of_f2 (shared1.D i) (shared2.D i)).mp
        (by
          simpa [termOneK1OnK3TargetPOfRoles] using
            hslot (Sum.inr (Sum.inl (Sum.inr i))))
    have hN : left1.N = left2.N := by
      funext i
      exact (add_eq_zero_iff_eq_of_f2 (left1.N i) (left2.N i)).mp
        (by
          simpa [termOneK1OnK3TargetPOfRoles] using
            hslot (Sum.inr (Sum.inr i)))
    exact ⟨hQ, hD, hN⟩
  · rintro ⟨hQ, hD, hN⟩
    funext k
    rcases k with (((k | k) | k) | k) | ((k | k) | k)
    · simp [termOneK1OnK3TargetPOfRoles]
    · simp [termOneK1OnK3TargetPOfRoles]
    · simp [termOneK1OnK3TargetPOfRoles]
    · simp [termOneK1OnK3TargetPOfRoles]
    · simpa [termOneK1OnK3TargetPOfRoles, ← congrFun hQ k] using
        add_self_eq_zero_of_f2 (left1.Q k)
    · simpa [termOneK1OnK3TargetPOfRoles, ← congrFun hD k] using
        add_self_eq_zero_of_f2 (shared1.D k)
    · simpa [termOneK1OnK3TargetPOfRoles, ← congrFun hN k] using
        add_self_eq_zero_of_f2 (left1.N k)

/--
The Term₁ role-derived `T1` live frequency is realized by the K₁ source tuple
through the cleared equation-(29) K₁ map.
-/
theorem termOneLiveFreqOfRoles_eq_dualFrequencyAction_K1Map
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (shared : Eq29.ClearedFrequency.TermOneShared V data.HN.carriers.sigma1
      data.HN.carriers.sigma2 data.HN.carriers.d0Right)
    (left : Eq29.ClearedFrequency.TermOneLeft V data.HN.carriers.psi7a
      data.HN.carriers.delta1 data.HN.carriers.phi5 data.HN.carriers.phi6)
    (freq : Eq29.ClearedFrequency.TermOneFreq V data.HN.carriers.sigma3
      data.HN.carriers.sigma4) :
    termOneLiveFreqOfRoles data shared left freq =
      dualFrequencyAction
        (eq29ClearedK1Map data.HN.carriers.sigma1 data.HN.carriers.sigma2
          data.HN.carriers.sigma3 data.HN.carriers.sigma4 data.HN.carriers.phi5
          data.HN.carriers.phi6 data.HN.carriers.psi7a data.HN.carriers.d0Right
          data.HN.carriers.delta1)
        (termOneK1SourceOfRoles data shared left freq) := by
  exact
    T1_eq_dualFrequencyAction_eq29ClearedK1Map
      data.HN.carriers.sigma1 data.HN.carriers.sigma2 data.HN.carriers.sigma3
      data.HN.carriers.sigma4 data.HN.carriers.phi5 data.HN.carriers.phi6
      data.HN.carriers.psi7a data.HN.carriers.d0Right data.HN.carriers.delta1
      (Eq29.ClearedFrequency.ofForcedProduct
        ((Eq29.ClearedFrequency.forcedProductEquivTermOneRoles V
          data.HN.carriers.sigma1 data.HN.carriers.sigma2 data.HN.carriers.sigma3
          data.HN.carriers.sigma4 data.HN.carriers.phi5 data.HN.carriers.phi6
          data.HN.carriers.psi7a data.HN.carriers.d0Right
          data.HN.carriers.delta1).symm (shared, left, freq)))

/--
At a named K₁ target coordinate, the role-derived `T1` live frequency reads the
corresponding seven-slot K₁ source component.
-/
theorem termOneLiveFreqOfRoles_K1Target
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (shared : Eq29.ClearedFrequency.TermOneShared V data.HN.carriers.sigma1
      data.HN.carriers.sigma2 data.HN.carriers.d0Right)
    (left : Eq29.ClearedFrequency.TermOneLeft V data.HN.carriers.psi7a
      data.HN.carriers.delta1 data.HN.carriers.phi5 data.HN.carriers.phi6)
    (freq : Eq29.ClearedFrequency.TermOneFreq V data.HN.carriers.sigma3
      data.HN.carriers.sigma4)
    (k :
      Eq29.ClearedK1Index data.HN.carriers.sigma1 data.HN.carriers.sigma2
        data.HN.carriers.phi5 data.HN.carriers.phi6 data.HN.carriers.psi7a
        data.HN.carriers.d0Right data.HN.carriers.delta1) :
    termOneLiveFreqOfRoles data shared left freq
        (eq29ClearedK1Target (sigma3 := data.HN.carriers.sigma3)
          (sigma4 := data.HN.carriers.sigma4) k) =
      termOneK1SourceOfRoles data shared left freq k := by
  rw [termOneLiveFreqOfRoles_eq_dualFrequencyAction_K1Map,
    dualFrequencyAction_eq29ClearedK1Map_target]

/--
At a third-factor `K₃TargetP` coordinate, the first-factor role-derived live
frequency reads only the overlap with the first-factor `P` slots: `Q`, `D`, and
`N`; it vanishes on the four AYZ `A` slots.
-/
theorem termOneLiveFreqOfRoles_K3TargetP
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (shared : Eq29.ClearedFrequency.TermOneShared V data.HN.carriers.sigma1
      data.HN.carriers.sigma2 data.HN.carriers.d0Right)
    (left : Eq29.ClearedFrequency.TermOneLeft V data.HN.carriers.psi7a
      data.HN.carriers.delta1 data.HN.carriers.phi5 data.HN.carriers.phi6)
    (freq : Eq29.ClearedFrequency.TermOneFreq V data.HN.carriers.sigma3
      data.HN.carriers.sigma4)
    (k :
      Eq29.ClearedK3Index data.HN.carriers.sigma1 data.HN.carriers.sigma2
        data.HN.carriers.sigma3 data.HN.carriers.sigma4 data.HN.carriers.psi7a
        data.HN.carriers.d0Right data.HN.carriers.delta1) :
    termOneLiveFreqOfRoles data shared left freq
        (eq29ClearedK3TargetP (phi5 := data.HN.carriers.phi5)
          (phi6 := data.HN.carriers.phi6) k) =
      termOneK1OnK3TargetPOfRoles data shared left k := by
  rcases k with (((k | k) | k) | k) | ((k | k) | k) <;>
    simp [termOneLiveFreqOfRoles, termOneK1OnK3TargetPOfRoles,
      Eq29.ClearedFrequency.T1, eq29ClearedT1,
      eq29ClearedK3TargetP, cleanKVariableAssignmentEquiv,
      cleanKAYZAssignmentEquiv, cleanKPQAssignmentEquiv,
      cleanKAYZ_A1Index, cleanKAYZ_A2Index, cleanKAYZ_A3Index,
      cleanKAYZ_A4Index, cleanKPQ_P0Index, cleanKPQ_P0ppIndex,
      cleanKPQ_P1Index,
      Eq29.ClearedFrequency.ofForcedProduct,
      Eq29.ClearedFrequency.forcedProductEquivTermOneRoles]

/--
At a third-factor `K₃TargetQ` coordinate, the first-factor role-derived live
frequency vanishes.  The first factor `T₁` uses the `P`-copy coordinates
`p0,p0'',p1` and none of the `Q`-copy coordinates `q0,q0'',q1`; on the four AYZ
`A` slots it also vanishes.
-/
theorem termOneLiveFreqOfRoles_K3TargetQ
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (shared : Eq29.ClearedFrequency.TermOneShared V data.HN.carriers.sigma1
      data.HN.carriers.sigma2 data.HN.carriers.d0Right)
    (left : Eq29.ClearedFrequency.TermOneLeft V data.HN.carriers.psi7a
      data.HN.carriers.delta1 data.HN.carriers.phi5 data.HN.carriers.phi6)
    (freq : Eq29.ClearedFrequency.TermOneFreq V data.HN.carriers.sigma3
      data.HN.carriers.sigma4)
    (k :
      Eq29.ClearedK3Index data.HN.carriers.sigma1 data.HN.carriers.sigma2
        data.HN.carriers.sigma3 data.HN.carriers.sigma4 data.HN.carriers.psi7a
        data.HN.carriers.d0Right data.HN.carriers.delta1) :
    termOneLiveFreqOfRoles data shared left freq
        (eq29ClearedK3TargetQ (phi5 := data.HN.carriers.phi5)
          (phi6 := data.HN.carriers.phi6) k) =
      0 := by
  rcases k with (((k | k) | k) | k) | ((k | k) | k) <;>
    simp [termOneLiveFreqOfRoles,
      Eq29.ClearedFrequency.T1, eq29ClearedT1,
      eq29ClearedK3TargetQ, cleanKVariableAssignmentEquiv,
      cleanKAYZAssignmentEquiv, cleanKPQAssignmentEquiv,
      cleanKAYZ_A1Index, cleanKAYZ_A2Index, cleanKAYZ_A3Index,
      cleanKAYZ_A4Index, cleanKPQ_Q0Index, cleanKPQ_Q0ppIndex,
      cleanKPQ_Q1Index,
      Eq29.ClearedFrequency.ofForcedProduct,
      Eq29.ClearedFrequency.forcedProductEquivTermOneRoles]

/--
The Term₁ role-derived `T3` live frequency is realized by the K₃ source tuple
through the cleared equation-(29) K₃ map.
-/
theorem termOneThirdLiveFreqOfRoles_eq_dualFrequencyAction_K3Map
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (shared : Eq29.ClearedFrequency.TermOneShared V data.HN.carriers.sigma1
      data.HN.carriers.sigma2 data.HN.carriers.d0Right)
    (left : Eq29.ClearedFrequency.TermOneLeft V data.HN.carriers.psi7a
      data.HN.carriers.delta1 data.HN.carriers.phi5 data.HN.carriers.phi6)
    (freq : Eq29.ClearedFrequency.TermOneFreq V data.HN.carriers.sigma3
      data.HN.carriers.sigma4) :
    termOneThirdLiveFreqOfRoles data shared left freq =
      dualFrequencyAction
        (eq29ClearedK3Map data.HN.carriers.sigma1 data.HN.carriers.sigma2
          data.HN.carriers.sigma3 data.HN.carriers.sigma4 data.HN.carriers.phi5
          data.HN.carriers.phi6 data.HN.carriers.psi7a data.HN.carriers.d0Right
          data.HN.carriers.delta1)
        (termOneK3SourceOfRoles data shared left freq) := by
  exact
    T3_eq_dualFrequencyAction_eq29ClearedK3Map
      data.HN.carriers.sigma1 data.HN.carriers.sigma2 data.HN.carriers.sigma3
      data.HN.carriers.sigma4 data.HN.carriers.phi5 data.HN.carriers.phi6
      data.HN.carriers.psi7a data.HN.carriers.d0Right data.HN.carriers.delta1
      (Eq29.ClearedFrequency.ofForcedProduct
        ((Eq29.ClearedFrequency.forcedProductEquivTermOneRoles V
          data.HN.carriers.sigma1 data.HN.carriers.sigma2 data.HN.carriers.sigma3
          data.HN.carriers.sigma4 data.HN.carriers.phi5 data.HN.carriers.phi6
          data.HN.carriers.psi7a data.HN.carriers.d0Right
          data.HN.carriers.delta1).symm (shared, left, freq)))

/--
At a named K₃ `P`-copy target coordinate, the role-derived `T3` live frequency reads the
corresponding seven-slot K₃ source component (the `P`-copy convention of §7).
-/
theorem termOneThirdLiveFreqOfRoles_K3TargetP
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (shared : Eq29.ClearedFrequency.TermOneShared V data.HN.carriers.sigma1
      data.HN.carriers.sigma2 data.HN.carriers.d0Right)
    (left : Eq29.ClearedFrequency.TermOneLeft V data.HN.carriers.psi7a
      data.HN.carriers.delta1 data.HN.carriers.phi5 data.HN.carriers.phi6)
    (freq : Eq29.ClearedFrequency.TermOneFreq V data.HN.carriers.sigma3
      data.HN.carriers.sigma4)
    (k :
      Eq29.ClearedK3Index data.HN.carriers.sigma1 data.HN.carriers.sigma2
        data.HN.carriers.sigma3 data.HN.carriers.sigma4 data.HN.carriers.psi7a
        data.HN.carriers.d0Right data.HN.carriers.delta1) :
    termOneThirdLiveFreqOfRoles data shared left freq
        (eq29ClearedK3TargetP (phi5 := data.HN.carriers.phi5)
          (phi6 := data.HN.carriers.phi6) k) =
      termOneK3SourceOfRoles data shared left freq k := by
  rw [termOneThirdLiveFreqOfRoles_eq_dualFrequencyAction_K3Map,
    dualFrequencyAction_eq29ClearedK3Map_targetP]

/--
At a named K₃ `Q`-copy target coordinate, the role-derived `T3` live frequency reads the same
seven-slot K₃ source component as at the matching `P`-copy coordinate.
-/
theorem termOneThirdLiveFreqOfRoles_K3TargetQ
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (shared : Eq29.ClearedFrequency.TermOneShared V data.HN.carriers.sigma1
      data.HN.carriers.sigma2 data.HN.carriers.d0Right)
    (left : Eq29.ClearedFrequency.TermOneLeft V data.HN.carriers.psi7a
      data.HN.carriers.delta1 data.HN.carriers.phi5 data.HN.carriers.phi6)
    (freq : Eq29.ClearedFrequency.TermOneFreq V data.HN.carriers.sigma3
      data.HN.carriers.sigma4)
    (k :
      Eq29.ClearedK3Index data.HN.carriers.sigma1 data.HN.carriers.sigma2
        data.HN.carriers.sigma3 data.HN.carriers.sigma4 data.HN.carriers.psi7a
        data.HN.carriers.d0Right data.HN.carriers.delta1) :
    termOneThirdLiveFreqOfRoles data shared left freq
        (eq29ClearedK3TargetQ (phi5 := data.HN.carriers.phi5)
          (phi6 := data.HN.carriers.phi6) k) =
      termOneK3SourceOfRoles data shared left freq k := by
  rw [termOneThirdLiveFreqOfRoles_eq_dualFrequencyAction_K3Map,
    dualFrequencyAction_eq29ClearedK3Map_targetQ]

/--
The role-derived Term₁ third-factor live frequency has identical values at
the matched K₃ `P`-copy and `Q`-copy target coordinates.
-/
theorem termOneThirdLiveFreqOfRoles_K3TargetP_eq_K3TargetQ
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (shared : Eq29.ClearedFrequency.TermOneShared V data.HN.carriers.sigma1
      data.HN.carriers.sigma2 data.HN.carriers.d0Right)
    (left : Eq29.ClearedFrequency.TermOneLeft V data.HN.carriers.psi7a
      data.HN.carriers.delta1 data.HN.carriers.phi5 data.HN.carriers.phi6)
    (freq : Eq29.ClearedFrequency.TermOneFreq V data.HN.carriers.sigma3
      data.HN.carriers.sigma4)
    (k :
      Eq29.ClearedK3Index data.HN.carriers.sigma1 data.HN.carriers.sigma2
        data.HN.carriers.sigma3 data.HN.carriers.sigma4 data.HN.carriers.psi7a
        data.HN.carriers.d0Right data.HN.carriers.delta1) :
    termOneThirdLiveFreqOfRoles data shared left freq
        (eq29ClearedK3TargetP (phi5 := data.HN.carriers.phi5)
          (phi6 := data.HN.carriers.phi6) k) =
      termOneThirdLiveFreqOfRoles data shared left freq
        (eq29ClearedK3TargetQ (phi5 := data.HN.carriers.phi5)
          (phi6 := data.HN.carriers.phi6) k) := by
  rw [termOneThirdLiveFreqOfRoles_K3TargetP,
    termOneThirdLiveFreqOfRoles_K3TargetQ]

/--
The Term₁ third-factor live frequency, as a function of the shared block `(W,Y,D)` and the
`(Z,B)` block, is injective. The proof compares the values on the `K₃TargetP` coordinates and
uses injectivity of the source tuple.
-/
theorem termOneThirdLiveFreqOfRoles_injective_shared_freq {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (shared shared' : Eq29.ClearedFrequency.TermOneShared V
      data.HN.carriers.sigma1 data.HN.carriers.sigma2 data.HN.carriers.d0Right)
    (left left' : Eq29.ClearedFrequency.TermOneLeft V data.HN.carriers.psi7a
      data.HN.carriers.delta1 data.HN.carriers.phi5 data.HN.carriers.phi6)
    (freq freq' : Eq29.ClearedFrequency.TermOneFreq V data.HN.carriers.sigma3
      data.HN.carriers.sigma4)
    (h : termOneThirdLiveFreqOfRoles data shared left freq =
        termOneThirdLiveFreqOfRoles data shared' left' freq') :
    shared = shared' ∧ freq = freq' := by
  refine termOneK3SourceOfRoles_injective_shared_freq data shared shared' left left'
    freq freq' ?_
  funext k
  calc
    termOneK3SourceOfRoles data shared left freq k =
        termOneThirdLiveFreqOfRoles data shared left freq
          (eq29ClearedK3TargetP (phi5 := data.HN.carriers.phi5)
            (phi6 := data.HN.carriers.phi6) k) := by
          rw [termOneThirdLiveFreqOfRoles_K3TargetP]
    _ = termOneThirdLiveFreqOfRoles data shared' left' freq'
          (eq29ClearedK3TargetP (phi5 := data.HN.carriers.phi5)
            (phi6 := data.HN.carriers.phi6) k) := by
          rw [h]
    _ = termOneK3SourceOfRoles data shared' left' freq' k := by
          rw [termOneThirdLiveFreqOfRoles_K3TargetP]

/--
The values on the `K₃TargetP` coordinates alone determine the Term₁ shared block `(W,Y,D)` and the
`(Z,B)` frequency. When the Lemma 7.2 D1 aggregate expands the M₃ role-range condition into a sum
over witnesses, this shows that the private left role may vary but the shared/frequency witness is
unique.
-/
theorem termOneThirdLiveFreqOfRoles_K3TargetP_unique_shared_freq
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (shared shared' : Eq29.ClearedFrequency.TermOneShared V
      data.HN.carriers.sigma1 data.HN.carriers.sigma2 data.HN.carriers.d0Right)
    (left left' : Eq29.ClearedFrequency.TermOneLeft V data.HN.carriers.psi7a
      data.HN.carriers.delta1 data.HN.carriers.phi5 data.HN.carriers.phi6)
    (freq freq' : Eq29.ClearedFrequency.TermOneFreq V data.HN.carriers.sigma3
      data.HN.carriers.sigma4)
    (target :
      Eq29.ClearedK3Index data.HN.carriers.sigma1 data.HN.carriers.sigma2
        data.HN.carriers.sigma3 data.HN.carriers.sigma4 data.HN.carriers.psi7a
        data.HN.carriers.d0Right data.HN.carriers.delta1 → V)
    (h :
      ∀ k,
        termOneThirdLiveFreqOfRoles data shared left freq
            (eq29ClearedK3TargetP (phi5 := data.HN.carriers.phi5)
              (phi6 := data.HN.carriers.phi6) k) = target k)
    (h' :
      ∀ k,
        termOneThirdLiveFreqOfRoles data shared' left' freq'
            (eq29ClearedK3TargetP (phi5 := data.HN.carriers.phi5)
              (phi6 := data.HN.carriers.phi6) k) = target k) :
    shared = shared' ∧ freq = freq' := by
  refine termOneK3SourceOfRoles_injective_shared_freq data shared shared' left left'
    freq freq' ?_
  funext k
  calc
    termOneK3SourceOfRoles data shared left freq k =
        termOneThirdLiveFreqOfRoles data shared left freq
          (eq29ClearedK3TargetP (phi5 := data.HN.carriers.phi5)
            (phi6 := data.HN.carriers.phi6) k) := by
          rw [termOneThirdLiveFreqOfRoles_K3TargetP]
    _ = target k := h k
    _ = termOneThirdLiveFreqOfRoles data shared' left' freq'
          (eq29ClearedK3TargetP (phi5 := data.HN.carriers.phi5)
            (phi6 := data.HN.carriers.phi6) k) := (h' k).symm
    _ = termOneK3SourceOfRoles data shared' left' freq' k := by
          rw [termOneThirdLiveFreqOfRoles_K3TargetP]

/--
Every seven-slot `K₃` source tuple with `S0 = 0` and `X1 = 0` is `termOneK3SourceOfRoles` of some
Term₁ shared block and `(Z,B)` frequency, for any private left role. This is the coordinate
description of the forced-support slice `V₃ = (W,Y,Z,B,S,D,X)` of the paper: after the
equation-(29) indicator collapse the two `PQ` slots `S` and `X` are zero and the remaining slots
are `(W,Y,D,Z,B)`.
-/
theorem termOneK3SourceOfRoles_exists_of_forced_zero {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (left : Eq29.ClearedFrequency.TermOneLeft V data.HN.carriers.psi7a
      data.HN.carriers.delta1 data.HN.carriers.phi5 data.HN.carriers.phi6)
    (source :
      Eq29.ClearedK3Index data.HN.carriers.sigma1 data.HN.carriers.sigma2
        data.HN.carriers.sigma3 data.HN.carriers.sigma4 data.HN.carriers.psi7a
        data.HN.carriers.d0Right data.HN.carriers.delta1 → V)
    (hS0 : ∀ i : Fin data.HN.carriers.psi7a,
      source (Sum.inr (Sum.inl (Sum.inl i))) = 0)
    (hX1 : ∀ i : Fin data.HN.carriers.delta1,
      source (Sum.inr (Sum.inr i)) = 0) :
    ∃ shared :
        Eq29.ClearedFrequency.TermOneShared V data.HN.carriers.sigma1
          data.HN.carriers.sigma2 data.HN.carriers.d0Right,
      ∃ freq :
        Eq29.ClearedFrequency.TermOneFreq V data.HN.carriers.sigma3
          data.HN.carriers.sigma4,
        termOneK3SourceOfRoles data shared left freq = source := by
  classical
  let shared :
      Eq29.ClearedFrequency.TermOneShared V data.HN.carriers.sigma1
        data.HN.carriers.sigma2 data.HN.carriers.d0Right :=
    { W := fun i => source (Sum.inl (Sum.inl (Sum.inl (Sum.inl i))))
      Y := fun i => source (Sum.inl (Sum.inl (Sum.inl (Sum.inr i))))
      D := fun i => source (Sum.inr (Sum.inl (Sum.inr i))) }
  let freq :
      Eq29.ClearedFrequency.TermOneFreq V data.HN.carriers.sigma3
        data.HN.carriers.sigma4 :=
    { Z := fun i => source (Sum.inl (Sum.inl (Sum.inr i)))
      B := fun i => source (Sum.inl (Sum.inr i)) }
  refine ⟨shared, freq, ?_⟩
  funext k
  rcases k with (((i | i) | i) | i) | ((i | i) | i)
  · simp [termOneK3SourceOfRoles, eq29ClearedK3SourceOf,
      Eq29.ClearedFrequency.ofForcedProduct,
      Eq29.ClearedFrequency.forcedProductEquivTermOneRoles, shared, freq]
  · simp [termOneK3SourceOfRoles, eq29ClearedK3SourceOf,
      Eq29.ClearedFrequency.ofForcedProduct,
      Eq29.ClearedFrequency.forcedProductEquivTermOneRoles, shared, freq]
  · simp [termOneK3SourceOfRoles, eq29ClearedK3SourceOf,
      Eq29.ClearedFrequency.ofForcedProduct,
      Eq29.ClearedFrequency.forcedProductEquivTermOneRoles, shared, freq]
  · simp [termOneK3SourceOfRoles, eq29ClearedK3SourceOf,
      Eq29.ClearedFrequency.ofForcedProduct,
      Eq29.ClearedFrequency.forcedProductEquivTermOneRoles, shared, freq]
  · simpa [termOneK3SourceOfRoles, eq29ClearedK3SourceOf,
      Eq29.ClearedFrequency.ofForcedProduct,
      Eq29.ClearedFrequency.forcedProductEquivTermOneRoles, shared, freq]
      using (hS0 i).symm
  · simp [termOneK3SourceOfRoles, eq29ClearedK3SourceOf,
      Eq29.ClearedFrequency.ofForcedProduct,
      Eq29.ClearedFrequency.forcedProductEquivTermOneRoles, shared, freq]
  · simpa [termOneK3SourceOfRoles, eq29ClearedK3SourceOf,
      Eq29.ClearedFrequency.ofForcedProduct,
      Eq29.ClearedFrequency.forcedProductEquivTermOneRoles, shared, freq]
      using (hX1 i).symm

/--
Range of the Term₁ `K₃` source role map: for any private left role, a K₃ source tuple is
`termOneK3SourceOfRoles` of some shared block and `(Z,B)` frequency if and only if it satisfies the
forced-support equations `S0 = 0` and `X1 = 0`.
-/
theorem termOneK3SourceOfRoles_mem_range_iff_forced_zero {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (left : Eq29.ClearedFrequency.TermOneLeft V data.HN.carriers.psi7a
      data.HN.carriers.delta1 data.HN.carriers.phi5 data.HN.carriers.phi6)
    (source :
      Eq29.ClearedK3Index data.HN.carriers.sigma1 data.HN.carriers.sigma2
        data.HN.carriers.sigma3 data.HN.carriers.sigma4 data.HN.carriers.psi7a
        data.HN.carriers.d0Right data.HN.carriers.delta1 → V) :
    (∃ shared :
        Eq29.ClearedFrequency.TermOneShared V data.HN.carriers.sigma1
          data.HN.carriers.sigma2 data.HN.carriers.d0Right,
      ∃ freq :
        Eq29.ClearedFrequency.TermOneFreq V data.HN.carriers.sigma3
          data.HN.carriers.sigma4,
        termOneK3SourceOfRoles data shared left freq = source) ↔
      (∀ i : Fin data.HN.carriers.psi7a,
          source (Sum.inr (Sum.inl (Sum.inl i))) = 0) ∧
        (∀ i : Fin data.HN.carriers.delta1,
          source (Sum.inr (Sum.inr i)) = 0) := by
  constructor
  · rintro ⟨shared, freq, hsource⟩
    constructor
    · intro i
      rw [← hsource]
      exact termOneK3SourceOfRoles_PQ0 data shared left freq i
    · intro i
      rw [← hsource]
      exact termOneK3SourceOfRoles_PQ1 data shared left freq i
  · rintro ⟨hS0, hX1⟩
    exact termOneK3SourceOfRoles_exists_of_forced_zero data left source hS0 hX1

end Grassmann.Pseudorandom
