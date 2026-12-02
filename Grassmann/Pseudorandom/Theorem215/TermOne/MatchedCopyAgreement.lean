import Grassmann.Pseudorandom.Theorem215.TermOne.Lemma320PrefixLayout

/-!
# Matched-copy agreement and rank-layout reindexing

Auxiliary identities for the bound on the first term Term₁ in the proof of Lemma 7.2 of
Khot–Minzer–Safra, *Pseudorandom sets in Grassmann graph have near-perfect expansion*
(ECCC TR18-006), part of the proof of Theorem 2.15.

* The M₃ coefficient map `m3LiveCoeffMap` takes equal values at matched `P`- and `Q`-copy
  K₃ targets.
* The K₁ source `termOneK1SourceOfRoles` does not depend on the frozen `(Z,B)` block and
  determines the shared and private-left role blocks.
* Two Fourier identities: summing Fourier coefficients over a prefix frequency gives the
  coefficient of the zero-prefix restriction, and the Lemma 3.20 restricted mass is a sum of
  squared Fourier coefficients.
* `Fin.append` reindexings of frequency sums, ending with the sums over the rank-layout
  coordinates `(pref, Qt, shared, left)` (`sum_termOneRankLayoutFrequency_eq_sum` and its paired
  form `sum_termOneRankLayoutFrequency_pair_eq_sum`).
-/

noncomputable section

namespace Grassmann.Pseudorandom


open Fourier.NormalForm
open scoped BigOperators
open Boolean

universe u v


/--
The M₃ coefficient map `m3LiveCoeffMap` takes the same value at the matched K₃ targets
`eq29ClearedK3TargetP k` and `eq29ClearedK3TargetQ k`, provided the source maps
`m3K3SourceMap` and `m3K3SourceMapQ` agree on the three `PQ` copy families (`hP0`, `hP0pp`,
`hP1`).
-/
theorem Basis26.NormalForm.dualFrequencyAction_m3LiveCoeffMap_K3TargetP_eq_K3TargetQ_of_pq
    {i l : ℕ} {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
    (data : Basis26.NormalForm A)
    {V : Type*} [AddCommMonoid V] [Module F2 V]
    (T : Fin i → V)
    (hP0 : ∀ j : Fin data.HN.carriers.psi7a,
      dualFrequencyAction data.m3K3SourceMap T (Sum.inr (Sum.inl (Sum.inl j))) =
        dualFrequencyAction data.m3K3SourceMapQ T (Sum.inr (Sum.inl (Sum.inl j))))
    (hP0pp : ∀ j : Fin data.HN.carriers.d0Right,
      dualFrequencyAction data.m3K3SourceMap T (Sum.inr (Sum.inl (Sum.inr j))) =
        dualFrequencyAction data.m3K3SourceMapQ T (Sum.inr (Sum.inl (Sum.inr j))))
    (hP1 : ∀ j : Fin data.HN.carriers.delta1,
      dualFrequencyAction data.m3K3SourceMap T (Sum.inr (Sum.inr j)) =
        dualFrequencyAction data.m3K3SourceMapQ T (Sum.inr (Sum.inr j)))
    (k : Eq29.ClearedK3Index data.HN.carriers.sigma1 data.HN.carriers.sigma2
      data.HN.carriers.sigma3 data.HN.carriers.sigma4 data.HN.carriers.psi7a
      data.HN.carriers.d0Right data.HN.carriers.delta1) :
    dualFrequencyAction data.m3LiveCoeffMap T
        (eq29ClearedK3TargetP (phi5 := data.HN.carriers.phi5)
          (phi6 := data.HN.carriers.phi6) k) =
      dualFrequencyAction data.m3LiveCoeffMap T
        (eq29ClearedK3TargetQ (phi5 := data.HN.carriers.phi5)
          (phi6 := data.HN.carriers.phi6) k) := by
  rw [data.dualFrequencyAction_m3LiveCoeffMap_K3TargetP,
    data.dualFrequencyAction_m3LiveCoeffMap_K3TargetQ]
  exact data.dualFrequencyAction_m3K3SourceMap_eq_m3K3SourceMapQ_of_pq T hP0 hP0pp hP1 k

/-- The M₃ coefficient map `m3LiveCoeffMap` takes the same value at the matched K₃ targets
`eq29ClearedK3TargetP k` and `eq29ClearedK3TargetQ k`; this follows from
`dualFrequencyAction_m3K3SourceMap_eq_m3K3SourceMapQ`. -/
theorem Basis26.NormalForm.dualFrequencyAction_m3LiveCoeffMap_K3TargetP_eq_K3TargetQ
    {i l : ℕ} {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
    (data : Basis26.NormalForm A)
    {V : Type*} [AddCommMonoid V] [Module F2 V]
    (T : Fin i → V)
    (k : Eq29.ClearedK3Index data.HN.carriers.sigma1 data.HN.carriers.sigma2
      data.HN.carriers.sigma3 data.HN.carriers.sigma4 data.HN.carriers.psi7a
      data.HN.carriers.d0Right data.HN.carriers.delta1) :
    dualFrequencyAction data.m3LiveCoeffMap T
        (eq29ClearedK3TargetP (phi5 := data.HN.carriers.phi5)
          (phi6 := data.HN.carriers.phi6) k) =
      dualFrequencyAction data.m3LiveCoeffMap T
        (eq29ClearedK3TargetQ (phi5 := data.HN.carriers.phi5)
          (phi6 := data.HN.carriers.phi6) k) := by
  rw [data.dualFrequencyAction_m3LiveCoeffMap_K3TargetP,
    data.dualFrequencyAction_m3LiveCoeffMap_K3TargetQ]
  exact data.dualFrequencyAction_m3K3SourceMap_eq_m3K3SourceMapQ T k

/--
The K₁ source `termOneK1SourceOfRoles data shared left freq` does not depend on `freq`, the
frozen `(Z,B)` residual block: it reads only the shared and private-left role blocks. This is
the K₁ analogue of `termOneLiveFreqOfRoles_freq_irrel` and holds by `rfl`. It allows the
multiplicity `card (TermOneFreq)` to be expanded as a sum over `freq`. -/
theorem termOneK1SourceOfRoles_freq_irrel {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (shared : Eq29.ClearedFrequency.TermOneShared V data.HN.carriers.sigma1
      data.HN.carriers.sigma2 data.HN.carriers.d0Right)
    (left : Eq29.ClearedFrequency.TermOneLeft V data.HN.carriers.psi7a
      data.HN.carriers.delta1 data.HN.carriers.phi5 data.HN.carriers.phi6)
    (freq freq' : Eq29.ClearedFrequency.TermOneFreq V data.HN.carriers.sigma3
      data.HN.carriers.sigma4) :
    termOneK1SourceOfRoles data shared left freq =
      termOneK1SourceOfRoles data shared left freq' := by
  rfl

/--
The K₁ source determines its role blocks: if `termOneK1SourceOfRoles data shared left freq`
equals `termOneK1SourceOfRoles data shared' left' freq'`, then `shared = shared'` and
`left = left'`. The source places the seven components
`shared.W, shared.Y, shared.D, left.Q, left.N, left.P, left.T` in seven distinct K₁ slots, and
the proof compares the two sources slot by slot. Together with
`termOneK1SourceOfRoles_freq_irrel`, this describes the fibers of the condition
`dualFrequencyAction m1K1SourceMap x = termOneK1SourceOfRoles …` in the change of variables of
the Term₁ bound. -/
theorem termOneK1SourceOfRoles_injective_roles {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (shared shared' : Eq29.ClearedFrequency.TermOneShared V
      data.HN.carriers.sigma1 data.HN.carriers.sigma2 data.HN.carriers.d0Right)
    (left left' : Eq29.ClearedFrequency.TermOneLeft V data.HN.carriers.psi7a
      data.HN.carriers.delta1 data.HN.carriers.phi5 data.HN.carriers.phi6)
    (freq freq' : Eq29.ClearedFrequency.TermOneFreq V data.HN.carriers.sigma3
      data.HN.carriers.sigma4)
    (h : termOneK1SourceOfRoles data shared left freq =
        termOneK1SourceOfRoles data shared' left' freq') :
    shared = shared' ∧ left = left' := by
  classical
  obtain ⟨W, Y, D⟩ := shared
  obtain ⟨W', Y', D'⟩ := shared'
  obtain ⟨Q, N, P, T⟩ := left
  obtain ⟨Q', N', P', T'⟩ := left'
  have hslot : ∀ k, termOneK1SourceOfRoles data ⟨W, Y, D⟩ ⟨Q, N, P, T⟩ freq k =
      termOneK1SourceOfRoles data ⟨W', Y', D'⟩ ⟨Q', N', P', T'⟩ freq' k :=
    fun k => congrFun h k
  have hW : W = W' := by
    funext i
    simpa [termOneK1SourceOfRoles, eq29ClearedK1SourceOf,
      Eq29.ClearedFrequency.ofForcedProduct,
      Eq29.ClearedFrequency.forcedProductEquivTermOneRoles] using
      hslot (Sum.inl (Sum.inl (Sum.inl (Sum.inl i))))
  have hY : Y = Y' := by
    funext i
    simpa [termOneK1SourceOfRoles, eq29ClearedK1SourceOf,
      Eq29.ClearedFrequency.ofForcedProduct,
      Eq29.ClearedFrequency.forcedProductEquivTermOneRoles] using
      hslot (Sum.inl (Sum.inl (Sum.inl (Sum.inr i))))
  have hP : P = P' := by
    funext i
    simpa [termOneK1SourceOfRoles, eq29ClearedK1SourceOf,
      Eq29.ClearedFrequency.ofForcedProduct,
      Eq29.ClearedFrequency.forcedProductEquivTermOneRoles] using
      hslot (Sum.inl (Sum.inl (Sum.inr i)))
  have hT : T = T' := by
    funext i
    simpa [termOneK1SourceOfRoles, eq29ClearedK1SourceOf,
      Eq29.ClearedFrequency.ofForcedProduct,
      Eq29.ClearedFrequency.forcedProductEquivTermOneRoles] using
      hslot (Sum.inl (Sum.inr i))
  have hQ : Q = Q' := by
    funext i
    simpa [termOneK1SourceOfRoles, eq29ClearedK1SourceOf,
      Eq29.ClearedFrequency.ofForcedProduct,
      Eq29.ClearedFrequency.forcedProductEquivTermOneRoles] using
      hslot (Sum.inr (Sum.inl (Sum.inl i)))
  have hD : D = D' := by
    funext i
    simpa [termOneK1SourceOfRoles, eq29ClearedK1SourceOf,
      Eq29.ClearedFrequency.ofForcedProduct,
      Eq29.ClearedFrequency.forcedProductEquivTermOneRoles] using
      hslot (Sum.inr (Sum.inl (Sum.inr i)))
  have hN : N = N' := by
    funext i
    simpa [termOneK1SourceOfRoles, eq29ClearedK1SourceOf,
      Eq29.ClearedFrequency.ofForcedProduct,
      Eq29.ClearedFrequency.forcedProductEquivTermOneRoles] using
      hslot (Sum.inr (Sum.inr i))
  exact ⟨by rw [hW, hY, hD], by rw [hQ, hN, hP, hT]⟩

/-! ## Fourier-chain lemmas for the first-factor mass identity -/

/--
Summing the Fourier coefficient of `H` over all prefix frequencies `u : Fin s → V`, with the
tail frequency `rest` fixed, gives the Fourier coefficient at `rest` of the zero-prefix
restriction `z ↦ H (0 ++ z)`. This is the prefix-frequency collapse of step (2) in §7 of
TR18-006. It is `fourierCoeff_restrict_fixedStatic` with the fixed prefix value `0`, where every
character weight `hCharacter B u 0` equals `1` (`hCharacter_zero_vertex`). No factor `|V|^s`
appears because `fourierCoeff` is normalized as an average. -/
theorem sum_fourierCoeff_append_eq_fourierCoeff_zeroPrefix {s m : ℕ} {V : Type v}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (B : Pairing V) (hB : PairingOrthogonal B)
    (H : HVertex (Fin (s + m)) V → ℝ) (rest : Fin m → V) :
    (∑ u : Fin s → V, fourierCoeff B H (Fin.append u rest)) =
      fourierCoeff B
        (fun z : HVertex (Fin m) V => H (Fin.append (0 : HVertex (Fin s) V) z)) rest := by
  rw [fourierCoeff_restrict_fixedStatic B hB H (0 : HVertex (Fin s) V) rest]
  refine Finset.sum_congr rfl (fun u _ => ?_)
  rw [hCharacter_zero_vertex, mul_one]

/--
The Lemma 3.20 restricted Fourier mass `lemma320RestrictedFourierMass B H A` equals the sum of
`(fourierCoeff B H (Qf ++ (A ++ Tf)))²` over `Qf : Fin t → V` and `Tf : Fin q → V`, that is, the
squared Fourier mass of `H` on frequencies whose middle `p`-block is `A`. It is the prefix
Parseval identity
`avg_sum_prefixFourierCoefficientFunction_sq_eq_sum_fourierCoeff_append_append_sq`
(step (3) in §7 of TR18-006). -/
theorem lemma320RestrictedFourierMass_eq_sum_sq {t p q : ℕ} {V : Type v}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (B : Pairing V) (hB : PairingOrthogonal B)
    (H : HVertex (Fin (t + (p + q))) V → ℝ) (A : Fin p → V) :
    lemma320RestrictedFourierMass B H A =
      ∑ Qf : Fin t → V, ∑ Tf : Fin q → V,
        (fourierCoeff B H (Fin.append Qf (Fin.append A Tf))) ^ 2 := by
  unfold lemma320RestrictedFourierMass
  exact avg_sum_prefixFourierCoefficientFunction_sq_eq_sum_fourierCoeff_append_append_sq B hB H A

/-! ### Reindexing lemmas for the first-factor mass identity

`Fin.append` and `finTupleCast` reindexings of frequency sums, used together with
`sum_fourierCoeff_append_eq_fourierCoeff_zeroPrefix` and
`lemma320RestrictedFourierMass_eq_sum_sq` in the Term₁ first-factor bound
`termOne_reprClearedAvgSq_le_restrictedMass_semidiagonal`. -/

/--
Summing over four frequency blocks `Q, N, P, T`, with `g` applied to the left-associated
concatenation `((Q ++ N) ++ P) ++ T`, equals summing `g` over `Fin (a+b+c+d) → V`. It follows by
repeated `sum_finAppend_eq_sum`. -/
theorem sum_finAppend4_eq_sum {a b c d : ℕ} {V : Type v} [Fintype V]
    (g : (Fin (a + b + c + d) → V) → ℝ) :
    (∑ Q : Fin a → V, ∑ N : Fin b → V, ∑ P : Fin c → V, ∑ T : Fin d → V,
      g (Fin.append (Fin.append (Fin.append Q N) P) T)) =
      ∑ S : Fin (a + b + c + d) → V, g S := by
  calc
    (∑ Q : Fin a → V, ∑ N : Fin b → V, ∑ P : Fin c → V, ∑ T : Fin d → V,
        g (Fin.append (Fin.append (Fin.append Q N) P) T))
        = ∑ Y : Fin (a + b) → V, ∑ P : Fin c → V, ∑ T : Fin d → V,
            g (Fin.append (Fin.append Y P) T) :=
          sum_finAppend_eq_sum
            (fun Y => ∑ P : Fin c → V, ∑ T : Fin d → V, g (Fin.append (Fin.append Y P) T))
    _ = ∑ Z : Fin ((a + b) + c) → V, ∑ T : Fin d → V, g (Fin.append Z T) :=
          sum_finAppend_eq_sum (fun Z => ∑ T : Fin d → V, g (Fin.append Z T))
    _ = ∑ S : Fin (a + b + c + d) → V, g S := sum_finAppend_eq_sum g

/--
Three-block `Fin.append` reindexing: summing over `W, Y, D` with `g` applied to
`(W ++ Y) ++ D` equals summing `g` over `Fin (a+b+c) → V`. The shared Term₁ block is stored in
this nesting.
-/
theorem sum_finAppend3_eq_sum {a b c : ℕ} {V : Type v} [Fintype V]
    (g : (Fin (a + b + c) → V) → ℝ) :
    (∑ W : Fin a → V, ∑ Y : Fin b → V, ∑ D : Fin c → V,
      g (Fin.append (Fin.append W Y) D)) =
      ∑ S : Fin (a + b + c) → V, g S := by
  calc
    (∑ W : Fin a → V, ∑ Y : Fin b → V, ∑ D : Fin c → V,
        g (Fin.append (Fin.append W Y) D))
        = ∑ WY : Fin (a + b) → V, ∑ D : Fin c → V,
            g (Fin.append WY D) :=
          sum_finAppend_eq_sum (fun WY => ∑ D : Fin c → V, g (Fin.append WY D))
    _ = ∑ S : Fin (a + b + c) → V, g S := sum_finAppend_eq_sum g

/--
Summing over `TermOneShared` with `g` applied to the concatenation `(W ++ Y) ++ D` of its
components equals summing `g` over the flattened shared `p`-block frequency.
-/
theorem sum_termOneShared_append_eq_sum {V : Type v} [Fintype V]
    (sigma1 sigma2 d0Right : ℕ)
    (g : (Fin (sigma1 + sigma2 + d0Right) → V) → ℝ) :
    (∑ shared : Eq29.ClearedFrequency.TermOneShared V sigma1 sigma2 d0Right,
      g (Fin.append (Fin.append shared.W shared.Y) shared.D)) =
      ∑ S : Fin (sigma1 + sigma2 + d0Right) → V, g S := by
  classical
  have htuple :
      (∑ shared : Eq29.ClearedFrequency.TermOneShared V sigma1 sigma2 d0Right,
        g (Fin.append (Fin.append shared.W shared.Y) shared.D)) =
        ∑ W : Fin sigma1 → V, ∑ Y : Fin sigma2 → V, ∑ D : Fin d0Right → V,
          g (Fin.append (Fin.append W Y) D) := by
    rw [Fintype.sum_equiv
      (Eq29.ClearedFrequency.termOneSharedEquivTuple V sigma1 sigma2 d0Right)
      (fun shared => g (Fin.append (Fin.append shared.W shared.Y) shared.D))
      (fun tup => g (Fin.append (Fin.append tup.1 tup.2.1) tup.2.2))
      (fun shared => rfl)]
    simp [Fintype.sum_prod_type]
  rw [htuple]
  exact sum_finAppend3_eq_sum g

/--
Summing over `TermOneLeft` with `g` applied to the concatenation `((Q ++ N) ++ P) ++ T` of its
components equals summing `g` over the flattened `q`-block frequency
`Fin (psi7a+delta1+phi5+phi6) → V`. The proof uses the equivalence `termOneLeftEquivTuple` with
a tuple, `Fintype.sum_prod_type`, and `sum_finAppend4_eq_sum`. -/
theorem sum_termOneLeft_append_eq_sum {V : Type v} [Fintype V]
    (psi7a delta1 phi5 phi6 : ℕ)
    (g : (Fin (psi7a + delta1 + phi5 + phi6) → V) → ℝ) :
    (∑ left : Eq29.ClearedFrequency.TermOneLeft V psi7a delta1 phi5 phi6,
      g (Fin.append (Fin.append (Fin.append left.Q left.N) left.P) left.T)) =
      ∑ S : Fin (psi7a + delta1 + phi5 + phi6) → V, g S := by
  classical
  have htuple :
      (∑ left : Eq29.ClearedFrequency.TermOneLeft V psi7a delta1 phi5 phi6,
        g (Fin.append (Fin.append (Fin.append left.Q left.N) left.P) left.T)) =
        ∑ Q : Fin psi7a → V, ∑ N : Fin delta1 → V, ∑ P : Fin phi5 → V, ∑ T : Fin phi6 → V,
          g (Fin.append (Fin.append (Fin.append Q N) P) T) := by
    rw [Fintype.sum_equiv
      (Eq29.ClearedFrequency.termOneLeftEquivTuple V psi7a delta1 phi5 phi6)
      (fun left => g (Fin.append (Fin.append (Fin.append left.Q left.N) left.P) left.T))
      (fun tup => g (Fin.append (Fin.append (Fin.append tup.1 tup.2.1) tup.2.2.1) tup.2.2.2))
      (fun left => rfl)]
    simp [Fintype.sum_prod_type]
  rw [htuple]
  exact sum_finAppend4_eq_sum g

/--
Summing over the shared `(W,Y,D)` block and the private-left `(Q,N,P,T)` block, with `g`
applied to the concatenation of their tails, equals summing `g` over the flattened `p + q`
tail of the rank-layout coordinates.
-/
theorem sum_termOneSharedLeftTail_eq_sum {V : Type v} [Fintype V]
    (sigma1 sigma2 d0Right psi7a delta1 phi5 phi6 : ℕ)
    (g :
      (Fin ((sigma1 + sigma2 + d0Right) + (psi7a + delta1 + phi5 + phi6)) → V) →
        ℝ) :
    (∑ shared : Eq29.ClearedFrequency.TermOneShared V sigma1 sigma2 d0Right,
      ∑ left : Eq29.ClearedFrequency.TermOneLeft V psi7a delta1 phi5 phi6,
        g (Fin.append (termOneSharedTail shared) (termOneLeftTail left))) =
      ∑ roles :
        Fin ((sigma1 + sigma2 + d0Right) + (psi7a + delta1 + phi5 + phi6)) → V,
        g roles := by
  classical
  calc
    (∑ shared : Eq29.ClearedFrequency.TermOneShared V sigma1 sigma2 d0Right,
      ∑ left : Eq29.ClearedFrequency.TermOneLeft V psi7a delta1 phi5 phi6,
        g (Fin.append (termOneSharedTail shared) (termOneLeftTail left)))
        = ∑ shared : Eq29.ClearedFrequency.TermOneShared V sigma1 sigma2 d0Right,
            ∑ leftTail : Fin (psi7a + delta1 + phi5 + phi6) → V,
              g (Fin.append (termOneSharedTail shared) leftTail) := by
          apply Finset.sum_congr rfl
          intro shared _
          exact sum_termOneLeft_append_eq_sum psi7a delta1 phi5 phi6
            (fun leftTail => g (Fin.append (termOneSharedTail shared) leftTail))
    _ = ∑ sharedTail : Fin (sigma1 + sigma2 + d0Right) → V,
          ∑ leftTail : Fin (psi7a + delta1 + phi5 + phi6) → V,
            g (Fin.append sharedTail leftTail) := by
          exact sum_termOneShared_append_eq_sum sigma1 sigma2 d0Right
            (fun sharedTail =>
              ∑ leftTail : Fin (psi7a + delta1 + phi5 + phi6) → V,
                g (Fin.append sharedTail leftTail))
    _ = ∑ roles :
          Fin ((sigma1 + sigma2 + d0Right) + (psi7a + delta1 + phi5 + phi6)) → V,
          g roles := sum_finAppend_eq_sum g

/--
Summing `g (finTupleCast h (pref ++ (Qt ++ roles)))` over blocks `pref`, `Qt`, `roles` of sizes
`s`, `t`, `p + q` equals summing `g` over `Fin n → V`. The proof merges `Qt` with `roles`, then
merges the prefix, and transports along `finTupleCast h`. This is the coordinate identity
behind `sum_termOneRankLayoutFrequency_eq_sum`.
-/
theorem sum_rankLayoutFinTupleCast_eq_sum
    {s t p q n : ℕ} {V : Type v} [Fintype V]
    (h : s + (t + (p + q)) = n) (g : (Fin n → V) → ℝ) :
    (∑ pref : Fin s → V, ∑ Qt : Fin t → V, ∑ roles : Fin (p + q) → V,
      g (finTupleCast h (Fin.append pref (Fin.append Qt roles)))) =
      ∑ T : Fin n → V, g T := by
  calc
    (∑ pref : Fin s → V, ∑ Qt : Fin t → V, ∑ roles : Fin (p + q) → V,
      g (finTupleCast h (Fin.append pref (Fin.append Qt roles))))
        = ∑ pref : Fin s → V, ∑ tail : Fin (t + (p + q)) → V,
            g (finTupleCast h (Fin.append pref tail)) := by
          apply Finset.sum_congr rfl
          intro pref _
          exact sum_finAppend_eq_sum
            (fun tail => g (finTupleCast h (Fin.append pref tail)))
    _ = ∑ S : Fin (s + (t + (p + q))) → V, g (finTupleCast h S) :=
          sum_finAppend_eq_sum (fun S => g (finTupleCast h S))
    _ = ∑ T : Fin n → V, g T := by
          exact Equiv.sum_comp (finTupleCastEquiv h) g

/--
A sum of `g` over all frequencies `T : Fin idx.1 → V` equals the sum over the rank-layout
coordinates `(pref, Qt, shared, left)` of `g (termOneRankLayoutFrequency data pref Qt shared left)`.
This is the sum form of `termOneRankLayoutFrequency_eq_iff`, used before the source-filter
collapse of the M₁ first factor in Lemma 7.2.
-/
theorem sum_termOneRankLayoutFrequency_eq_sum
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V]
    (data : Basis26.NormalForm A)
    (g : (Fin idx.1 → V) → ℝ) :
    (∑ pref :
        Fin (idx.1 -
          ((data.HN.carriers.r13 + data.HN.carriers.deltaTail +
              data.HN.carriers.omega1 + data.HN.carriers.omega2 +
              data.HN.carriers.v + data.HN.carriers.gammaBar) +
            ((data.HN.carriers.sigma1 + data.HN.carriers.sigma2 +
                data.HN.carriers.d0Right) +
              (data.HN.carriers.psi7a + data.HN.carriers.delta1 +
                data.HN.carriers.phi5 + data.HN.carriers.phi6)))) → V,
      ∑ Qt : Fin (data.HN.carriers.r13 + data.HN.carriers.deltaTail +
          data.HN.carriers.omega1 + data.HN.carriers.omega2 +
          data.HN.carriers.v + data.HN.carriers.gammaBar) → V,
        ∑ shared :
          Eq29.ClearedFrequency.TermOneShared V data.HN.carriers.sigma1
            data.HN.carriers.sigma2 data.HN.carriers.d0Right,
          ∑ left :
            Eq29.ClearedFrequency.TermOneLeft V data.HN.carriers.psi7a
              data.HN.carriers.delta1 data.HN.carriers.phi5 data.HN.carriers.phi6,
            g (termOneRankLayoutFrequency data pref Qt shared left)) =
      ∑ T : Fin idx.1 → V, g T := by
  classical
  simp only [termOneRankLayoutFrequency, termOneSharedTail, termOneLeftTail]
  calc
    (∑ pref :
        Fin (idx.1 -
          ((data.HN.carriers.r13 + data.HN.carriers.deltaTail +
              data.HN.carriers.omega1 + data.HN.carriers.omega2 +
              data.HN.carriers.v + data.HN.carriers.gammaBar) +
            ((data.HN.carriers.sigma1 + data.HN.carriers.sigma2 +
                data.HN.carriers.d0Right) +
              (data.HN.carriers.psi7a + data.HN.carriers.delta1 +
                data.HN.carriers.phi5 + data.HN.carriers.phi6)))) → V,
      ∑ Qt : Fin (data.HN.carriers.r13 + data.HN.carriers.deltaTail +
          data.HN.carriers.omega1 + data.HN.carriers.omega2 +
          data.HN.carriers.v + data.HN.carriers.gammaBar) → V,
        ∑ shared :
          Eq29.ClearedFrequency.TermOneShared V data.HN.carriers.sigma1
            data.HN.carriers.sigma2 data.HN.carriers.d0Right,
          ∑ left :
            Eq29.ClearedFrequency.TermOneLeft V data.HN.carriers.psi7a
              data.HN.carriers.delta1 data.HN.carriers.phi5 data.HN.carriers.phi6,
            g (finTupleCast (termOnePrefixRankLayout_data data)
              (Fin.append pref
                (Fin.append Qt
                  (Fin.append
                    (Fin.append (Fin.append shared.W shared.Y) shared.D)
                    (Fin.append (Fin.append (Fin.append left.Q left.N) left.P)
                      left.T)))))) =
        ∑ pref :
          Fin (idx.1 -
            ((data.HN.carriers.r13 + data.HN.carriers.deltaTail +
                data.HN.carriers.omega1 + data.HN.carriers.omega2 +
                data.HN.carriers.v + data.HN.carriers.gammaBar) +
              ((data.HN.carriers.sigma1 + data.HN.carriers.sigma2 +
                  data.HN.carriers.d0Right) +
                (data.HN.carriers.psi7a + data.HN.carriers.delta1 +
                  data.HN.carriers.phi5 + data.HN.carriers.phi6)))) → V,
          ∑ Qt : Fin (data.HN.carriers.r13 + data.HN.carriers.deltaTail +
              data.HN.carriers.omega1 + data.HN.carriers.omega2 +
              data.HN.carriers.v + data.HN.carriers.gammaBar) → V,
            ∑ roles :
              Fin ((data.HN.carriers.sigma1 + data.HN.carriers.sigma2 +
                    data.HN.carriers.d0Right) +
                  (data.HN.carriers.psi7a + data.HN.carriers.delta1 +
                    data.HN.carriers.phi5 + data.HN.carriers.phi6)) → V,
              g (finTupleCast (termOnePrefixRankLayout_data data)
                (Fin.append pref (Fin.append Qt roles))) := by
          apply Finset.sum_congr rfl
          intro pref _
          apply Finset.sum_congr rfl
          intro Qt _
          exact sum_termOneSharedLeftTail_eq_sum data.HN.carriers.sigma1
            data.HN.carriers.sigma2 data.HN.carriers.d0Right
            data.HN.carriers.psi7a data.HN.carriers.delta1
            data.HN.carriers.phi5 data.HN.carriers.phi6
            (fun roles =>
              g (finTupleCast (termOnePrefixRankLayout_data data)
                (Fin.append pref (Fin.append Qt roles))))
    _ = ∑ T : Fin idx.1 → V, g T :=
          sum_rankLayoutFinTupleCast_eq_sum (termOnePrefixRankLayout_data data) g

/--
Paired form of `sum_termOneRankLayoutFrequency_eq_sum`: a sum of `g T1 T3` over pairs of
frequencies (the first and third) equals the sum over two independent copies of the rank-layout
coordinates `(pref, Qt, shared, left)`. In the Lemma 7.2 source-filter collapse, the M₁ filter
then forces the two copies to agree on their non-prefix role blocks.
-/
theorem sum_termOneRankLayoutFrequency_pair_eq_sum
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V]
    (data : Basis26.NormalForm A)
    (g : (Fin idx.1 → V) → (Fin idx.1 → V) → ℝ) :
    (∑ pref1 :
        Fin (idx.1 -
          ((data.HN.carriers.r13 + data.HN.carriers.deltaTail +
              data.HN.carriers.omega1 + data.HN.carriers.omega2 +
              data.HN.carriers.v + data.HN.carriers.gammaBar) +
            ((data.HN.carriers.sigma1 + data.HN.carriers.sigma2 +
                data.HN.carriers.d0Right) +
              (data.HN.carriers.psi7a + data.HN.carriers.delta1 +
                data.HN.carriers.phi5 + data.HN.carriers.phi6)))) → V,
      ∑ Qt1 : Fin (data.HN.carriers.r13 + data.HN.carriers.deltaTail +
          data.HN.carriers.omega1 + data.HN.carriers.omega2 +
          data.HN.carriers.v + data.HN.carriers.gammaBar) → V,
        ∑ shared1 :
          Eq29.ClearedFrequency.TermOneShared V data.HN.carriers.sigma1
            data.HN.carriers.sigma2 data.HN.carriers.d0Right,
          ∑ left1 :
            Eq29.ClearedFrequency.TermOneLeft V data.HN.carriers.psi7a
              data.HN.carriers.delta1 data.HN.carriers.phi5 data.HN.carriers.phi6,
            ∑ pref2 :
              Fin (idx.1 -
                ((data.HN.carriers.r13 + data.HN.carriers.deltaTail +
                    data.HN.carriers.omega1 + data.HN.carriers.omega2 +
                    data.HN.carriers.v + data.HN.carriers.gammaBar) +
                  ((data.HN.carriers.sigma1 + data.HN.carriers.sigma2 +
                      data.HN.carriers.d0Right) +
                    (data.HN.carriers.psi7a + data.HN.carriers.delta1 +
                      data.HN.carriers.phi5 + data.HN.carriers.phi6)))) → V,
              ∑ Qt2 : Fin (data.HN.carriers.r13 + data.HN.carriers.deltaTail +
                  data.HN.carriers.omega1 + data.HN.carriers.omega2 +
                  data.HN.carriers.v + data.HN.carriers.gammaBar) → V,
                ∑ shared2 :
                  Eq29.ClearedFrequency.TermOneShared V data.HN.carriers.sigma1
                    data.HN.carriers.sigma2 data.HN.carriers.d0Right,
                  ∑ left2 :
                    Eq29.ClearedFrequency.TermOneLeft V data.HN.carriers.psi7a
                      data.HN.carriers.delta1 data.HN.carriers.phi5 data.HN.carriers.phi6,
                    g (termOneRankLayoutFrequency data pref1 Qt1 shared1 left1)
                      (termOneRankLayoutFrequency data pref2 Qt2 shared2 left2)) =
      ∑ T1 : Fin idx.1 → V, ∑ T3 : Fin idx.1 → V, g T1 T3 := by
  classical
  calc
    (∑ pref1 :
        Fin (idx.1 -
          ((data.HN.carriers.r13 + data.HN.carriers.deltaTail +
              data.HN.carriers.omega1 + data.HN.carriers.omega2 +
              data.HN.carriers.v + data.HN.carriers.gammaBar) +
            ((data.HN.carriers.sigma1 + data.HN.carriers.sigma2 +
                data.HN.carriers.d0Right) +
              (data.HN.carriers.psi7a + data.HN.carriers.delta1 +
                data.HN.carriers.phi5 + data.HN.carriers.phi6)))) → V,
      ∑ Qt1 : Fin (data.HN.carriers.r13 + data.HN.carriers.deltaTail +
          data.HN.carriers.omega1 + data.HN.carriers.omega2 +
          data.HN.carriers.v + data.HN.carriers.gammaBar) → V,
        ∑ shared1 :
          Eq29.ClearedFrequency.TermOneShared V data.HN.carriers.sigma1
            data.HN.carriers.sigma2 data.HN.carriers.d0Right,
          ∑ left1 :
            Eq29.ClearedFrequency.TermOneLeft V data.HN.carriers.psi7a
              data.HN.carriers.delta1 data.HN.carriers.phi5 data.HN.carriers.phi6,
            ∑ pref2 :
              Fin (idx.1 -
                ((data.HN.carriers.r13 + data.HN.carriers.deltaTail +
                    data.HN.carriers.omega1 + data.HN.carriers.omega2 +
                    data.HN.carriers.v + data.HN.carriers.gammaBar) +
                  ((data.HN.carriers.sigma1 + data.HN.carriers.sigma2 +
                      data.HN.carriers.d0Right) +
                    (data.HN.carriers.psi7a + data.HN.carriers.delta1 +
                      data.HN.carriers.phi5 + data.HN.carriers.phi6)))) → V,
              ∑ Qt2 : Fin (data.HN.carriers.r13 + data.HN.carriers.deltaTail +
                  data.HN.carriers.omega1 + data.HN.carriers.omega2 +
                  data.HN.carriers.v + data.HN.carriers.gammaBar) → V,
                ∑ shared2 :
                  Eq29.ClearedFrequency.TermOneShared V data.HN.carriers.sigma1
                    data.HN.carriers.sigma2 data.HN.carriers.d0Right,
                  ∑ left2 :
                    Eq29.ClearedFrequency.TermOneLeft V data.HN.carriers.psi7a
                      data.HN.carriers.delta1 data.HN.carriers.phi5 data.HN.carriers.phi6,
                    g (termOneRankLayoutFrequency data pref1 Qt1 shared1 left1)
                      (termOneRankLayoutFrequency data pref2 Qt2 shared2 left2))
        = ∑ pref1 :
            Fin (idx.1 -
              ((data.HN.carriers.r13 + data.HN.carriers.deltaTail +
                  data.HN.carriers.omega1 + data.HN.carriers.omega2 +
                  data.HN.carriers.v + data.HN.carriers.gammaBar) +
                ((data.HN.carriers.sigma1 + data.HN.carriers.sigma2 +
                    data.HN.carriers.d0Right) +
                  (data.HN.carriers.psi7a + data.HN.carriers.delta1 +
                    data.HN.carriers.phi5 + data.HN.carriers.phi6)))) → V,
          ∑ Qt1 : Fin (data.HN.carriers.r13 + data.HN.carriers.deltaTail +
              data.HN.carriers.omega1 + data.HN.carriers.omega2 +
              data.HN.carriers.v + data.HN.carriers.gammaBar) → V,
            ∑ shared1 :
              Eq29.ClearedFrequency.TermOneShared V data.HN.carriers.sigma1
                data.HN.carriers.sigma2 data.HN.carriers.d0Right,
              ∑ left1 :
                Eq29.ClearedFrequency.TermOneLeft V data.HN.carriers.psi7a
                  data.HN.carriers.delta1 data.HN.carriers.phi5 data.HN.carriers.phi6,
                ∑ T3 : Fin idx.1 → V,
                  g (termOneRankLayoutFrequency data pref1 Qt1 shared1 left1) T3 := by
          apply Finset.sum_congr rfl
          intro pref1 _
          apply Finset.sum_congr rfl
          intro Qt1 _
          apply Finset.sum_congr rfl
          intro shared1 _
          apply Finset.sum_congr rfl
          intro left1 _
          exact sum_termOneRankLayoutFrequency_eq_sum data
            (fun T3 => g (termOneRankLayoutFrequency data pref1 Qt1 shared1 left1) T3)
    _ = ∑ T1 : Fin idx.1 → V, ∑ T3 : Fin idx.1 → V, g T1 T3 :=
          sum_termOneRankLayoutFrequency_eq_sum data (fun T1 => ∑ T3 : Fin idx.1 → V, g T1 T3)

end Grassmann.Pseudorandom
