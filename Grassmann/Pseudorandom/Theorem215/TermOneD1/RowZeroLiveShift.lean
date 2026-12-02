import Grassmann.Pseudorandom.Theorem215.TermOne.AffineStaticReindex

/-!
# The row-0 live shift and Gram-square identities

Part of the proof of Lemma 7.2 of Khot–Minzer–Safra, *Pseudorandom sets in Grassmann graph have
near-perfect expansion* (ECCC TR18-006), D1 case of Term₁ (the `termOneD1…` declarations, with
the four frequencies grouped into the first/third pair `(T₁, T₃)` and the companion pair
`(T₂, T₄)`). Term₁ of the Cauchy–Schwarz bound (30) pairs `λ₁` (matrix `M₁`) with `λ₃` (`M₃`);
"row 0" and "row 2" are the coefficient maps of `M₁` and `M₃` (Lean indices are 0-based), and
the live coordinates are the variables of the §7 `K_s` expansions. A rank layout
`((pref, Qt), (shared, left))` (`termOneRankLayoutFrequency`, the layout of Lemma 3.20) is a free
prefix, the block `Qt` of private static batches, and the Lemma 7.2 role blocks
`shared = (W,Y,D)` and `left = (Q,N,P,T)` of equation (29).

The file defines the live row-0 frequency `termOneD1LayoutRowZeroLiveShift` of a single rank
layout and shows that it is the Section 7 role frequency `T1(shared, left)`, independent of the
prefix and of `Qt`. It writes the fixed-static shifted companion mass as a sum over the `K₃`
target coordinates (the live coordinates read by the `K₃` source of `λ₃`) and their complement,
and moves the signed first/third coefficient sum inside the static average.

The second half proves generic identities over an `F2`-module: a sum over pairs `(a, b)` of a
shifted autocorrelation weighted by `coeff a * coeff b` and a character is a sum of squares
(the signed square of Lemma 7.2), with averaged and pair-indexed variants, and an injective
family of characters makes the averaged square diagonal.

Statements with the hypothesis `hb : data.form18Basis = data.migratedForm18Basis` assume that
the form-(18) coordinates are those of basis (26).
-/

noncomputable section

namespace Grassmann.Pseudorandom


open Fourier.NormalForm

universe v

open Boolean
/-- The live row-0 frequency of one Term₁ rank layout: the dual action of the M₁ live coefficient
map `m1LiveCoeffMap` on its frequency. -/
def termOneD1LayoutRowZeroLiveShift
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (x : termOneD1LayoutIndex data V) : termOneD1LiveIndex data → V :=
  dualFrequencyAction data.m1LiveCoeffMap (termOneD1LayoutFrequency data x)

open Boolean
/-- When `data.form18Basis = data.migratedForm18Basis`, the live row-0 frequency of a rank layout
`((pref, Qt), (shared, left))` is its Section 7 role frequency `T1(shared, left)`
(`termOneLiveFreqOfRoles` at zero `(Z, B)` frequency), so it does not depend on `pref` or `Qt`. -/
theorem termOneD1LayoutRowZeroLiveShift_eq_roleFrequency
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (hb :
      data.form18Basis = data.migratedForm18Basis)
    (x : termOneD1LayoutIndex data V) :
    termOneD1LayoutRowZeroLiveShift data x =
      termOneLiveFreqOfRoles data x.2.1 x.2.2
        ({ Z := 0, B := 0 } :
          Eq29.ClearedFrequency.TermOneFreq V data.HN.carriers.sigma3
            data.HN.carriers.sigma4) := by
  classical
  rcases x with ⟨⟨pref, Qt⟩, ⟨shared, left⟩⟩
  unfold termOneD1LayoutRowZeroLiveShift termOneD1LayoutFrequency
  rw [m1LiveCoeffMap_eq_K1Map_comp A data (Basis26.readsM1Block_of_migrated data hb),
    ← dualFrequencyAction_comp]
  change dualFrequencyAction
      (eq29ClearedK1Map data.HN.carriers.sigma1
        data.HN.carriers.sigma2 data.HN.carriers.sigma3
        data.HN.carriers.sigma4 data.HN.carriers.phi5
        data.HN.carriers.phi6 data.HN.carriers.psi7a
        data.HN.carriers.d0Right data.HN.carriers.delta1)
      (dualFrequencyAction data.m1K1SourceMap
        (termOneRankLayoutFrequency data pref Qt shared left)) = _
  simp only [termOneRankLayoutFrequency]
  unfold termOneSharedTail termOneLeftTail
  rw [
    termOne_m1K1Source_rankLayout_eq data pref Qt shared left
      ({ Z := 0, B := 0 } :
        Eq29.ClearedFrequency.TermOneFreq V data.HN.carriers.sigma3
          data.HN.carriers.sigma4),
    ← termOneLiveFreqOfRoles_eq_dualFrequencyAction_K1Map]

open Boolean
/-- The fixed-static shifted companion mass of a first/third pair `x`, with the live frequency
split into its `K₃` target part `selected` and the complement part (reassembled by
`eq29ClearedK3TargetPAssemble`): a sum over both parts of the static average of the character
times the two row-2 fixed-static live coefficients. -/
theorem termOneD1RowTwoFixedStaticShiftedCompanionMass_eq_K3TargetPComplementSum
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex]
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ)
    (x : termOneD1FirstPairIndex data V) :
    termOneD1RowTwoFixedStaticShiftedCompanionMass data B F x =
      ∑ selected :
          Eq29.ClearedK3Index data.HN.carriers.sigma1
            data.HN.carriers.sigma2 data.HN.carriers.sigma3
            data.HN.carriers.sigma4 data.HN.carriers.psi7a
            data.HN.carriers.d0Right data.HN.carriers.delta1 → V,
        ∑ complement :
            eq29ClearedK3TargetPComplement data.HN.carriers.sigma1
              data.HN.carriers.sigma2 data.HN.carriers.sigma3
              data.HN.carriers.sigma4 data.HN.carriers.phi5
              data.HN.carriers.phi6 data.HN.carriers.psi7a
              data.HN.carriers.d0Right data.HN.carriers.delta1 → V,
          Probability.avg
            (fun static : HVertex (termOneD1StaticIndex data) V =>
              hCharacter B (termOneD1FirstPairRowZeroStaticShift data x) static *
                termOneD1RowTwoFixedStaticLiveCoeff data B F static
                  (eq29ClearedK3TargetPAssemble
                    data.HN.carriers.sigma1 data.HN.carriers.sigma2
                    data.HN.carriers.sigma3 data.HN.carriers.sigma4
                    data.HN.carriers.phi5 data.HN.carriers.phi6
                    data.HN.carriers.psi7a data.HN.carriers.d0Right
                    data.HN.carriers.delta1 selected complement) *
                termOneD1RowTwoFixedStaticLiveCoeff data B F static
                  (eq29ClearedK3TargetPAssemble
                    data.HN.carriers.sigma1 data.HN.carriers.sigma2
                    data.HN.carriers.sigma3 data.HN.carriers.sigma4
                    data.HN.carriers.phi5 data.HN.carriers.phi6
                    data.HN.carriers.psi7a data.HN.carriers.d0Right
                    data.HN.carriers.delta1
                    (fun k =>
                      selected k +
                        termOneD1FirstPairRowZeroLiveShift data x
                          (eq29ClearedK3TargetP
                            (phi5 := data.HN.carriers.phi5)
                            (phi6 := data.HN.carriers.phi6) k))
                    (fun k =>
                      complement k +
                        termOneD1FirstPairRowZeroLiveShift data x k.1))) := by
  change
    (∑ liveFreq : termOneD1LiveIndex data → V,
      Probability.avg
        (fun static : HVertex (termOneD1StaticIndex data) V =>
          hCharacter B (termOneD1FirstPairRowZeroStaticShift data x) static *
            termOneD1RowTwoFixedStaticLiveCoeff data B F static liveFreq *
              termOneD1RowTwoFixedStaticLiveCoeff data B F static
                (fun live => liveFreq live +
                  termOneD1FirstPairRowZeroLiveShift data x live))) = _
  exact sum_cleanKVariableIndex_shifted_eq_sum_K3TargetP_complement
    data.HN.carriers.sigma1 data.HN.carriers.sigma2
    data.HN.carriers.sigma3 data.HN.carriers.sigma4
    data.HN.carriers.phi5 data.HN.carriers.phi6 data.HN.carriers.psi7a
    data.HN.carriers.d0Right data.HN.carriers.delta1
    (fun liveFreq shiftedLiveFreq =>
      Probability.avg
        (fun static : HVertex (termOneD1StaticIndex data) V =>
          hCharacter B (termOneD1FirstPairRowZeroStaticShift data x) static *
            termOneD1RowTwoFixedStaticLiveCoeff data B F static liveFreq *
              termOneD1RowTwoFixedStaticLiveCoeff data B F static
                shiftedLiveFreq))
    (termOneD1FirstPairRowZeroLiveShift data x)

open Boolean
/-- The signed sum over first/third pairs `x` of `termOneD1FirstPairCoeff x` times the
fixed-static shifted companion mass equals the sum over live frequencies of the static average
of the signed sum over `x` (Fubini; the coefficients stay signed). -/
theorem sum_termOneD1FirstPairCoeff_mul_fixedStaticCompanion_eq_liveStaticAvg
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex]
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ) :
    (∑ x : termOneD1FirstPairIndex data V,
      termOneD1FirstPairCoeff data B F x *
        termOneD1RowTwoFixedStaticShiftedCompanionMass data B F x) =
      ∑ liveFreq : termOneD1LiveIndex data → V,
        Probability.avg
          (fun static : HVertex (termOneD1StaticIndex data) V =>
            ∑ x : termOneD1FirstPairIndex data V,
              termOneD1FirstPairCoeff data B F x *
                (hCharacter B (termOneD1FirstPairRowZeroStaticShift data x) static *
                  termOneD1RowTwoFixedStaticLiveCoeff data B F static liveFreq *
                  termOneD1RowTwoFixedStaticLiveCoeff data B F static
                    (fun live => liveFreq live +
                      termOneD1FirstPairRowZeroLiveShift data x live))) := by
  classical
  unfold termOneD1RowTwoFixedStaticShiftedCompanionMass
  unfold termOneD1RowTwoFixedStaticLiveCoeff
  calc
    (∑ x : termOneD1FirstPairIndex data V,
      termOneD1FirstPairCoeff data B F x *
        ∑ liveFreq : termOneD1LiveIndex data → V,
          Probability.avg
            (fun static : HVertex (termOneD1StaticIndex data) V =>
              hCharacter B (termOneD1FirstPairRowZeroStaticShift data x) static *
                fourierCoeff B
                    (fun live : HVertex (termOneD1LiveIndex data) V =>
                      termOneD1CommonAmbientSplitRowFactor data F 2 static live)
                    liveFreq *
                  fourierCoeff B
                    (fun live : HVertex (termOneD1LiveIndex data) V =>
                      termOneD1CommonAmbientSplitRowFactor data F 2 static live)
                    (fun live => liveFreq live +
                      termOneD1FirstPairRowZeroLiveShift data x live))) =
        ∑ liveFreq : termOneD1LiveIndex data → V,
          ∑ x : termOneD1FirstPairIndex data V,
            termOneD1FirstPairCoeff data B F x *
              Probability.avg
                (fun static : HVertex (termOneD1StaticIndex data) V =>
                  hCharacter B (termOneD1FirstPairRowZeroStaticShift data x) static *
                    fourierCoeff B
                        (fun live : HVertex (termOneD1LiveIndex data) V =>
                          termOneD1CommonAmbientSplitRowFactor data F 2 static live)
                        liveFreq *
                      fourierCoeff B
                        (fun live : HVertex (termOneD1LiveIndex data) V =>
                          termOneD1CommonAmbientSplitRowFactor data F 2 static live)
                        (fun live => liveFreq live +
                          termOneD1FirstPairRowZeroLiveShift data x live)) := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro liveFreq _
      simp_rw [← Probability.avg_mul_left]
      rw [← Probability.avg_sum_comm]

/-- Over an `F2`-module, the sum over pairs `(a, b)` of
`coeff a * coeff b * χ_{σ_a + σ_b}(static) * ∑_u g(u) g(u + λ_a + λ_b)` equals
`∑_u (∑_a coeff a * χ_{σ_a}(static) * g(u + λ_a))²`. Translating `u` by `λ_a` turns each shifted
autocorrelation into a product, and the double sum becomes a square. -/
theorem sum_pair_shifted_autocorrelation_eq_sum_sq
    {X S L V : Type*}
    [Fintype X] [Fintype S] [DecidableEq S] [Fintype L] [DecidableEq L]
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (B : Pairing V) (static : HVertex S V)
    (coeff : X → ℝ) (staticShift : X → S → V) (liveShift : X → L → V)
    (g : (L → V) → ℝ) :
    (∑ a : X, ∑ b : X,
      coeff a * coeff b *
        (hCharacter B (fun s => staticShift a s + staticShift b s) static *
          ∑ u : L → V,
            g u * g (fun l => u l + liveShift a l + liveShift b l))) =
      ∑ u : L → V,
        (∑ a : X,
          coeff a * hCharacter B (staticShift a) static *
            g (fun l => u l + liveShift a l)) ^ 2 := by
  classical
  have htranslate : ∀ a b : X,
      (∑ u : L → V,
        g u * g (fun l => u l + liveShift a l + liveShift b l)) =
        ∑ u : L → V,
          g (fun l => u l + liveShift a l) *
            g (fun l => u l + liveShift b l) := by
    intro a b
    let e : (L → V) ≃ (L → V) :=
      { toFun := fun u l => u l + liveShift a l
        invFun := fun u l => u l + liveShift a l
        left_inv := by
          intro u
          funext l
          change (u l + liveShift a l) + liveShift a l = u l
          rw [add_assoc, add_self_eq_zero_of_f2, add_zero]
        right_inv := by
          intro u
          funext l
          change (u l + liveShift a l) + liveShift a l = u l
          rw [add_assoc, add_self_eq_zero_of_f2, add_zero] }
    calc
      (∑ u : L → V,
          g u * g (fun l => u l + liveShift a l + liveShift b l)) =
        ∑ u : L → V,
          g (e u) *
            g (fun l => e u l + liveShift a l + liveShift b l) := by
              exact (Equiv.sum_comp e (fun u : L → V =>
                g u * g (fun l => u l + liveShift a l + liveShift b l))).symm
      _ = ∑ u : L → V,
          g (fun l => u l + liveShift a l) *
            g (fun l => u l + liveShift b l) := by
              apply Finset.sum_congr rfl
              intro u _
              congr 2
              funext l
              change (u l + liveShift a l) + liveShift a l + liveShift b l =
                u l + liveShift b l
              rw [add_assoc (u l) (liveShift a l),
                add_self_eq_zero_of_f2, add_zero]
  calc
    (∑ a : X, ∑ b : X,
      coeff a * coeff b *
        (hCharacter B (fun s => staticShift a s + staticShift b s) static *
          ∑ u : L → V,
            g u * g (fun l => u l + liveShift a l + liveShift b l))) =
      ∑ a : X, ∑ b : X, ∑ u : L → V,
        (coeff a * hCharacter B (staticShift a) static *
            g (fun l => u l + liveShift a l)) *
          (coeff b * hCharacter B (staticShift b) static *
            g (fun l => u l + liveShift b l)) := by
        apply Finset.sum_congr rfl
        intro a _
        apply Finset.sum_congr rfl
        intro b _
        rw [hCharacter_add B (staticShift a) (staticShift b) static,
          htranslate a b, Finset.mul_sum, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro u _
        ring
    _ = ∑ a : X, ∑ u : L → V, ∑ b : X,
        (coeff a * hCharacter B (staticShift a) static *
            g (fun l => u l + liveShift a l)) *
          (coeff b * hCharacter B (staticShift b) static *
            g (fun l => u l + liveShift b l)) := by
        apply Finset.sum_congr rfl
        intro a _
        rw [Finset.sum_comm]
    _ = ∑ u : L → V, ∑ a : X, ∑ b : X,
        (coeff a * hCharacter B (staticShift a) static *
            g (fun l => u l + liveShift a l)) *
          (coeff b * hCharacter B (staticShift b) static *
            g (fun l => u l + liveShift b l)) := by
        rw [Finset.sum_comm]
    _ = ∑ u : L → V,
        (∑ a : X,
          coeff a * hCharacter B (staticShift a) static *
            g (fun l => u l + liveShift a l)) ^ 2 := by
        apply Finset.sum_congr rfl
        intro u _
        rw [finset_sum_sq_eq_sum_sum_mul]

/-- The static average of the pair sum in `sum_pair_shifted_autocorrelation_eq_sum_sq`, with `g`
allowed to depend on the static value, equals the sum over `u` of the static average of the
square. -/
theorem avg_sum_pair_shifted_autocorrelation_eq_sum_avg_sq
    {X S L V : Type*}
    [Fintype X] [Fintype S] [DecidableEq S] [Fintype L] [DecidableEq L]
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (B : Pairing V) (coeff : X → ℝ)
    (staticShift : X → S → V) (liveShift : X → L → V)
    (g : HVertex S V → (L → V) → ℝ) :
    Probability.avg (fun static : HVertex S V =>
      ∑ a : X, ∑ b : X,
        coeff a * coeff b *
          (hCharacter B (fun s => staticShift a s + staticShift b s) static *
            ∑ u : L → V,
              g static u *
                g static (fun l => u l + liveShift a l + liveShift b l))) =
      ∑ u : L → V,
        Probability.avg (fun static : HVertex S V =>
          (∑ a : X,
            coeff a * hCharacter B (staticShift a) static *
              g static (fun l => u l + liveShift a l)) ^ 2) := by
  classical
  calc
    Probability.avg (fun static : HVertex S V =>
      ∑ a : X, ∑ b : X,
        coeff a * coeff b *
          (hCharacter B (fun s => staticShift a s + staticShift b s) static *
            ∑ u : L → V,
              g static u *
                g static (fun l => u l + liveShift a l + liveShift b l))) =
      Probability.avg (fun static : HVertex S V =>
        ∑ u : L → V,
          (∑ a : X,
            coeff a * hCharacter B (staticShift a) static *
              g static (fun l => u l + liveShift a l)) ^ 2) := by
        apply Probability.avg_eq_of_const
        intro static
        exact sum_pair_shifted_autocorrelation_eq_sum_sq B static coeff
          staticShift liveShift (g static)
    _ = ∑ u : L → V,
        Probability.avg (fun static : HVertex S V =>
          (∑ a : X,
            coeff a * hCharacter B (staticShift a) static *
              g static (fun l => u l + liveShift a l)) ^ 2) := by
        rw [Probability.avg_sum_comm]

/-- The form of `avg_sum_pair_shifted_autocorrelation_eq_sum_avg_sq` with the sum over `u` outside
the static average on both sides. -/
theorem sum_avg_pair_shifted_autocorrelation_eq_sum_avg_sq
    {X S L V : Type*}
    [Fintype X] [Fintype S] [DecidableEq S] [Fintype L] [DecidableEq L]
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (B : Pairing V) (coeff : X → ℝ)
    (staticShift : X → S → V) (liveShift : X → L → V)
    (g : HVertex S V → (L → V) → ℝ) :
    (∑ u : L → V,
      Probability.avg (fun static : HVertex S V =>
        ∑ a : X, ∑ b : X,
          coeff a * coeff b *
            (hCharacter B (fun s => staticShift a s + staticShift b s) static *
              g static u *
                g static (fun l =>
                  u l + (liveShift a l + liveShift b l))))) =
      ∑ u : L → V,
        Probability.avg (fun static : HVertex S V =>
          (∑ a : X,
            coeff a * hCharacter B (staticShift a) static *
              g static (fun l => u l + liveShift a l)) ^ 2) := by
  classical
  calc
    (∑ u : L → V,
      Probability.avg (fun static : HVertex S V =>
        ∑ a : X, ∑ b : X,
          coeff a * coeff b *
            (hCharacter B (fun s => staticShift a s + staticShift b s) static *
              g static u *
                g static (fun l =>
                  u l + (liveShift a l + liveShift b l))))) =
      Probability.avg (fun static : HVertex S V =>
        ∑ a : X, ∑ b : X,
          coeff a * coeff b *
            (hCharacter B (fun s => staticShift a s + staticShift b s) static *
              ∑ u : L → V,
                g static u *
                  g static (fun l =>
                    u l + liveShift a l + liveShift b l))) := by
        rw [← Probability.avg_sum_comm]
        apply Probability.avg_eq_of_const
        intro static
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro a _
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro b _
        rw [Finset.mul_sum, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro u _
        simp only [add_assoc, mul_assoc]
    _ = _ :=
      avg_sum_pair_shifted_autocorrelation_eq_sum_avg_sq B coeff staticShift
        liveShift g

/-- `sum_avg_pair_shifted_autocorrelation_eq_sum_avg_sq` for a pair-indexed sum: the pair
coefficient, static shift and live shift are given as functions on `X × X` together with
equations expressing them as the product of the coefficients and the sums of the shifts. -/
theorem sum_avg_pair_shifted_autocorrelation_of_pair_eq_sum_avg_sq
    {X S L V : Type*}
    [Fintype X] [Fintype S] [DecidableEq S] [Fintype L] [DecidableEq L]
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (B : Pairing V) (coeff : X → ℝ)
    (pairCoeff : X × X → ℝ)
    (staticShift : X → S → V) (pairStaticShift : X × X → S → V)
    (liveShift : X → L → V) (pairLiveShift : X × X → L → V)
    (g : HVertex S V → (L → V) → ℝ)
    (hcoeff : ∀ x, pairCoeff x = coeff x.1 * coeff x.2)
    (hstatic : ∀ x, pairStaticShift x =
      fun s => staticShift x.1 s + staticShift x.2 s)
    (hlive : ∀ x, pairLiveShift x =
      fun l => liveShift x.1 l + liveShift x.2 l) :
    (∑ u : L → V,
      Probability.avg (fun static : HVertex S V =>
        ∑ x : X × X,
          pairCoeff x *
            (hCharacter B (pairStaticShift x) static * g static u *
              g static (fun l => u l + pairLiveShift x l)))) =
      ∑ u : L → V,
        Probability.avg (fun static : HVertex S V =>
          (∑ x : X,
            coeff x * hCharacter B (staticShift x) static *
              g static (fun l => u l + liveShift x l)) ^ 2) := by
  simp_rw [hcoeff, hstatic, hlive, Fintype.sum_prod_type]
  exact sum_avg_pair_shifted_autocorrelation_eq_sum_avg_sq B coeff staticShift
    liveShift g

/-- If the character frequencies `freq i` are distinct (`freq` injective), then
`∑_u avg_static (∑_i coeff i * χ_{freq i}(static) * g(u + shift i))²` equals
`(∑_i (coeff i)²) * ∑_u g(u)²`: orthogonality of characters removes the cross terms, and each
translate of `g` has the same square mass. -/
theorem sum_avg_sq_character_translates_eq_mul_sqMass
    {I S L V : Type*}
    [Fintype I] [Fintype S] [DecidableEq S] [Fintype L] [DecidableEq L]
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (B : Pairing V) (hB : PairingOrthogonal B)
    (coeff : I → ℝ) (freq : I → S → V) (hfreq : Function.Injective freq)
    (shift : I → L → V) (g : (L → V) → ℝ) :
    (∑ u : L → V,
      Probability.avg (fun static : HVertex S V =>
        (∑ i : I,
          coeff i * hCharacter B (freq i) static *
            g (fun l => u l + shift i l)) ^ 2)) =
      (∑ i : I, (coeff i) ^ 2) *
        ∑ u : L → V, (g u) ^ 2 := by
  classical
  have havg : ∀ u : L → V,
      Probability.avg (fun static : HVertex S V =>
        (∑ i : I,
          coeff i * hCharacter B (freq i) static *
            g (fun l => u l + shift i l)) ^ 2) =
        ∑ i : I, (coeff i * g (fun l => u l + shift i l)) ^ 2 := by
    intro u
    simp_rw [finset_sum_sq_eq_sum_sum_mul]
    rw [Probability.avg_sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    rw [Probability.avg_sum_comm]
    trans ∑ j : I, if i = j then
        (coeff i * g (fun l => u l + shift i l)) ^ 2 else 0
    · apply Finset.sum_congr rfl
      intro j _
      let c : ℝ := coeff i * g (fun l => u l + shift i l) *
        (coeff j * g (fun l => u l + shift j l))
      calc
        Probability.avg (fun static : HVertex S V =>
            (coeff i * hCharacter B (freq i) static *
                g (fun l => u l + shift i l)) *
              (coeff j * hCharacter B (freq j) static *
                g (fun l => u l + shift j l))) =
            Probability.avg (fun static : HVertex S V =>
              c * (hCharacter B (freq i) static *
                hCharacter B (freq j) static)) := by
              apply Probability.avg_eq_of_const
              intro static
              ring
        _ = c * if freq i = freq j then 1 else 0 :=
          avg_const_mul_hCharacter_mul_eq_if_eq B hB c (freq i) (freq j)
        _ = if i = j then
            (coeff i * g (fun l => u l + shift i l)) ^ 2 else 0 := by
          by_cases hij : i = j
          · subst j
            simp [c, sq]
          · have hne : freq i ≠ freq j := fun h => hij (hfreq h)
            simp [hij, hne]
    · simp
  simp_rw [havg]
  rw [Finset.sum_comm, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  let e : (L → V) ≃ (L → V) :=
    { toFun := fun u l => u l + shift i l
      invFun := fun u l => u l + shift i l
      left_inv := by
        intro u
        funext l
        change (u l + shift i l) + shift i l = u l
        rw [add_assoc, add_self_eq_zero_of_f2, add_zero]
      right_inv := by
        intro u
        funext l
        change (u l + shift i l) + shift i l = u l
        rw [add_assoc, add_self_eq_zero_of_f2, add_zero] }
  calc
    (∑ u : L → V, (coeff i * g (fun l => u l + shift i l)) ^ 2) =
        (coeff i) ^ 2 * ∑ u : L → V, (g (e u)) ^ 2 := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro u _
          change (coeff i * g (e u)) ^ 2 =
            (coeff i) ^ 2 * (g (e u)) ^ 2
          ring
    _ = (coeff i) ^ 2 * ∑ u : L → V, (g u) ^ 2 := by
          congr 1
          exact Equiv.sum_comp e (fun u : L → V => (g u) ^ 2)

end Grassmann.Pseudorandom
