import Grassmann.Pseudorandom.Eq30.SourceRoles
import Grassmann.Pseudorandom.Theorem215.Reindexing.K3StaticPairFubiniDisintegration

/-!
# Lemma 7.2: the M₃ residual mass and its Parseval identity

In the proof of Lemma 7.2 of Khot–Minzer–Safra, *Pseudorandom sets in Grassmann graph have
near-perfect expansion* (ECCC TR18-006), the residual frequency of the third factor of equation (30)
is `(Z,B,S,X)`.  This file defines the M₃ square mass at a fixed prefix and shared frequency (the
role `(W, Y, D)` read by both factors), summed over the whole residual tuple (the `S` and `X` blocks
are not set to zero), proves that its average is the row-three zoom-level square mass (Parseval),
and deduces the Lemma A.5 bound with the M₁ factor at a maximizing prefix and shared frequency.
-/

noncomputable section

namespace Grassmann.Pseudorandom


open Fourier.NormalForm

universe v

open Boolean
/-- The M₃ square mass at a fixed prefix `pref` and shared frequency `(W,Y,D)`: the sum over the
residual roles `(Z,B,S,X)` and over the K3-complement frequencies of the squared row-three Fourier
coefficient, with the private-left roles set to zero, averaged over the `Qt` block (the private
batches) and the static kernel coordinates (the static assignment is reconstructed from `pref`, `Qt`
and the kernel coordinates). -/
noncomputable def termOneD1M3PaperFixedStaticSharedFrequencyMass
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    [FiniteDimensional F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex]
    (hb :
      data.form18Basis = data.migratedForm18Basis)
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ)
    (pref : HVertex (Fin (termOneD1PrefixLength data)) V)
    (shared :
      Eq29.ClearedFrequency.TermOneShared V data.HN.carriers.sigma1
        data.HN.carriers.sigma2 data.HN.carriers.d0Right) : ℝ :=
  let zeroLeft :
      Eq29.ClearedFrequency.TermOneLeft V data.HN.carriers.psi7a
        data.HN.carriers.delta1 data.HN.carriers.phi5 data.HN.carriers.phi6 :=
    { Q := 0, N := 0, P := 0, T := 0 }
  ∑ residual :
      Eq29.PaperFrequency.TermOneResidual V data.HN.carriers.sigma3
        data.HN.carriers.sigma4 data.HN.carriers.psi7a
        data.HN.carriers.delta1,
    ∑ complement :
        HVertex
          (eq29ClearedK3TargetPComplement data.HN.carriers.sigma1
            data.HN.carriers.sigma2 data.HN.carriers.sigma3
            data.HN.carriers.sigma4 data.HN.carriers.phi5
            data.HN.carriers.phi6 data.HN.carriers.psi7a
            data.HN.carriers.d0Right data.HN.carriers.delta1) V,
      Probability.avg
        (fun Qt : HVertex
            (Fin (data.HN.carriers.r13 + data.HN.carriers.deltaTail +
              data.HN.carriers.omega1 + data.HN.carriers.omega2 +
              data.HN.carriers.v + data.HN.carriers.gammaBar)) V =>
          Probability.avg
            (fun kernel :
                TermOneD1StaticPrefixTailKernel (V := V) data hb =>
              let static :=
                (termOneD1StaticPrefixTailKernelEquiv data hb).symm
                  ((pref, Qt), kernel)
              (fourierCoeff B
                (fun live : HVertex (termOneD1LiveIndex data) V =>
                  termOneD1CommonAmbientSplitRowFactor data F 2 static live)
                (eq29ClearedK3TargetPAssemble data.HN.carriers.sigma1
                  data.HN.carriers.sigma2 data.HN.carriers.sigma3
                  data.HN.carriers.sigma4 data.HN.carriers.phi5
                  data.HN.carriers.phi6 data.HN.carriers.psi7a
                  data.HN.carriers.d0Right data.HN.carriers.delta1
                  (Eq29.PaperFrequency.termOneK3SourceOfRoles shared
                    zeroLeft residual)
                  complement)) ^ 2))

open Boolean
/-- Averaging the M₃ masses over the prefix and summing over the shared frequency gives the
row-three zoom-level square mass `avg z, (theorem213ZoomLevelTable F idx z)²` (Parseval). -/
theorem sum_termOneD1M3PaperFixedStaticSharedFrequencyMass_eq_zoomAvgSq
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    [FiniteDimensional F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] [DecidableEq data.form18BasisIndex]
    (hb :
      data.form18Basis = data.migratedForm18Basis)
    (B : Pairing V) (hB : PairingOrthogonal B) (F : HVertex (Fin l) V → ℝ) :
    Probability.avg
        (fun pref : HVertex (Fin (termOneD1PrefixLength data)) V =>
          ∑ shared :
              Eq29.ClearedFrequency.TermOneShared V
                data.HN.carriers.sigma1 data.HN.carriers.sigma2
                data.HN.carriers.d0Right,
            termOneD1M3PaperFixedStaticSharedFrequencyMass
              data hb B F pref shared) =
      Probability.avg (fun z : HVertex (Fin idx.1) V =>
        (theorem213ZoomLevelTable F idx z) ^ 2) := by
  classical
  let Live := termOneD1LiveIndex data
  let Comp :=
    eq29ClearedK3TargetPComplement data.HN.carriers.sigma1
      data.HN.carriers.sigma2 data.HN.carriers.sigma3 data.HN.carriers.sigma4
      data.HN.carriers.phi5 data.HN.carriers.phi6 data.HN.carriers.psi7a
      data.HN.carriers.d0Right data.HN.carriers.delta1
  let Shared :=
    Eq29.ClearedFrequency.TermOneShared V data.HN.carriers.sigma1
      data.HN.carriers.sigma2 data.HN.carriers.d0Right
  let Residual :=
    Eq29.PaperFrequency.TermOneResidual V data.HN.carriers.sigma3
      data.HN.carriers.sigma4 data.HN.carriers.psi7a data.HN.carriers.delta1
  let Source := Shared × Residual
  let Prefix := HVertex (Fin (termOneD1PrefixLength data)) V
  let Qt := HVertex
    (Fin (data.HN.carriers.r13 + data.HN.carriers.deltaTail +
      data.HN.carriers.omega1 + data.HN.carriers.omega2 +
      data.HN.carriers.v + data.HN.carriers.gammaBar)) V
  let Kernel := TermOneD1StaticPrefixTailKernel (V := V) data hb
  let zeroLeft :
      Eq29.ClearedFrequency.TermOneLeft V data.HN.carriers.psi7a
        data.HN.carriers.delta1 data.HN.carriers.phi5 data.HN.carriers.phi6 :=
    { Q := 0, N := 0, P := 0, T := 0 }
  let weight : (Live → V) → ℝ := fun liveFreq =>
    Probability.avg
      (fun static : HVertex (termOneD1StaticIndex data) V =>
        (fourierCoeff B
          (fun live : HVertex (termOneD1LiveIndex data) V =>
            termOneD1CommonAmbientSplitRowFactor data F 2 static live)
          liveFreq) ^ 2)
  let fiberWeight : Prefix → (Live → V) → ℝ := fun pref liveFreq =>
    Probability.avg (fun tail : Qt =>
      Probability.avg (fun kernel : Kernel =>
        let static :=
          (termOneD1StaticPrefixTailKernelEquiv data hb).symm
            ((pref, tail), kernel)
        (fourierCoeff B
          (fun live : HVertex (termOneD1LiveIndex data) V =>
            termOneD1CommonAmbientSplitRowFactor data F 2 static live)
          liveFreq) ^ 2))
  let embed : Source × (Comp → V) → (Live → V) := fun pair =>
    eq29ClearedK3TargetPAssemble data.HN.carriers.sigma1
      data.HN.carriers.sigma2 data.HN.carriers.sigma3
      data.HN.carriers.sigma4 data.HN.carriers.phi5 data.HN.carriers.phi6
      data.HN.carriers.psi7a data.HN.carriers.d0Right
      data.HN.carriers.delta1
      (Eq29.PaperFrequency.termOneK3SourceOfRoles pair.1.1 zeroLeft
        pair.1.2)
      pair.2
  have hembed : Function.Injective embed := by
    intro x y hxy
    apply Prod.ext
    · apply
        Eq29.PaperFrequency.termOneK3SourceOfRoles_injective_shared_residual
          zeroLeft
      funext k
      have hk := congrFun hxy
        (eq29ClearedK3TargetP (phi5 := data.HN.carriers.phi5)
          (phi6 := data.HN.carriers.phi6) k)
      simpa only [embed,
        eq29ClearedK3TargetPAssemble_apply_target] using hk
    · funext k
      have hk := congrFun hxy k.1
      unfold embed eq29ClearedK3TargetPAssemble at hk
      simp [Equiv.sumCompl_symm_apply_of_neg k.2] at hk
      exact hk
  have hsurj : Function.Surjective embed := by
    intro liveFreq
    let selected : Eq29.ClearedK3Index data.HN.carriers.sigma1
        data.HN.carriers.sigma2 data.HN.carriers.sigma3
        data.HN.carriers.sigma4 data.HN.carriers.psi7a
        data.HN.carriers.d0Right data.HN.carriers.delta1 → V :=
      fun k => liveFreq
        (eq29ClearedK3TargetP (phi5 := data.HN.carriers.phi5)
          (phi6 := data.HN.carriers.phi6) k)
    obtain ⟨source, hsource⟩ :=
      Eq29.PaperFrequency.termOneK3SourceOfRoles_surjective zeroLeft selected
    let complement : Comp → V := fun k => liveFreq k.1
    refine ⟨(source, complement), ?_⟩
    funext live
    by_cases hlive :
        eq29ClearedK3TargetPInRange data.HN.carriers.sigma1
          data.HN.carriers.sigma2 data.HN.carriers.sigma3
          data.HN.carriers.sigma4 data.HN.carriers.phi5
          data.HN.carriers.phi6 data.HN.carriers.psi7a
          data.HN.carriers.d0Right data.HN.carriers.delta1 live
    · obtain ⟨k, rfl⟩ := hlive
      simp only [embed, eq29ClearedK3TargetPAssemble_apply_target]
      exact congrFun hsource k
    · unfold embed eq29ClearedK3TargetPAssemble
      simp [Equiv.sumCompl_symm_apply_of_neg hlive, complement]
  have hroles :
      Probability.avg (fun pref : Prefix =>
        ∑ shared : Shared,
          termOneD1M3PaperFixedStaticSharedFrequencyMass
            data hb B F pref shared) =
        ∑ source : Source,
          ∑ complement : Comp → V, weight (embed (source, complement)) := by
    calc
      Probability.avg (fun pref : Prefix =>
          ∑ shared : Shared,
            termOneD1M3PaperFixedStaticSharedFrequencyMass
              data hb B F pref shared) =
          ∑ shared : Shared, ∑ residual : Residual,
            ∑ complement : Comp → V,
              Probability.avg (fun pref : Prefix =>
                fiberWeight pref (embed ((shared, residual), complement))) := by
            unfold termOneD1M3PaperFixedStaticSharedFrequencyMass fiberWeight
            rw [Probability.avg_sum_comm]
            apply Finset.sum_congr rfl
            intro shared _
            rw [Probability.avg_sum_comm]
            apply Finset.sum_congr rfl
            intro residual _
            rw [Probability.avg_sum_comm]
      _ = ∑ shared : Shared, ∑ residual : Residual,
            ∑ complement : Comp → V,
              weight (embed ((shared, residual), complement)) := by
            apply Finset.sum_congr rfl
            intro shared _
            apply Finset.sum_congr rfl
            intro residual _
            apply Finset.sum_congr rfl
            intro complement _
            unfold weight fiberWeight
            exact (avg_termOneD1Static_eq_avg_prefix_tail_kernel data hb
              (fun static =>
                (fourierCoeff B
                  (fun live : HVertex (termOneD1LiveIndex data) V =>
                    termOneD1CommonAmbientSplitRowFactor data F 2 static live)
                  (embed ((shared, residual), complement))) ^ 2)).symm
      _ = ∑ source : Source,
            ∑ complement : Comp → V, weight (embed (source, complement)) := by
            rw [Fintype.sum_prod_type]
  let : Fintype (Comp → V) := inferInstance
  let : Fintype (Source × (Comp → V)) := instFintypeProd _ _
  rw [hroles]
  calc
    (∑ source : Source,
        ∑ complement : Comp → V, weight (embed (source, complement))) =
        ∑ pair : Source × (Comp → V), weight (embed pair) := by
      exact (Fintype.sum_prod_type
        (fun pair : Source × (Comp → V) => weight (embed pair))).symm
    _ =
        ∑ liveFreq ∈
            (Finset.univ : Finset (Source × (Comp → V))).image embed,
          weight liveFreq := by
      rw [Finset.sum_image]
      intro x _ y _ h
      exact hembed h
    _ = ∑ liveFreq : Live → V, weight liveFreq := by
      rw [Finset.image_univ_of_surjective hsurj]
    _ = Probability.avg (fun z : HVertex (Fin idx.1) V =>
        (theorem213ZoomLevelTable F idx z) ^ 2) := by
      exact MainTheorem.Boundary.termOneCreprFin_fixedStaticParseval_eq_zoomAvgSq
        data B hB F 2

open Boolean
/-- Lemma A.5 followed by the M₃ Parseval identity, in the proof of Lemma 7.2.

There is a key `(pref, shared)` (in the proof, a maximizer of the M₁ factor
`termOneD1PrefixFirstFactor`) such that the average over prefixes of `∑ shared, M1 · M3` is at
most the M₁ factor at that key times the row-three zoom-level square mass. -/
theorem avg_sum_termOneD1PrefixFirstFactor_mul_m3PaperMass_le_someFiber
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    [FiniteDimensional F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] [DecidableEq data.form18BasisIndex]
    (hb :
      data.form18Basis = data.migratedForm18Basis)
    (B : Pairing V) (hB : PairingOrthogonal B)
    (F : HVertex (Fin l) V → ℝ) :
    ∃ keyMax : TermOneD1PrefixSharedKey data V,
      Probability.avg
          (fun pref : HVertex (Fin (termOneD1PrefixLength data)) V =>
            ∑ shared :
                Eq29.ClearedFrequency.TermOneShared V
                  data.HN.carriers.sigma1 data.HN.carriers.sigma2
                  data.HN.carriers.d0Right,
              termOneD1PrefixFirstFactor data B F pref shared *
                termOneD1M3PaperFixedStaticSharedFrequencyMass
                  data hb B F pref shared) ≤
        termOneD1PrefixFirstFactor data B F keyMax.1 keyMax.2 *
          Probability.avg (fun z : HVertex (Fin idx.1) V =>
            (theorem213ZoomLevelTable F idx z) ^ 2) := by
  classical
  let Prefix := HVertex (Fin (termOneD1PrefixLength data)) V
  let Shared :=
    Eq29.ClearedFrequency.TermOneShared V data.HN.carriers.sigma1
      data.HN.carriers.sigma2 data.HN.carriers.d0Right
  let Key := Prefix × Shared
  let first : Key → ℝ := fun key =>
    termOneD1PrefixFirstFactor data B F key.1 key.2
  let m3 : Key → ℝ := fun key =>
    termOneD1M3PaperFixedStaticSharedFrequencyMass
      data hb B F key.1 key.2
  obtain ⟨keyMax, _, hmax⟩ :=
    Finset.exists_max_image (Finset.univ : Finset Key) first
      Finset.univ_nonempty
  refine ⟨keyMax, ?_⟩
  calc
    Probability.avg (fun pref : Prefix =>
        ∑ shared : Shared, first (pref, shared) * m3 (pref, shared)) ≤
      Probability.avg (fun pref : Prefix =>
        ∑ shared : Shared, first keyMax * m3 (pref, shared)) := by
          apply Probability.avg_le_avg
          intro pref
          apply Finset.sum_le_sum
          intro shared _
          apply mul_le_mul_of_nonneg_right
          · exact hmax (pref, shared) (by simp)
          · unfold m3 termOneD1M3PaperFixedStaticSharedFrequencyMass
            exact Finset.sum_nonneg fun _ _ =>
              Finset.sum_nonneg fun _ _ =>
                Probability.avg_nonneg fun _ => Probability.avg_nonneg fun _ => sq_nonneg _
    _ = first keyMax *
        Probability.avg (fun pref : Prefix =>
          ∑ shared : Shared, m3 (pref, shared)) := by
            simp_rw [← Finset.mul_sum]
            rw [Probability.avg_mul_left]
    _ = first keyMax *
        Probability.avg (fun z : HVertex (Fin idx.1) V =>
          (theorem213ZoomLevelTable F idx z) ^ 2) := by
            rw [
              sum_termOneD1M3PaperFixedStaticSharedFrequencyMass_eq_zoomAvgSq
                data hb B hB F]

end Grassmann.Pseudorandom
