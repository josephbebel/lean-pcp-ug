import Grassmann.Pseudorandom.Basis26.FirstRowSupport.A11Static
import Grassmann.Pseudorandom.Basis26.FirstRow.CommonA7

/-!
# Live-coordinate vanishing for the A₁₁ generators

In the basis-(26) construction of Khot–Minzer–Safra, *Pseudorandom sets in Grassmann graph
have near-perfect expansion* (ECCC TR18-006), the coordinates of the simultaneous basis (the
coordinates after the §5.5 Step 2 change of `p_{Δ₀}` and its repetition on `q_{Δ₀}`) split
into the paper's static and live coordinates (`Basis26.Source.simultaneousStaticLiveEquiv`);
the live ones are the variables of the blocks `K_s` of the §7 split of (26). The A₁₁ generators
are lifts, one for each `ω ∈ Ω₂`, of the rows `q_ω` of the family `A₁₁` of Lemma A.3. Their only
nonzero simultaneous coordinates are common `v`, pure-left (`u`), tied Q-`Omega2` (the
coordinate `q_ω` of the generator indexed by `ω`) and pure-right (`w`) coordinates. This file
shows that each of these is static, so the corresponding basis vectors vanish on every live
coordinate.

The residual routing of equation (29) sends indices built from named blocks ("named" indices)
to `Fin`-indexed ("numeric") ones; the lemmas below track the relevant constructors through
that routing.
-/

noncomputable section

namespace Grassmann.Pseudorandom


open Boolean
open Grassmann.Pseudorandom.Fourier.NormalForm

/-- The inclusion of the simultaneous Q-copy index `S.simultaneousQIndex H` into the residual
index `S.simultaneousResidualIndex A H`. -/
def FinePartition.SevenBlockData.simultaneousResidualQIndex
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (S : FinePartition.SevenBlockData A hPairDis)
    (H : Basis26.FinePartition A hPairDis) (q : S.simultaneousQIndex H) :
    S.simultaneousResidualIndex A H :=
  Sum.inl (Sum.inl (Sum.inr (Sum.inr q)))

/-- A simultaneous Q-copy coordinate, as an index of the original simultaneous basis (via
`simultaneousOriginalResidualIndex`). -/
def Basis26.Source.simultaneousOriginalQIndex
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (source : Basis26.Source A hPairDis)
    (q : source.sharedA2.simultaneousQIndex source.finePartition) :=
  source.simultaneousOriginalResidualIndex A
    (source.sharedA2.simultaneousResidualQIndex A source.finePartition q)

/-- The canonical non-`Delta0` routing preserves the terminal `Omega2`
summand. -/
theorem Basis26.Source.nonDeltaCountEquiv_apply_omega2
    {i l : ℕ} {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (source : Basis26.Source A hPairDis) (omega : source.finePartition.omega2) :
    ∃ routed : Fin source.omega2Count,
      source.nonDeltaCountEquiv (Sum.inr omega) = Sum.inr routed := by
  unfold Basis26.Source.nonDeltaCountEquiv
  exact ⟨_, rfl⟩

/-- The Q routing preserves the terminal `Omega2` summand. -/
theorem Basis26.Source.simultaneousQRoutingEquiv_apply_omega2
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (source : Basis26.Source A hPairDis) (omega : source.finePartition.omega2) :
    ∃ routed : Fin source.omega2Count,
      source.simultaneousQRoutingEquiv A
          (Sum.inl (Sum.inr (Sum.inr omega))) =
        Sum.inl (Sum.inr (Sum.inr routed)) := by
  obtain ⟨routed, hrouted⟩ := source.nonDeltaCountEquiv_apply_omega2 omega
  refine ⟨routed, ?_⟩
  change Sum.inl (Sum.inr (source.nonDeltaCountEquiv (Sum.inr omega))) =
    Sum.inl (Sum.inr (Sum.inr routed))
  rw [hrouted]

/-- The full residual routing sends a named Q-`Omega2` index to the corresponding numeric
Q-`Omega2` index. -/
theorem Basis26.Source.simultaneousResidualRoutingEquiv_apply_qOmega2
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (source : Basis26.Source A hPairDis) (omega : source.finePartition.omega2) :
    ∃ routed : Fin source.omega2Count,
      source.simultaneousResidualRoutingEquiv A
          (source.sharedA2.simultaneousResidualQIndex A source.finePartition
            (Sum.inl (Sum.inr (Sum.inr omega)))) =
        Sum.inl (Sum.inl
          (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr routed)))))) := by
  obtain ⟨routed, hrouted⟩ :=
    source.simultaneousQRoutingEquiv_apply_omega2 A omega
  refine ⟨routed, ?_⟩
  change Sum.inl (Sum.inl (Sum.inr (Sum.inr
      (source.simultaneousQRoutingEquiv A
        (Sum.inl (Sum.inr (Sum.inr omega))))))) = _
  rw [hrouted]

/-- A tied Q-`Omega2` basis vector is static and hence vanishes on every live coordinate. -/
theorem Basis26.Source.simultaneousStaticLiveCoordinateEquiv_single_qOmega2_live
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (source : Basis26.Source A hPairDis) (omega : source.finePartition.omega2)
    (a : F2) (c : source.simultaneousLiveIndex) :
    source.simultaneousStaticLiveCoordinateEquiv A
        (Finsupp.single
          (source.simultaneousOriginalQIndex A
            (Sum.inl (Sum.inr (Sum.inr omega)))) a)
        (Sum.inr c) = 0 := by
  rw [Basis26.Source.simultaneousStaticLiveCoordinateEquiv,
    Finsupp.domLCongr_single,
    Basis26.Source.simultaneousOriginalQIndex,
    Basis26.Source.simultaneousStaticLiveEquiv_apply_originalResidualIndex]
  obtain ⟨routed, hrouted⟩ :=
    source.simultaneousResidualRoutingEquiv_apply_qOmega2 A omega
  rw [Basis26.Source.simultaneousRoutedResidualIndex, hrouted]
  simp [Eq29.routedResidualAtomEquiv, Eq29.staticPqAyzSwap]

/-- The private-copy routing sends a pure-left index to one of the two static fourth-row
blocks. -/
theorem Basis26.Source.simultaneousPRoutingEquiv_apply_pureLeft
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (source : Basis26.Source A hPairDis)
    (u : NormalForm.Assembly.GeneratedFactorFirstThreePureLeftIndex A) :
    ∃ routed :
        Fin (FinePartition.FourthRowRank.fourthGamma A hPairDis) ⊕
          Fin (FinePartition.FourthRowRank.fourthGammaBar A hPairDis),
      source.simultaneousPRoutingEquiv A (Sum.inr u) = Sum.inr routed := by
  unfold Basis26.Source.simultaneousPRoutingEquiv
  rw [Equiv.sumCongr_apply, Sum.map_inr]
  exact ⟨_, rfl⟩

/-- Every pure-left coordinate of the P copy is static. -/
theorem Basis26.Source.simultaneousStaticLiveEquiv_apply_pureLeft_static
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (source : Basis26.Source A hPairDis)
    (u : NormalForm.Assembly.GeneratedFactorFirstThreePureLeftIndex A) :
    ∃ stat : source.simultaneousStaticIndex A,
      source.simultaneousStaticLiveEquiv A
          (source.simultaneousOriginalPIndex A (Sum.inr u)) = Sum.inl stat := by
  obtain ⟨routed, hrouted⟩ :=
    source.simultaneousPRoutingEquiv_apply_pureLeft A u
  have hroute := source.simultaneousStaticLiveEquiv_apply_originalResidualIndex A
    (source.sharedA2.simultaneousResidualPIndex A source.finePartition (Sum.inr u))
  rw [Basis26.Source.simultaneousRoutedResidualIndex,
    Basis26.Source.simultaneousResidualRoutingEquiv_apply_p, hrouted] at hroute
  rcases routed with gamma | gammaBar
  · exact ⟨_, hroute.trans rfl⟩
  · exact ⟨_, hroute.trans rfl⟩

/-- A pure-left basis vector vanishes on every live coordinate. -/
theorem Basis26.Source.simultaneousStaticLiveCoordinateEquiv_single_pureLeft_live
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (source : Basis26.Source A hPairDis)
    (u : NormalForm.Assembly.GeneratedFactorFirstThreePureLeftIndex A)
    (a : F2) (c : source.simultaneousLiveIndex) :
    source.simultaneousStaticLiveCoordinateEquiv A
        (Finsupp.single (source.simultaneousOriginalPIndex A (Sum.inr u)) a)
        (Sum.inr c) = 0 := by
  obtain ⟨stat, hstatic⟩ :=
    source.simultaneousStaticLiveEquiv_apply_pureLeft_static A u
  rw [Basis26.Source.simultaneousStaticLiveCoordinateEquiv,
    Finsupp.domLCongr_single, hstatic]
  simp

/-- The residual routing sends a named Q-copy constructor to the numeric Q-copy
constructor. -/
theorem Basis26.Source.simultaneousResidualRoutingEquiv_apply_q
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (source : Basis26.Source A hPairDis)
    (q : source.sharedA2.simultaneousQIndex source.finePartition) :
    source.simultaneousResidualRoutingEquiv A
        (source.sharedA2.simultaneousResidualQIndex A source.finePartition q) =
      Sum.inl (Sum.inl (Sum.inr (Sum.inr
        (source.simultaneousQRoutingEquiv A q)))) := by
  rfl

/-- The Q-copy routing sends a pure-right index to the numeric pure-right block. -/
theorem Basis26.Source.simultaneousQRoutingEquiv_apply_pureRight
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (source : Basis26.Source A hPairDis)
    (w : NormalForm.Assembly.GeneratedFactorFirstThreePureRightIndex A) :
    ∃ routed : Fin (NormalForm.BlockCounts.pureRightCount A),
      source.simultaneousQRoutingEquiv A (Sum.inr w) = Sum.inr routed := by
  unfold Basis26.Source.simultaneousQRoutingEquiv
  rw [Equiv.sumCongr_apply, Sum.map_inr]
  exact ⟨_, rfl⟩

/-- Every pure-right coordinate of the Q copy is static. -/
theorem Basis26.Source.simultaneousStaticLiveEquiv_apply_pureRight_static
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (source : Basis26.Source A hPairDis)
    (w : NormalForm.Assembly.GeneratedFactorFirstThreePureRightIndex A) :
    ∃ stat : source.simultaneousStaticIndex A,
      source.simultaneousStaticLiveEquiv A
          (source.simultaneousOriginalQIndex A (Sum.inr w)) = Sum.inl stat := by
  obtain ⟨routed, hrouted⟩ :=
    source.simultaneousQRoutingEquiv_apply_pureRight A w
  have hroute := source.simultaneousStaticLiveEquiv_apply_originalResidualIndex A
    (source.sharedA2.simultaneousResidualQIndex A source.finePartition (Sum.inr w))
  rw [Basis26.Source.simultaneousRoutedResidualIndex,
    Basis26.Source.simultaneousResidualRoutingEquiv_apply_q, hrouted] at hroute
  exact ⟨_, hroute.trans rfl⟩

/-- A pure-right basis vector vanishes on every live coordinate. -/
theorem Basis26.Source.simultaneousStaticLiveCoordinateEquiv_single_pureRight_live
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (source : Basis26.Source A hPairDis)
    (w : NormalForm.Assembly.GeneratedFactorFirstThreePureRightIndex A)
    (a : F2) (c : source.simultaneousLiveIndex) :
    source.simultaneousStaticLiveCoordinateEquiv A
        (Finsupp.single (source.simultaneousOriginalQIndex A (Sum.inr w)) a)
        (Sum.inr c) = 0 := by
  obtain ⟨stat, hstatic⟩ :=
    source.simultaneousStaticLiveEquiv_apply_pureRight_static A w
  rw [Basis26.Source.simultaneousStaticLiveCoordinateEquiv,
    Finsupp.domLCongr_single, hstatic]
  simp

end Grassmann.Pseudorandom
