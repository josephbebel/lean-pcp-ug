import UniqueGames.BKS.GrassmannTest.DecoderFixedFlag
import UniqueGames.KMS.Grassmann.Agreement

/-!
# Transporting `agrWith` along a linear equivalence

`UniqueGames.DKKMS.MainHypothesis` quantifies over an arbitrary `F₂`-space `V` of dimension `n`,
while the BKS (Barak–Kothari–Steurer) argument — `quarter_edgeAgreement_le_avg_acc_chartLabeling`,
shortcode soundness, `exists_fixedFlag_agrWith_ge_decoderDensity` — takes place in the coordinate
model `ChartAmbient ell m`.  Combining them requires the zoom-window agreement rate
`UniqueGames.DKKMS.agrWith` to be invariant under a linear equivalence, which this file proves.

`UniqueGames.KMS.avg_assignmentCongr_eq_globalRes` is the analogous statement for the average
over the whole Grassmannian.  `agrWith` averages over a zoom window `Zoom[Q, W]` instead, so the
reindexing moves the window as well: `grVertexCongr e` maps `Zoom[Q, W]` bijectively onto
`Zoom[Q.map e, W.map e]`, because `Submodule.map` along an equivalence is an order isomorphism.

* `mem_zoom_map_iff` — the window correspondence.
* `avgOn_zoom_congr` — the reindexed average.
* `agrWith_assignmentCongr` — the invariance of `agrWith`.
-/

namespace UniqueGames.BKS

open ConstantRegime Grassmann.Pseudorandom DKKMS

open scoped BigOperators
open Boolean Grassmann

noncomputable section

variable {V U : Type} [AddCommGroup V] [Module F2 V] [Finite V] [Module.Finite F2 V]
  [AddCommGroup U] [Module F2 U] [Finite U] [Module.Finite F2 U] {ell : ℕ}

omit [Module.Finite F2 V] in
/-- On a zoom window every vertex lies in `W`, so agreement with the restriction of an ambient
functional is `UniqueGames.DKKMS.agreesWith` for the pair `⟨W, globalRes g W⟩`. -/
theorem avgOn_zoom_eq_agrWith (F : Assignment ell V) (Q W : Submodule F2 V)
    (g : V →ₗ[F2] F2) :
    Probability.avgOn (zoom ell Q W)
        (fun L => if F L = globalRes g (L : Submodule F2 V) then (1 : ℝ) else 0)
      = agrWith F Q ⟨W, globalRes g W⟩ := by
  classical
  unfold agrWith
  refine avgOn_congr _ fun L hL => ?_
  have hLW : (L : Submodule F2 V) ≤ W := (mem_zoom.mp hL).2
  rw [agreesWith, dite_eq_left hLW, resLE_globalRes]

omit [Finite V] [Module.Finite F2 V] [Finite U] [Module.Finite F2 U] in
@[simp] theorem coe_grVertexCongr (e : V ≃ₗ[F2] U) (L : GrVertex ell V) :
    ((grVertexCongr e ell L : GrVertex ell U) : Submodule F2 U)
      = Submodule.map (e : V →ₗ[F2] U) (L : Submodule F2 V) := rfl

omit [Module.Finite F2 V] [Module.Finite F2 U] in
/-- **The window correspondence.**  `Submodule.map` along an equivalence is an order isomorphism,
so it carries `Zoom[Q, W]` onto `Zoom[Q.map e, W.map e]`. -/
theorem mem_zoom_map_iff (e : V ≃ₗ[F2] U) {Q W : Submodule F2 V} {L : GrVertex ell V} :
    (grVertexCongr e ell L) ∈ zoom ell (Submodule.map (e : V →ₗ[F2] U) Q)
        (Submodule.map (e : V →ₗ[F2] U) W)
      ↔ L ∈ zoom ell Q W := by
  rw [mem_zoom, mem_zoom, coe_grVertexCongr]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨(Submodule.map_le_map_iff_of_injective e.injective _ _).mp h1,
      (Submodule.map_le_map_iff_of_injective e.injective _ _).mp h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨Submodule.map_mono h1, Submodule.map_mono h2⟩

omit [Module.Finite F2 V] [Module.Finite F2 U] in
/-- Reindexing a zoom-window average along a linear equivalence. -/
theorem avgOn_zoom_congr (e : V ≃ₗ[F2] U) (Q W : Submodule F2 V) (f : GrVertex ell U → ℝ) :
    Probability.avgOn (zoom ell (Submodule.map (e : V →ₗ[F2] U) Q)
        (Submodule.map (e : V →ₗ[F2] U) W)) f
      = Probability.avgOn (zoom ell Q W) (fun L => f (grVertexCongr e ell L)) := by
  classical
  have hcard : (zoom ell (Submodule.map (e : V →ₗ[F2] U) Q)
      (Submodule.map (e : V →ₗ[F2] U) W)).card = (zoom ell Q W).card := by
    refine Finset.card_bij' (fun C _ => (grVertexCongr e ell).symm C)
      (fun L _ => grVertexCongr e ell L) ?_ ?_ ?_ ?_
    · intro C hC
      refine (mem_zoom_map_iff (Q := Q) (W := W) e
        (L := (grVertexCongr e ell).symm C)).mp ?_
      simpa using hC
    · intro L hL
      exact (mem_zoom_map_iff e).mpr hL
    · intro C _; simp
    · intro L _; simp
  have hsum : ∑ C ∈ zoom ell (Submodule.map (e : V →ₗ[F2] U) Q)
      (Submodule.map (e : V →ₗ[F2] U) W), f C
      = ∑ L ∈ zoom ell Q W, f (grVertexCongr e ell L) := by
    refine (Finset.sum_nbij' (fun L => grVertexCongr e ell L)
      (fun C => (grVertexCongr e ell).symm C) ?_ ?_ ?_ ?_ ?_).symm
    · intro L hL
      exact (mem_zoom_map_iff e).mpr hL
    · intro C hC
      refine (mem_zoom_map_iff (Q := Q) (W := W) e
        (L := (grVertexCongr e ell).symm C)).mp ?_
      simpa using hC
    · intro L _; simp
    · intro C _; simp
    · intro L _; rfl
  unfold Probability.avgOn
  rw [hcard, hsum]

omit [Module.Finite F2 V] [Module.Finite F2 U] in
/-- **`agrWith` transports along a linear equivalence.**  Moving the assignment, the window and the
candidate linear label together leaves the zoom-window agreement rate unchanged. -/
theorem agrWith_assignmentCongr (e : V ≃ₗ[F2] U)
    (F : Assignment ell V) (Q W : Submodule F2 V) (g : V →ₗ[F2] F2) :
    agrWith (KMS.assignmentCongr e F) (Submodule.map (e : V →ₗ[F2] U) Q)
        ⟨Submodule.map (e : V →ₗ[F2] U) W,
          globalRes (g.comp e.symm.toLinearMap) (Submodule.map (e : V →ₗ[F2] U) W)⟩
      = agrWith F Q ⟨W, globalRes g W⟩ := by
  classical
  have hround : ∀ L : GrVertex ell V,
      (grVertexCongr e.symm ell) (grVertexCongr e ell L) = L := by
    intro L
    apply GrVertex.ext
    change Submodule.map e.symm.toLinearMap
        (Submodule.map (e : V →ₗ[F2] U) (L : Submodule F2 V)) = (L : Submodule F2 V)
    rw [← Submodule.map_comp]
    simp
  -- both sides are the same average, after reindexing
  rw [show agrWith (KMS.assignmentCongr e F) (Submodule.map (e : V →ₗ[F2] U) Q)
        ⟨Submodule.map (e : V →ₗ[F2] U) W,
          globalRes (g.comp e.symm.toLinearMap) (Submodule.map (e : V →ₗ[F2] U) W)⟩
      = Probability.avgOn (zoom ell (Submodule.map (e : V →ₗ[F2] U) Q)
          (Submodule.map (e : V →ₗ[F2] U) W))
        (fun C => if KMS.assignmentCongr e F C
            = globalRes (g.comp e.symm.toLinearMap) (C : Submodule F2 U) then (1 : ℝ) else 0) from
    (avgOn_zoom_eq_agrWith (KMS.assignmentCongr e F) _ _ _).symm]
  rw [show agrWith F Q ⟨W, globalRes g W⟩
      = Probability.avgOn (zoom ell Q W)
        (fun L => if F L = globalRes g (L : Submodule F2 V) then (1 : ℝ) else 0) from
    (avgOn_zoom_eq_agrWith F Q W g).symm]
  rw [avgOn_zoom_congr e Q W]
  refine avgOn_congr _ fun L _ => ?_
  rw [if_congr (KMS.assignmentCongr_eq_globalRes_iff e F g (grVertexCongr e ell L)) rfl rfl,
    hround L]

omit [Finite V] [Finite U] [Module.Finite F2 V] [Module.Finite F2 U] in
theorem map_map_symm (e : V ≃ₗ[F2] U) (X : Submodule F2 U) :
    Submodule.map (e : V →ₗ[F2] U) (Submodule.map (e.symm : U →ₗ[F2] V) X) = X := by
  rw [← Submodule.map_comp]
  simp

omit [Module.Finite F2 V] [Module.Finite F2 U] in
/-- **`agrWith` along a linear equivalence, pulled back.**  The agreement of the transported
assignment with a window `Zoom[Q', W']` and label `g` in the target space equals the agreement of
`F` with the pulled-back window and label in the source. -/
theorem agrWith_assignmentCongr' (e : V ≃ₗ[F2] U) (F : Assignment ell V)
    (Q' W' : Submodule F2 U) (g : U →ₗ[F2] F2) :
    agrWith (KMS.assignmentCongr e F) Q' ⟨W', globalRes g W'⟩
      = agrWith F (Submodule.map (e.symm : U →ₗ[F2] V) Q')
          ⟨Submodule.map (e.symm : U →ₗ[F2] V) W',
            globalRes (g.comp (e : V →ₗ[F2] U))
              (Submodule.map (e.symm : U →ₗ[F2] V) W')⟩ := by
  have h := agrWith_assignmentCongr e F (Submodule.map (e.symm : U →ₗ[F2] V) Q')
    (Submodule.map (e.symm : U →ₗ[F2] V) W') (g.comp (e : V →ₗ[F2] U))
  rw [map_map_symm e Q', map_map_symm e W'] at h
  rw [show (g.comp (e : V →ₗ[F2] U)).comp (e.symm : U →ₗ[F2] V) = g from by
    ext x; simp] at h
  exact h

end

end UniqueGames.BKS
