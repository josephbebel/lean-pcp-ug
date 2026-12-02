import UniqueGames.BKS.GrassmannTest.AgreementDecomposition
import UniqueGames.BKS.Chart.LocalDensity
import UniqueGames.AffinePatch.CoreModel
import UniqueGames.DKKMS.AgreementTest.WindowGrassmann
import Grassmann.Graph.Interval
import Grassmann.Graph.Vertex

/-!
# Chart density inside a Grassmann interval

This is the interval-density step of the section “Shortcode Test vs Grassmann Test” of
Barak–Kothari–Steurer (BKS), *Small-set expansion in shortcode graph and the 2-to-2 conjecture*,
applied after shortcode soundness.

Consider the uniform average over the interval `A ≤ L ≤ B`, assuming that the interval contains
one graph vertex.  Its graph vertices are exactly those whose first-coordinate projection is onto.
We show that at least one quarter of the interval consists of graph vertices
(`quarter_le_avgOn_fullProjection_grSlice`).  The proof identifies the interval with the
Grassmannian of `B/A` and descends the first-coordinate projection to a map
`B/A → firstCoordinates/proj(A)`; the graph vertex shows that this map is onto and that its target
has dimension `ell - dim A`.  It then compares uniform subspaces with uniform ordered bases: a
tuple whose projected images span is independent, and every subspace has the same number of
ordered bases, so the binary spanning probability `≥ 1/4` gives the result.

The result is used by the decoder-density transport in the proof of
`UniqueGames.BKS.mainHypothesis`.
-/

noncomputable section

namespace UniqueGames.BKS

open ConstantRegime Grassmann.Pseudorandom DKKMS
open scoped BigOperators
open Boolean Grassmann

universe u v

/-! ## A surjective map hits the full target on a quarter of subspaces -/

/-- If `res : U → Q` is onto and `Q` has dimension `k`, at least one quarter
of the `k`-subspaces of `U` map onto `Q`.

This is the ordered-basis version of the binary spanning estimate.  Tuples
whose images span `Q` are independent, while the independent tuples over each
`k`-subspace form constant-cardinality fibers. -/
theorem quarter_le_avg_surjectiveSubspace
    {U : Type u} {Q : Type v}
    [AddCommGroup U] [Module F2 U] [Finite U]
    [AddCommGroup Q] [Module F2 Q] [Finite Q]
    (res : U →ₗ[F2] Q) (hsurj : Function.Surjective res)
    {k : ℕ} (hrank : Module.finrank F2 Q = k) :
    (1 : ℝ) / 4 ≤ Probability.avg (fun L : GrVertex k U =>
      if Submodule.map res (L : Submodule F2 U) = ⊤ then (1 : ℝ) else 0) := by
  classical
  let : Fintype U := Fintype.ofFinite U
  let : Fintype Q := Fintype.ofFinite Q
  have hkU : k ≤ Module.finrank F2 U := by
    have hle := LinearMap.finrank_range_le res
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, hrank] at hle
    exact hle
  obtain ⟨p, hp⟩ := Grassmann.exists_submodule_finrank_eq hkU
  let : Nonempty (GrVertex k U) :=
    ⟨(⟨p, hp⟩ : GrVertex k U)⟩
  let g : GrVertex k U → ℝ := fun L =>
    if Submodule.map res (L : Submodule F2 U) = ⊤ then (1 : ℝ) else 0
  let h : (Fin k → U) → ℝ := fun x =>
    if Submodule.span F2 (Set.range (res ∘ x)) = ⊤ then (1 : ℝ) else 0
  have hquarter : (1 : ℝ) / 4 ≤ Probability.avg h := by
    have hpush :=
      UniqueGames.AffineCoreModel.spanPushforward_fraction_ge_quarter
        res hsurj (show Module.finrank F2 Q ≤ k by omega)
    rw [UniqueGames.AffineCoreModel.spanPushforward] at hpush
    unfold Probability.avg
    rw [show (∑ x : Fin k → U, h x) =
        ((Finset.univ.filter
          (fun x : Fin k → U =>
            Submodule.span F2 (Set.range (res ∘ x)) = ⊤)).card : ℝ) by
      simp only [h]
      rw [Finset.sum_boole]]
    rw [Fintype.card_fun, Fintype.card_fin]
    push_cast
    exact hpush
  have hevent_le : ∀ x : Fin k → U, h x ≤ grPullback g x := by
    intro x
    by_cases hxspan : Submodule.span F2 (Set.range (res ∘ x)) = ⊤
    · have hxres : LinearIndependent F2 (res ∘ x) := by
        rw [linearIndependent_iff_card_eq_finrank_span, Fintype.card_fin,
          Set.finrank, hxspan, finrank_top, hrank]
      have hx : IndepTuple x := LinearIndependent.of_comp res hxres
      rw [grPullback_of_indep g hx]
      have hmap : Submodule.map res (spanTuple x) = ⊤ := by
        rw [spanTuple, Submodule.map_span, ← Set.range_comp]
        exact hxspan
      simp [h, hxspan, g, hmap]
    · rw [show h x = 0 by simp [h, hxspan]]
      by_cases hx : IndepTuple x
      · rw [grPullback_of_indep g hx]
        simp only [g]
        split <;> norm_num
      · rw [grPullback_of_not_indep g hx]
  have havgPull : Probability.avg h ≤ Probability.avg (grPullback g) :=
    Probability.avg_le_avg hevent_le
  have hsumG : 0 ≤ ∑ L : GrVertex k U, g L := by
    apply Finset.sum_nonneg
    intro L _
    simp only [g]
    split <;> norm_num
  have hpullOne : ∀ x : Fin k → U,
      grPullback (fun _ : GrVertex k U => (1 : ℝ)) x ≤ 1 := by
    intro x
    by_cases hx : IndepTuple x
    · rw [grPullback_of_indep _ hx]
    · rw [grPullback_of_not_indep _ hx]
      norm_num
  have hcountNat :
      orderedBasisCount k * Fintype.card (GrVertex k U) ≤
        Fintype.card (Fin k → U) := by
    have hsum :=
      sum_grPullback (V := U) (ell := k) (fun _ : GrVertex k U => (1 : ℝ))
    have hle : (∑ x : Fin k → U,
        grPullback (fun _ : GrVertex k U => (1 : ℝ)) x) ≤
          ∑ _x : Fin k → U, (1 : ℝ) :=
      Finset.sum_le_sum fun x _ => hpullOne x
    rw [hsum, Finset.sum_const, Finset.sum_const,
      Finset.card_univ, Finset.card_univ, nsmul_eq_mul, nsmul_eq_mul,
      mul_one] at hle
    have hle' : (orderedBasisCount k : ℝ) *
        Fintype.card (GrVertex k U) ≤ Fintype.card (Fin k → U) := by
      simpa using hle
    exact_mod_cast hle'
  have hcount : (orderedBasisCount k : ℝ) *
      Fintype.card (GrVertex k U) ≤ Fintype.card (Fin k → U) := by
    exact_mod_cast hcountNat
  have havgPull_le : Probability.avg (grPullback g) ≤ Probability.avg g := by
    rw [Probability.avg, Probability.avg, sum_grPullback]
    have hcardX : (0 : ℝ) < Fintype.card (Fin k → U) := by positivity
    have hcardG : (0 : ℝ) < Fintype.card (GrVertex k U) := by positivity
    rw [div_le_iff₀ hcardX]
    rw [show (∑ L : GrVertex k U, g L) /
        Fintype.card (GrVertex k U) * Fintype.card (Fin k → U) =
      ((∑ L : GrVertex k U, g L) * Fintype.card (Fin k → U)) /
        Fintype.card (GrVertex k U) by ring]
    rw [le_div_iff₀ hcardG]
    calc
      (orderedBasisCount k : ℝ) * (∑ L : GrVertex k U, g L) *
          Fintype.card (GrVertex k U) =
        ((orderedBasisCount k : ℝ) * Fintype.card (GrVertex k U)) *
          ∑ L : GrVertex k U, g L := by ring
      _ ≤ Fintype.card (Fin k → U) * ∑ L : GrVertex k U, g L :=
        mul_le_mul_of_nonneg_right hcount hsumG
      _ = (∑ L : GrVertex k U, g L) *
          Fintype.card (Fin k → U) := by ring
  simpa only [g] using hquarter.trans (havgPull.trans havgPull_le)

/-! ## The quotient projection attached to an interval -/

/-- First-coordinate projection descends from `B` to a map
`B/A → firstCoordinates/proj(A)`. -/
def intervalFirstProjection {ell m : ℕ}
    (A B : Submodule F2 (ChartAmbient ell m)) :
    intervalAmbient A B →ₗ[F2]
      ((Fin ell → F2) ⧸
        Submodule.map
          (LinearMap.fst F2 (Fin ell → F2) (Fin m → F2)) A) := by
  let proj := LinearMap.fst F2 (Fin ell → F2) (Fin m → F2)
  let PA := Submodule.map proj A
  let p := A.comap B.subtype
  exact p.liftQ (PA.mkQ.comp (proj.comp B.subtype)) (by
    intro x hx
    rw [LinearMap.mem_ker]
    change PA.mkQ (proj x.1) = 0
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact ⟨x.1, hx, rfl⟩)

/-- A graph vertex below `B` makes the descended first projection onto. -/
theorem intervalFirstProjection_surjective_of_graph_mem
    {ell m : ℕ} {A B : Submodule F2 (ChartAmbient ell m)}
    {M : Mat ell m} (hMB : graphSubmodule M ≤ B) :
    Function.Surjective (intervalFirstProjection A B) := by
  intro y
  let proj := LinearMap.fst F2 (Fin ell → F2) (Fin m → F2)
  let PA := Submodule.map proj A
  obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective PA y
  let bx : B := ⟨graphMap M x, hMB ⟨x, rfl⟩⟩
  refine ⟨(A.comap B.subtype).mkQ bx, ?_⟩
  change PA.mkQ (proj bx.1) = PA.mkQ x
  congr 1

/-- If `A` lies in one graph vertex, quotienting the first coordinates by
`proj(A)` leaves dimension `ell - dim A`. -/
theorem finrank_firstProjectionQuotient
    {ell m : ℕ} {A : Submodule F2 (ChartAmbient ell m)}
    {M : Mat ell m} (hAM : A ≤ graphSubmodule M) :
    Module.finrank F2
      ((Fin ell → F2) ⧸
        Submodule.map
          (LinearMap.fst F2 (Fin ell → F2) (Fin m → F2)) A) =
      ell - Module.finrank F2 A := by
  let proj := LinearMap.fst F2 (Fin ell → F2) (Fin m → F2)
  let f := proj.comp A.subtype
  have hinj : Function.Injective f := by
    intro x y hxy
    apply Subtype.ext
    obtain ⟨a, ha⟩ := hAM x.2
    obtain ⟨b, hb⟩ := hAM y.2
    have hab : a = b := by
      calc
        a = (graphMap M a).1 := rfl
        _ = x.1.1 := congrArg Prod.fst ha
        _ = y.1.1 := hxy
        _ = (graphMap M b).1 := congrArg Prod.fst hb.symm
        _ = b := rfl
    exact ha.symm.trans ((congrArg (graphMap M) hab).trans hb)
  have hrange : LinearMap.range f = Submodule.map proj A := by
    change LinearMap.range (proj.comp A.subtype) = Submodule.map proj A
    rw [LinearMap.range_comp, Submodule.range_subtype]
  have hker : LinearMap.ker f = ⊥ := LinearMap.ker_eq_bot.mpr hinj
  have hPA := LinearMap.finrank_range_add_finrank_ker f
  rw [hrange, hker, finrank_bot, add_zero] at hPA
  have hquot := Submodule.finrank_quotient_add_finrank
    (Submodule.map proj A)
  have hE : Module.finrank F2 (Fin ell → F2) = ell := by simp
  change Module.finrank F2
      ((Fin ell → F2) ⧸ Submodule.map proj A) =
    ell - Module.finrank F2 A
  omega

/-- The quotient-side first image is the quotient of the interval-side first
image under the interval correspondence. -/
theorem map_intervalFirstProjection {ell m : ℕ}
    {A B : Submodule F2 (ChartAmbient ell m)} (hAB : A ≤ B)
    (q : Submodule F2 (intervalAmbient A B)) :
    Submodule.map (intervalFirstProjection A B) q =
      Submodule.map
        (Submodule.map
          (LinearMap.fst F2 (Fin ell → F2) (Fin m → F2)) A).mkQ
        (Submodule.map
          (LinearMap.fst F2 (Fin ell → F2) (Fin m → F2))
          ((intervalOrderIso hAB q :
            {p : Submodule F2 (ChartAmbient ell m) // A ≤ p ∧ p ≤ B}) :
              Submodule F2 (ChartAmbient ell m))) := by
  let proj := LinearMap.fst F2 (Fin ell → F2) (Fin m → F2)
  let PA := Submodule.map proj A
  let p := A.comap B.subtype
  let C := Submodule.comap p.mkQ q
  have hq : Submodule.map p.mkQ C = q := by
    change Submodule.map p.mkQ (Submodule.comap p.mkQ q) = q
    rw [Submodule.map_comap_eq_self]
    simp
  rw [intervalOrderIso_apply_coe]
  change Submodule.map (p.liftQ (PA.mkQ.comp (proj.comp B.subtype)) _) q =
    Submodule.map PA.mkQ
      (Submodule.map proj (Submodule.map B.subtype C))
  rw [← hq, ← Submodule.map_comp, Submodule.liftQ_mkQ,
    ← Submodule.map_comp, ← Submodule.map_comp]
  congr 1

/-- For a subspace containing `A`, its image in the quotient by `A` is full
exactly when the original subspace is full. -/
theorem map_mkQ_eq_top_iff_of_le {E : Type*}
    [AddCommGroup E] [Module F2 E]
    (A p : Submodule F2 E) (hAp : A ≤ p) :
    Submodule.map A.mkQ p = ⊤ ↔ p = ⊤ := by
  constructor
  · intro h
    have hc := congrArg (Submodule.comap A.mkQ) h
    rw [Submodule.comap_map_mkQ, sup_eq_right.mpr hAp] at hc
    simpa using hc
  · rintro rfl
    rw [Submodule.map_top, Submodule.range_mkQ]

/-- Under the interval correspondence, surjectivity of the descended map is
exactly full first-coordinate projection of the original subspace. -/
theorem map_intervalFirstProjection_eq_top_iff {ell m : ℕ}
    {A B : Submodule F2 (ChartAmbient ell m)} (hAB : A ≤ B)
    (q : Submodule F2 (intervalAmbient A B)) :
    Submodule.map (intervalFirstProjection A B) q = ⊤ ↔
      Submodule.map
        (LinearMap.fst F2 (Fin ell → F2) (Fin m → F2))
        ((intervalOrderIso hAB q :
          {p : Submodule F2 (ChartAmbient ell m) // A ≤ p ∧ p ≤ B}) :
            Submodule F2 (ChartAmbient ell m)) = ⊤ := by
  rw [map_intervalFirstProjection hAB q]
  apply map_mkQ_eq_top_iff_of_le
  exact Submodule.map_mono (intervalOrderIso hAB q).2.1

/-! ## The interval chart-density theorem -/

open Boolean Grassmann
open Classical in
/-- **BKS interval chart-density bound.**  If `[A,B]` contains one graph
vertex, at least a quarter of its `ell`-spaces have full first projection and
hence lie in the matrix chart. -/
theorem quarter_le_avgOn_fullProjection_grSlice
    {ell m : ℕ} {A B : Submodule F2 (ChartAmbient ell m)}
    {M : Mat ell m} (hAM : A ≤ graphSubmodule M)
    (hMB : graphSubmodule M ≤ B) :
    (1 : ℝ) / 4 ≤
      Probability.avgOn (grSlice ell A B) (fun L =>
        if FullProjection L then (1 : ℝ) else 0) := by
  have hAB : A ≤ B := hAM.trans hMB
  have hAell : Module.finrank F2 A ≤ ell := by
    have h := Submodule.finrank_mono hAM
    rwa [graphSubmodule_finrank] at h
  let k := ell - Module.finrank F2 A
  have hell : ell = Module.finrank F2 A + k := by omega
  let e : GrVertex k (intervalAmbient A B) ≃
      {L : GrVertex ell (ChartAmbient ell m) // L ∈ grSlice ell A B} :=
    (grIntervalEquiv (ell := ell) hAB rfl hell).symm.trans
      (Equiv.subtypeEquivRight fun L =>
        (Grassmann.mem_grSlice
          (ell := ell) (A := A) (B := B)).symm)
  have hpt (q : GrVertex k (intervalAmbient A B)) :
      Submodule.map (intervalFirstProjection A B)
          (q : Submodule F2 (intervalAmbient A B)) = ⊤ ↔
        FullProjection (e q).1 := by
    change Submodule.map (intervalFirstProjection A B) q = ⊤ ↔
      Submodule.map
        (LinearMap.fst F2 (Fin ell → F2) (Fin m → F2))
        ((intervalOrderIso hAB (q : Submodule F2 (intervalAmbient A B)) :
          {p : Submodule F2 (ChartAmbient ell m) // A ≤ p ∧ p ≤ B}) :
            Submodule F2 (ChartAmbient ell m)) = ⊤
    exact map_intervalFirstProjection_eq_top_iff hAB q
  calc
    (1 : ℝ) / 4 ≤ Probability.avg (fun q : GrVertex k (intervalAmbient A B) =>
        if Submodule.map (intervalFirstProjection A B)
          (q : Submodule F2 (intervalAmbient A B)) = ⊤ then (1 : ℝ) else 0) :=
      quarter_le_avg_surjectiveSubspace (intervalFirstProjection A B)
        (intervalFirstProjection_surjective_of_graph_mem hMB)
        (finrank_firstProjectionQuotient hAM)
    _ = Probability.avg (fun q : GrVertex k (intervalAmbient A B) =>
        if FullProjection (e q).1 then (1 : ℝ) else 0) := by
      apply Probability.avg_eq_of_const
      intro q
      by_cases hq : Submodule.map (intervalFirstProjection A B)
          (q : Submodule F2 (intervalAmbient A B)) = ⊤
      · simp [hq, (hpt q).mp hq]
      · have hn : ¬ FullProjection (e q).1 := fun h => hq ((hpt q).mpr h)
        simp [hq, hn]
    _ = Probability.avgOn (grSlice ell A B) (fun L =>
        if FullProjection L then (1 : ℝ) else 0) :=
      DKKMS.avg_eq_avgOn_of_equiv e
        (fun L : GrVertex ell (ChartAmbient ell m) =>
          if FullProjection L then (1 : ℝ) else 0)

end UniqueGames.BKS
