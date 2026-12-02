import Grassmann.Pseudorandom.NormalForm.Positive

/-!
# Row bases adapted to a projection

The linear-algebra step used to put the rows of the §5 normal form of Khot–Minzer–Safra,
*Pseudorandom sets in Grassmann graph have near-perfect expansion* (ECCC TR18-006), into the
basis-(26) display. Here `live` is a linear map on `F2^d` (the projection onto the coordinates
the display prescribes; in the applications it reads the *live* coordinates of basis (26), the
variables of the blocks `K_s` that §7 Fourier-expands). If `live` restricted to a rowspace `W`
has the same range as an injective map `K`, then `W` has a basis whose selected rows realize `K`
under `live` and whose remaining rows have zero `live` projection. A second version also
prescribes a family of rows that `live` annihilates.
-/

noncomputable section

namespace Grassmann.Pseudorandom

open Module
open Boolean

/-- A basis of a rowspace adapted to an injective presentation of the range of a projection.

If `W` has dimension `i` and `live` restricted to `W` has the same range as the injective map
`K`, then for any injective choice of rows `rho : κ → Fin i` there is a full-row-rank map `C`
with row space `W` such that `live ∘ C = K ∘ (reading the rows rho)`: the rows `rho k` realize
the columns of `K` and all other rows lie in the kernel of `live`. -/
theorem exists_fullRowRankMap_liveProjection_eq_comp
    {i d : ℕ} {κ L : Type*}
    [Fintype κ] [DecidableEq κ]
    [AddCommGroup L] [Module F2 L]
    (W : Submodule F2 (Fin d → F2))
    (live : (Fin d → F2) →ₗ[F2] L)
    (K : (κ → F2) →ₗ[F2] L)
    (hK : Function.Injective K)
    (hrange : LinearMap.range (live.domRestrict W) = LinearMap.range K)
    (rho : κ → Fin i) (hrho : Function.Injective rho)
    (hfinrank : Module.finrank F2 W = i) :
    ∃ C : FullRowRankMap (Fin i) (Fin d),
      C.rowSpace = W ∧
        live.comp
            ((C : FullRowRankMap (Fin i) (Fin d)) :
              (Fin i → F2) →ₗ[F2] (Fin d → F2)) =
          K.comp (LinearMap.funLeft F2 F2 rho) := by
  classical
  subst i
  let liveW : W →ₗ[F2] L := live.domRestrict W
  let KRange : (κ → F2) →ₗ[F2] LinearMap.range liveW :=
    { toFun := fun x =>
        ⟨K x, by
          rw [hrange]
          exact LinearMap.mem_range_self K x⟩
      map_add' := by
        intro x y
        apply Subtype.ext
        simp
      map_smul' := by
        intro a x
        apply Subtype.ext
        simp }
  have hliveWRange : LinearMap.range liveW.rangeRestrict = ⊤ :=
    LinearMap.range_rangeRestrict liveW
  obtain ⟨sec, hsec⟩ :=
    LinearMap.exists_rightInverse_of_surjective liveW.rangeRestrict hliveWRange
  let lift : (κ → F2) →ₗ[F2] W := sec.comp KRange
  have hlift_live (x : κ → F2) : liveW (lift x) = K x := by
    have h := LinearMap.congr_fun hsec (KRange x)
    exact congrArg Subtype.val h
  have hlift : Function.Injective lift := by
    intro x y hxy
    apply hK
    rw [← hlift_live x, ← hlift_live y, hxy]
  let eK : (κ → F2) ≃ₗ[F2] LinearMap.range K :=
    LinearEquiv.ofInjective K hK
  let liveToKRange : W →ₗ[F2] LinearMap.range K :=
    { toFun := fun w =>
        ⟨liveW w, by
          rw [← hrange]
          exact LinearMap.mem_range_self liveW w⟩
      map_add' := by
        intro x y
        apply Subtype.ext
        simp
      map_smul' := by
        intro a x
        apply Subtype.ext
        simp }
  let coordsW : W →ₗ[F2] (κ → F2) := eK.symm.toLinearMap.comp liveToKRange
  have hK_coordsW (w : W) : K (coordsW w) = liveW w := by
    change ((eK (eK.symm (liveToKRange w)) : LinearMap.range K) : L) = liveW w
    rw [eK.apply_symm_apply]
    rfl
  have hcoords_lift (x : κ → F2) : coordsW (lift x) = x := by
    apply hK
    rw [hK_coordsW, hlift_live]
  obtain ⟨coords, hcoords⟩ := LinearMap.exists_extend coordsW
  let P : κ → (Fin d → F2) := fun k =>
    (lift (Pi.single k 1) : Fin d → F2)
  have hPmem (k : κ) : P k ∈ W := (lift (Pi.single k 1)).property
  have hPli : LinearIndependent F2 P := by
    have hli : LinearIndependent F2 (fun k => lift (Pi.single k (1 : F2))) := by
      have hfun :
          (fun k => lift (Pi.single k (1 : F2))) =
            lift ∘ (Pi.basisFun F2 κ) := by
        funext k
        simp [Pi.basisFun_apply]
      rw [hfun]
      exact (Pi.basisFun F2 κ).linearIndependent.map' lift
        (LinearMap.ker_eq_bot.mpr hlift)
    have hmapped := hli.map' W.subtype (Submodule.ker_subtype W)
    have hfamily :
        (W.subtype ∘ fun k => lift (Pi.single k (1 : F2))) = P := by
      rfl
    rw [hfamily] at hmapped
    exact hmapped
  have hcoordsP (k : κ) : coords (P k) = Pi.single k 1 := by
    have hcomp := LinearMap.congr_fun hcoords (lift (Pi.single k 1))
    rw [LinearMap.comp_apply, hcoords_lift] at hcomp
    exact hcomp
  obtain ⟨T, hTli, hTspan, hselected, hvanish⟩ :=
    exists_full_rows_extending_independent_subfamily_vanishing
      rho hrho P hPli hPmem coords hcoordsP
  let C : FullRowRankMap (Fin (Module.finrank F2 W)) (Fin d) :=
    FullRowRankMap.ofRows T hTli
  refine ⟨C, ?_, ?_⟩
  · show (FullRowRankMap.ofRows T hTli).rowSpace = W
    rw [FullRowRankMap.rowSpace_ofRows]
    exact hTspan
  · apply LinearMap.ext
    intro x
    rw [LinearMap.comp_apply, LinearMap.comp_apply]
    change live (frequencyCombination T x) = _
    unfold frequencyCombination
    rw [Fintype.linearCombination_apply, map_sum]
    have hliveT (j : Fin (Module.finrank F2 W)) :
        live (T j) = K (fun k => if j = rho k then 1 else 0) := by
      have hTmem : T j ∈ W := by
        rw [← hTspan]
        exact Submodule.subset_span ⟨j, rfl⟩
      let wj : W := ⟨T j, hTmem⟩
      have hcoordEq : coordsW wj = fun k => if j = rho k then 1 else 0 := by
        funext k
        have hext := LinearMap.congr_fun hcoords wj
        have hv := hvanish j k
        rw [LinearMap.comp_apply] at hext
        exact (congrFun hext k).symm.trans hv
      change liveW wj = _
      rw [← hK_coordsW, hcoordEq]
    calc
      (∑ j, live (x j • T j)) = ∑ j, x j • live (T j) := by
        apply Finset.sum_congr rfl
        intro j _
        rw [live.map_smul]
      _ = ∑ j, x j • K (fun k => if j = rho k then 1 else 0) := by
        apply Finset.sum_congr rfl
        intro j _
        rw [hliveT]
      _ = K (∑ j, x j • (fun k => if j = rho k then 1 else 0)) := by
        rw [map_sum]
        simp only [map_smul]
      _ = K ((LinearMap.funLeft F2 F2 rho) x) := by
        congr 1
        funext k
        simp [LinearMap.funLeft_apply]

/-- **The two-family version.**  A basis of a rowspace adapted both to an injective
presentation `K` of the range of the projection `live` and to a prescribed family `Q` of rows,
read by a coordinate map `theta`.

The family `Q` lies in `W`, is killed by `live`, and satisfies `theta (Q k) = Pi.single k 1`.
For injective row choices `rho`, `rho'` with disjoint images, the resulting `C` has row space
`W`, its rows `rho k` realize the columns of `K` under `live`, its rows `rho' k` are exactly
`Q k`, and `theta ∘ C` reads off the rows `rho'`; every other row has zero `live` projection
and zero `theta` coordinate.

The proof corrects the rows realizing `K` by their own `theta` coordinates
(`P k - ∑ k', theta (P k) k' • Q k'`), which makes the two prescriptions compatible; it mirrors
`selectedCorrection`.

In the proof of Lemma 7.3 of the paper both families are rows of the same fourth-row map
`C₄`, so they have to be chosen together. -/
theorem exists_fullRowRankMap_liveProjection_eq_comp_withStatic
    {i d : ℕ} {κ κ' L : Type*}
    [Fintype κ] [DecidableEq κ] [Fintype κ'] [DecidableEq κ']
    [AddCommGroup L] [Module F2 L]
    (W : Submodule F2 (Fin d → F2))
    (live : (Fin d → F2) →ₗ[F2] L)
    (K : (κ → F2) →ₗ[F2] L)
    (hK : Function.Injective K)
    (hrange : LinearMap.range (live.domRestrict W) = LinearMap.range K)
    (theta : (Fin d → F2) →ₗ[F2] (κ' → F2))
    (Q : κ' → (Fin d → F2))
    (hQmem : ∀ k, Q k ∈ W)
    (hQlive : ∀ k, live (Q k) = 0)
    (hQtheta : ∀ k, theta (Q k) = Pi.single k 1)
    (rho : κ → Fin i) (rho' : κ' → Fin i)
    (hrhoAll : Function.Injective (Sum.elim rho rho'))
    (hfinrank : Module.finrank F2 W = i) :
    ∃ C : FullRowRankMap (Fin i) (Fin d),
      C.rowSpace = W ∧
        live.comp
            ((C : FullRowRankMap (Fin i) (Fin d)) :
              (Fin i → F2) →ₗ[F2] (Fin d → F2)) =
          K.comp (LinearMap.funLeft F2 F2 rho) ∧
        theta.comp
            ((C : FullRowRankMap (Fin i) (Fin d)) :
              (Fin i → F2) →ₗ[F2] (Fin d → F2)) =
          LinearMap.funLeft F2 F2 rho' ∧
        ∀ k, ((C : FullRowRankMap (Fin i) (Fin d)) :
              (Fin i → F2) →ₗ[F2] (Fin d → F2)) (Pi.single (rho' k) 1) = Q k := by
  classical
  subst i
  let liveW : W →ₗ[F2] L := live.domRestrict W
  let KRange : (κ → F2) →ₗ[F2] LinearMap.range liveW :=
    { toFun := fun x =>
        ⟨K x, by
          rw [hrange]
          exact LinearMap.mem_range_self K x⟩
      map_add' := by
        intro x y
        apply Subtype.ext
        simp
      map_smul' := by
        intro a x
        apply Subtype.ext
        simp }
  have hliveWRange : LinearMap.range liveW.rangeRestrict = ⊤ :=
    LinearMap.range_rangeRestrict liveW
  obtain ⟨sec, hsec⟩ :=
    LinearMap.exists_rightInverse_of_surjective liveW.rangeRestrict hliveWRange
  let lift : (κ → F2) →ₗ[F2] W := sec.comp KRange
  have hlift_live (x : κ → F2) : liveW (lift x) = K x := by
    have h := LinearMap.congr_fun hsec (KRange x)
    exact congrArg Subtype.val h
  have hlift : Function.Injective lift := by
    intro x y hxy
    apply hK
    rw [← hlift_live x, ← hlift_live y, hxy]
  let eK : (κ → F2) ≃ₗ[F2] LinearMap.range K :=
    LinearEquiv.ofInjective K hK
  let liveToKRange : W →ₗ[F2] LinearMap.range K :=
    { toFun := fun w =>
        ⟨liveW w, by
          rw [← hrange]
          exact LinearMap.mem_range_self liveW w⟩
      map_add' := by
        intro x y
        apply Subtype.ext
        simp
      map_smul' := by
        intro a x
        apply Subtype.ext
        simp }
  let coordsW : W →ₗ[F2] (κ → F2) := eK.symm.toLinearMap.comp liveToKRange
  have hK_coordsW (w : W) : K (coordsW w) = liveW w := by
    change ((eK (eK.symm (liveToKRange w)) : LinearMap.range K) : L) = liveW w
    rw [eK.apply_symm_apply]
    rfl
  have hcoords_lift (x : κ → F2) : coordsW (lift x) = x := by
    apply hK
    rw [hK_coordsW, hlift_live]
  obtain ⟨coords, hcoords⟩ := LinearMap.exists_extend coordsW
  let P : κ → (Fin d → F2) := fun k =>
    (lift (Pi.single k 1) : Fin d → F2)
  have hPmem (k : κ) : P k ∈ W := (lift (Pi.single k 1)).property
  have hcoordsP (k : κ) : coords (P k) = Pi.single k 1 := by
    have hcomp := LinearMap.congr_fun hcoords (lift (Pi.single k 1))
    rw [LinearMap.comp_apply, hcoords_lift] at hcomp
    exact hcomp
  -- The family `Q` has zero `live` projection, hence zero `coords`.
  have hcoordsQ (k : κ') : coords (Q k) = 0 := by
    have hext := LinearMap.congr_fun hcoords ⟨Q k, hQmem k⟩
    rw [LinearMap.comp_apply] at hext
    have hzero : coordsW ⟨Q k, hQmem k⟩ = 0 := by
      apply hK
      rw [hK_coordsW, map_zero]
      exact hQlive k
    exact hext.trans hzero
  -- The rows `P k` corrected by their `theta` coordinates.
  let Pc : κ → (Fin d → F2) := fun k => P k - ∑ k' : κ', theta (P k) k' • Q k'
  have hPcMem (k : κ) : Pc k ∈ W := by
    refine Submodule.sub_mem _ (hPmem k) (Submodule.sum_mem _ ?_)
    intro k' _
    exact Submodule.smul_mem _ _ (hQmem k')
  have hcoordsPc (k : κ) : coords (Pc k) = Pi.single k 1 := by
    have hsum : coords (∑ k' : κ', theta (P k) k' • Q k') = 0 := by
      rw [map_sum]
      refine Finset.sum_eq_zero ?_
      intro k' _
      rw [map_smul, hcoordsQ k', smul_zero]
    show coords (P k - ∑ k' : κ', theta (P k) k' • Q k') = Pi.single k 1
    rw [map_sub, hsum, sub_zero, hcoordsP k]
  have hthetaPc (k : κ) : theta (Pc k) = 0 := by
    have hsum : theta (∑ k' : κ', theta (P k) k' • Q k') = theta (P k) := by
      rw [map_sum]
      have hcong : ∀ k' ∈ (Finset.univ : Finset κ'),
          theta (theta (P k) k' • Q k') = theta (P k) k' • Pi.single k' (1 : F2) := by
        intro k' _
        rw [map_smul, hQtheta k']
      rw [Finset.sum_congr rfl hcong, piSingleExpansion]
    show theta (P k - ∑ k' : κ', theta (P k) k' • Q k') = 0
    rw [map_sub, hsum, sub_self]
  -- The combined coordinate map and the combined prescribed family.
  let cAll : (Fin d → F2) →ₗ[F2] (κ ⊕ κ' → F2) :=
    { toFun := fun x => Sum.elim (coords x) (theta x)
      map_add' := by
        intro x y
        funext s
        rcases s with s | s <;> simp
      map_smul' := by
        intro a x
        funext s
        rcases s with s | s <;> simp }
  let Pall : κ ⊕ κ' → (Fin d → F2) := Sum.elim Pc Q
  have hPallMem (s : κ ⊕ κ') : Pall s ∈ W := by
    rcases s with k | k
    · exact hPcMem k
    · exact hQmem k
  have hcAllPall (s : κ ⊕ κ') : cAll (Pall s) = Pi.single s 1 := by
    funext t
    rcases s with k | k <;> rcases t with k'' | k''
    · show coords (Pc k) k'' = _
      rw [hcoordsPc k]
      simp [Pi.single_apply]
    · show theta (Pc k) k'' = _
      rw [hthetaPc k]
      simp
    · show coords (Q k) k'' = _
      rw [hcoordsQ k]
      simp
    · show theta (Q k) k'' = _
      rw [hQtheta k]
      simp [Pi.single_apply]
  have hPallLi : LinearIndependent F2 Pall := by
    rw [Fintype.linearIndependent_iff]
    intro g hg s
    have h := congrArg cAll hg
    rw [map_sum, map_zero] at h
    have h2 : (∑ t, g t • Pi.single t (1 : F2)) = 0 := by
      refine Eq.trans (Finset.sum_congr rfl ?_) h
      intro t _
      rw [map_smul, hcAllPall t]
    rw [piSingleExpansion] at h2
    exact congrFun h2 s
  obtain ⟨T, hTli, hTspan, hselected, hvanish⟩ :=
    exists_full_rows_extending_independent_subfamily_vanishing
      (Sum.elim rho rho') hrhoAll Pall hPallLi hPallMem cAll hcAllPall
  let C : FullRowRankMap (Fin (Module.finrank F2 W)) (Fin d) :=
    FullRowRankMap.ofRows T hTli
  have hliveT (j : Fin (Module.finrank F2 W)) :
      live (T j) = K (fun k => if j = rho k then 1 else 0) := by
    have hTmem : T j ∈ W := by
      rw [← hTspan]
      exact Submodule.subset_span ⟨j, rfl⟩
    let wj : W := ⟨T j, hTmem⟩
    have hcoordEq : coordsW wj = fun k => if j = rho k then 1 else 0 := by
      funext k
      have hext := LinearMap.congr_fun hcoords wj
      have hv := hvanish j (Sum.inl k)
      rw [LinearMap.comp_apply] at hext
      exact (congrFun hext k).symm.trans hv
    change liveW wj = _
    rw [← hK_coordsW, hcoordEq]
  have hthetaT (j : Fin (Module.finrank F2 W)) (k : κ') :
      theta (T j) k = if j = rho' k then 1 else 0 := hvanish j (Sum.inr k)
  refine ⟨C, ?_, ?_, ?_, ?_⟩
  · show (FullRowRankMap.ofRows T hTli).rowSpace = W
    rw [FullRowRankMap.rowSpace_ofRows]
    exact hTspan
  · apply LinearMap.ext
    intro x
    rw [LinearMap.comp_apply, LinearMap.comp_apply]
    change live (frequencyCombination T x) = _
    unfold frequencyCombination
    rw [Fintype.linearCombination_apply, map_sum]
    calc
      (∑ j, live (x j • T j)) = ∑ j, x j • live (T j) := by
        apply Finset.sum_congr rfl
        intro j _
        rw [live.map_smul]
      _ = ∑ j, x j • K (fun k => if j = rho k then 1 else 0) := by
        apply Finset.sum_congr rfl
        intro j _
        rw [hliveT]
      _ = K (∑ j, x j • (fun k => if j = rho k then 1 else 0)) := by
        rw [map_sum]
        simp only [map_smul]
      _ = K ((LinearMap.funLeft F2 F2 rho) x) := by
        congr 1
        funext k
        simp [LinearMap.funLeft_apply]
  · apply LinearMap.ext
    intro x
    funext k
    rw [LinearMap.comp_apply]
    change theta (frequencyCombination T x) k = _
    unfold frequencyCombination
    rw [Fintype.linearCombination_apply, map_sum]
    rw [Finset.sum_apply]
    calc
      (∑ j, (theta (x j • T j)) k) = ∑ j, x j • (if j = rho' k then 1 else 0) := by
        apply Finset.sum_congr rfl
        intro j _
        rw [theta.map_smul]
        simp only [Pi.smul_apply]
        rw [hthetaT j k]
      _ = x (rho' k) := by
        simp
  · intro k
    show (FullRowRankMap.ofRows T hTli :
        (Fin (Module.finrank F2 W) → F2) →ₗ[F2] (Fin d → F2))
      (Pi.single (rho' k) 1) = Q k
    rw [FullRowRankMap.ofRows_apply_single]
    exact hselected (Sum.inr k)

end Grassmann.Pseudorandom
