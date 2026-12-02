import Grassmann.BilinearForms.Fiber.Family.CommonFamilyGrouping

/-! Minimal three-slice family labels belong to the actual output supports. -/

noncomputable section
namespace Grassmann.BilinearForms
open Grassmann.BilinearForms Boolean AffineStrips Classical

/-- Every factor in a genuine minimal common-P three-slice family belongs
to the corresponding coefficient space of its actual output tensor. -/
theorem tensorCommonPFamilySpace_factors_mem {p q r : ℕ}
    (X : TensorSpace p q r) (u : Fin p → F2) (b b' : NonzeroVector q)
    (hX : X ∈ tensorCommonPFamilySpace u b b')
    (hnot : ¬ IsPartitionRankAtMostTwo X) :
    u ∈ tensorPModeSpace X ∧ b.val ∈ tensorQModeSpace X ∧ b'.val ∈ tensorQModeSpace X := by
  obtain ⟨Y, hY, Z, hZ, hYZ⟩ := Submodule.mem_sup.mp hX
  obtain ⟨U, hU, V, hV, hUV⟩ := Submodule.mem_sup.mp hY
  obtain ⟨B, hB⟩ := (mem_tensorStrip_row_iff _ _).mp hU
  obtain ⟨C, hC⟩ := (mem_tensorStrip_column_iff _ _).mp hV
  obtain ⟨C', hC'⟩ := (mem_tensorStrip_column_iff _ _).mp hZ
  have hx : X = tensorOfU u B + tensorOfV b.val C + tensorOfV b'.val C' := by
    rw [← hYZ, ← hUV, hB, hC, hC']
  have hu : u ∈ tensorPModeSpace X := by
    by_contra hn
    obtain ⟨phi, hphi, hzero⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hn inferInstance
    have hpu : phi u = 1 := by
      rcases f2_eq_zero_or_one (phi u) with h | h
      · exact False.elim (hphi h)
      · exact h
    let v : Fin r → F2 := fun k => phi (fun i => C i k)
    let v' : Fin r → F2 := fun k => phi (fun i => C' i k)
    have hcoef (j : Fin q) (k : Fin r) : B j k = b.val j * v k + b'.val j * v' k := by
      have hmem : (fun i => X i j k) ∈ tensorPModeSpace X := by
        apply Submodule.subset_span
        refine ⟨finProdFinEquiv (j,k), ?_⟩
        funext i
        change X i (finProdFinEquiv.symm (finProdFinEquiv (j,k))).1
          (finProdFinEquiv.symm (finProdFinEquiv (j,k))).2 = X i j k
        rw [Equiv.symm_apply_apply]
      have hz : phi (fun i => X i j k) = 0 := by
        have hm : phi (fun i => X i j k) ∈ (tensorPModeSpace X).map phi := ⟨_, hmem, rfl⟩
        rw [hzero] at hm
        exact hm
      have he : (fun i => X i j k) = B j k • u + b.val j • (fun i => C i k) +
          b'.val j • (fun i => C' i k) := by
        rw [hx]
        funext i
        change (u i * B j k + b.val j * C i k) + b'.val j * C' i k =
          B j k * u i + b.val j * C i k + b'.val j * C' i k
        ring
      rw [he, map_add, map_add, map_smul, map_smul, map_smul, hpu] at hz
      change B j k * 1 + b.val j * v k + b'.val j * v' k = 0 at hz
      simp only [mul_one, add_assoc] at hz
      exact (f2_add_eq_zero_iff_eq _ _).mp hz
    apply hnot
    refine ⟨tensorOfV b.val (C + outerProduct u v), tensorOfV b'.val (C' + outerProduct u v'),
      Or.inr (Or.inl ⟨_, _, rfl⟩), Or.inr (Or.inl ⟨_, _, rfl⟩), ?_⟩
    rw [hx]
    ext i j k
    change u i * B j k + b.val j * C i k + b'.val j * C' i k =
      b.val j * (C i k + u i * v k) + b'.val j * (C' i k + u i * v' k)
    rw [hcoef]
    ring
  have hcol (v v' : Fin q → F2) (D D' : MatrixSpace p r)
      (hx' : X = tensorOfU u B + tensorOfV v D + tensorOfV v' D') :
      v ∈ tensorQModeSpace X := by
    by_contra hn
    obtain ⟨phi, hphi, hzero⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hn inferInstance
    have hpv : phi v = 1 := by
      rcases f2_eq_zero_or_one (phi v) with h | h
      · exact False.elim (hphi h)
      · exact h
    let w : Fin r → F2 := fun k => phi (fun j => B j k)
    have hcoef (i : Fin p) (k : Fin r) : D i k = u i * w k + D' i k * phi v' := by
      have hmem : (fun j => X i j k) ∈ tensorQModeSpace X := by
        apply Submodule.subset_span
        refine ⟨finProdFinEquiv (i,k), ?_⟩
        funext j
        change X (finProdFinEquiv.symm (finProdFinEquiv (i,k))).1 j
          (finProdFinEquiv.symm (finProdFinEquiv (i,k))).2 = X i j k
        rw [Equiv.symm_apply_apply]
      have hz : phi (fun j => X i j k) = 0 := by
        have hm : phi (fun j => X i j k) ∈ (tensorQModeSpace X).map phi := ⟨_, hmem, rfl⟩
        rw [hzero] at hm
        exact hm
      have he : (fun j => X i j k) = u i • (fun j => B j k) + D i k • v + D' i k • v' := by
        rw [hx']
        funext j
        change (u i * B j k + v j * D i k) + v' j * D' i k =
          u i * B j k + D i k * v j + D' i k * v' j
        ring
      rw [he, map_add, map_add, map_smul, map_smul, map_smul, hpv] at hz
      change u i * w k + D i k * 1 + D' i k * phi v' = 0 at hz
      simp only [mul_one] at hz
      apply (f2_add_eq_zero_iff_eq _ _).mp
      calc
        D i k + (u i * w k + D' i k * phi v') =
            u i * w k + D i k + D' i k * phi v' := by ring
        _ = 0 := hz
    apply hnot
    refine ⟨tensorOfU u (B + outerProduct v w), tensorOfV (v' + phi v' • v) D',
      Or.inl ⟨_, _, rfl⟩, Or.inr (Or.inl ⟨_, _, rfl⟩), ?_⟩
    rw [hx']
    ext i j k
    change u i * B j k + v j * D i k + v' j * D' i k =
      u i * (B j k + v j * w k) + (v' j + phi v' * v j) * D' i k
    rw [hcoef]
    ring
  refine ⟨hu, hcol b.val b'.val C C' hx, hcol b'.val b.val C' C ?_⟩
  rw [hx]
  abel

end Grassmann.BilinearForms
