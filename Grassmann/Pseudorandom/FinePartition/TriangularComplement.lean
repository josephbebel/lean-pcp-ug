import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Grassmann.Pseudorandom.FinePartition.Coordinates

/-!
# TR18-006 Appendix A.3 — simultaneous triangular p/q complement

The A8--A11 rows are completed by the unmatched axes
`p_Delta0, p_DeltaTail, q_Delta0, q_Delta1, q_Omega1`.  The displayed
triangular laws imply that this combined family spans the full product
ambient.  This is the common-coordinate complement required by basis (26).
-/

noncomputable section

namespace Grassmann.Pseudorandom
namespace FinePartition

universe u v w

variable {K : Type u} {P : Type v} {Q : Type w}
variable [DivisionRing K] [AddCommGroup P] [AddCommGroup Q]
variable [Module K P] [Module K Q]

/-- The exact A8--A11 row index. -/
abbrev fineRowIndex
    [FiniteDimensional K (P × Q)] {hPQ : Module.finrank K P = Module.finrank K Q}
    {W : Submodule K (P × Q)}
    (H : TriangularPartition (K := K) hPQ W) :=
  (((H.delta1 ⊕ H.deltaTail) ⊕ (H.omega1 ⊕ H.omega2)) ⊕ H.omega2)

/-- The unmatched p/q axes completing A8--A11. -/
abbrev fineComplementIndex
    [FiniteDimensional K (P × Q)] {hPQ : Module.finrank K P = Module.finrank K Q}
    {W : Submodule K (P × Q)}
    (H : TriangularPartition (K := K) hPQ W) :=
  (H.delta0 ⊕ H.deltaTail) ⊕ ((H.delta0 ⊕ H.delta1) ⊕ H.omega1)

/-- The paper's A8--A11 rows in the product ambient. -/
def fineRowFamily
    [FiniteDimensional K (P × Q)] {hPQ : Module.finrank K P = Module.finrank K Q}
    {W : Submodule K (P × Q)}
    (H : TriangularPartition (K := K) hPQ W) :
    fineRowIndex H → P × Q :=
  fun s => (H.wBasis s : P × Q)

/-- The explicit unmatched axes used by the simultaneous complement. -/
def fineComplementFamily
    [FiniteDimensional K (P × Q)] {hPQ : Module.finrank K P = Module.finrank K Q}
    {W : Submodule K (P × Q)}
    (H : TriangularPartition (K := K) hPQ W) :
    fineComplementIndex H → P × Q
  | Sum.inl (Sum.inl d) =>
      (H.pBasis (H.partition.symm (Sum.inl (Sum.inl (Sum.inl (Sum.inl d))))), 0)
  | Sum.inl (Sum.inr j) =>
      (H.pBasis (H.partition.symm (Sum.inl (Sum.inl (Sum.inr j)))), 0)
  | Sum.inr (Sum.inl (Sum.inl d)) =>
      (0, H.qBasis (H.partition.symm (Sum.inl (Sum.inl (Sum.inl (Sum.inl d))))))
  | Sum.inr (Sum.inl (Sum.inr i)) =>
      (0, H.qBasis (H.partition.symm (Sum.inl (Sum.inl (Sum.inl (Sum.inr i))))))
  | Sum.inr (Sum.inr o) =>
      (0, H.qBasis (H.partition.symm (Sum.inl (Sum.inr o))))

/-- A8--A11 together with the unmatched axes span the entire matched product
ambient.  The proof follows the triangular elimination order of Appendix A.3. -/
theorem fineRow_sup_complement_span_eq_top
    [FiniteDimensional K (P × Q)] {hPQ : Module.finrank K P = Module.finrank K Q}
    {W : Submodule K (P × Q)}
    (H : TriangularPartition (K := K) hPQ W)
    (hsemantic : terminalQSemantic H) :
    Submodule.span K (Set.range (Sum.elim
      (fineRowFamily H)
      (fineComplementFamily H))) = ⊤ := by
  let S := Submodule.span K (Set.range (Sum.elim
    (fineRowFamily H)
    (fineComplementFamily H)))
  have hrow (s : fineRowIndex H) :
      fineRowFamily H s ∈ S :=
    Submodule.subset_span ⟨Sum.inl s, rfl⟩
  have hcomp (s : fineComplementIndex H) :
      fineComplementFamily H s ∈ S :=
    Submodule.subset_span ⟨Sum.inr s, rfl⟩
  have hp_d0 (d : H.delta0) :
      (H.pBasis (H.partition.symm (Sum.inl (Sum.inl (Sum.inl (Sum.inl d))))), 0) ∈ S :=
    hcomp (Sum.inl (Sum.inl d))
  have hp_tail (j : H.deltaTail) :
      (H.pBasis (H.partition.symm (Sum.inl (Sum.inl (Sum.inr j)))), 0) ∈ S :=
    hcomp (Sum.inl (Sum.inr j))
  have hq_d0 (d : H.delta0) :
      (0, H.qBasis (H.partition.symm (Sum.inl (Sum.inl (Sum.inl (Sum.inl d)))))) ∈ S :=
    hcomp (Sum.inr (Sum.inl (Sum.inl d)))
  have hq_d1 (i : H.delta1) :
      (0, H.qBasis (H.partition.symm (Sum.inl (Sum.inl (Sum.inl (Sum.inr i)))))) ∈ S :=
    hcomp (Sum.inr (Sum.inl (Sum.inr i)))
  have hq_o1 (o : H.omega1) :
      (0, H.qBasis (H.partition.symm (Sum.inl (Sum.inr o)))) ∈ S :=
    hcomp (Sum.inr (Sum.inr o))
  have hqOmega1Span :
      (omega1QSpan H).map (LinearMap.inr K P Q) ≤ S := by
    rw [Submodule.map_span]
    apply Submodule.span_le.mpr
    rintro _ ⟨_, ⟨o, rfl⟩, rfl⟩
    exact hq_o1 o
  have hq_a10 (i : H.omega1 ⊕ H.omega2) :
      (0, a10QCorrection H i) ∈ S := by
    apply hqOmega1Span
    exact ⟨a10QCorrection H i, hsemantic.2 i, rfl⟩
  have hp_terminal (i : H.omega1 ⊕ H.omega2) :
      (H.pBasis (a10PIndex H i), 0) ∈ S := by
    have hd := S.sub_mem (hrow (Sum.inl (Sum.inr i))) (hq_a10 i)
    rcases i with o | o
    · change
        ((H.wBasis (Sum.inl (Sum.inr (Sum.inl o))) : ↥W) : P × Q) -
            (0, a10QCorrection H (Sum.inl o)) ∈ S at hd
      convert hd using 1
      ext
      · simpa [a10PIndex] using (H.a10_fst (Sum.inl o)).symm
      · simp [a10QCorrection]
    · change
        ((H.wBasis (Sum.inl (Sum.inr (Sum.inr o))) : ↥W) : P × Q) -
            (0, a10QCorrection H (Sum.inr o)) ∈ S at hd
      convert hd using 1
      ext
      · simpa [a10PIndex] using (H.a10_fst (Sum.inr o)).symm
      · simp [a10QCorrection]
  have hpTailOmegaSpan :
      (Submodule.span K (Set.range (fun s : H.deltaTail ⊕ (H.omega1 ⊕ H.omega2) =>
        H.pBasis (tailOmegaPIndex H s)))).map
          (LinearMap.inl K P Q) ≤ S := by
    rw [Submodule.map_span]
    apply Submodule.span_le.mpr
    rintro _ ⟨_, ⟨s, rfl⟩, rfl⟩
    rcases s with j | (o | o)
    · exact hp_tail j
    · exact hp_terminal (Sum.inl o)
    · exact hp_terminal (Sum.inr o)
  have hp_a9corr (j : H.deltaTail) :
      (a9PCorrection H j, 0) ∈ S := by
    apply hpTailOmegaSpan
    refine ⟨a9PCorrection H j, ?_, rfl⟩
    have hmem := H.a9_fst_mem_tailOmega j
    change a9PCorrection H j ∈
      Submodule.span K (Set.range (fun s : H.deltaTail ⊕ (H.omega1 ⊕ H.omega2) =>
        H.pBasis (H.partition.symm
          (Sum.elim
            (fun j => Sum.inl (Sum.inl (Sum.inr j)))
            (Sum.elim (fun o => Sum.inl (Sum.inr o)) (fun o => Sum.inr o)) s)))) at hmem
    have hfamily :
        (fun s : H.deltaTail ⊕ (H.omega1 ⊕ H.omega2) =>
          H.pBasis (H.partition.symm
            (Sum.elim
              (fun j => Sum.inl (Sum.inl (Sum.inr j)))
              (Sum.elim (fun o => Sum.inl (Sum.inr o)) (fun o => Sum.inr o)) s))) =
          fun s => H.pBasis (tailOmegaPIndex H s) := by
      funext s
      rcases s with j | (o | o) <;> rfl
    rw [hfamily] at hmem
    exact hmem
  have hq_tail (j : H.deltaTail) :
      (0, H.qBasis (deltaTailQIndex H j)) ∈ S := by
    have hd := S.sub_mem (hrow (Sum.inl (Sum.inl (Sum.inr j)))) (hp_a9corr j)
    change
      ((H.wBasis (Sum.inl (Sum.inl (Sum.inr j))) : ↥W) : P × Q) -
          (a9PCorrection H j, 0) ∈ S at hd
    convert hd using 1
    ext
    · simp [a9PCorrection]
    · simpa [deltaTailQIndex] using (H.a9_snd j).symm
  have hq_o2 (o : H.omega2) :
      (0, H.qBasis (a11QIndex H o)) ∈ S := by
    have hr := hrow (Sum.inr o)
    change ((H.wBasis (Sum.inr o) : ↥W) : P × Q) ∈ S at hr
    convert hr using 1
    ext
    · simpa using (H.a11_fst o).symm
    · simpa [a11QIndex] using (H.a11_snd o).symm
  have hq_all (k : H.ι) : (0, H.qBasis k) ∈ S := by
    rw [← H.partition.symm_apply_apply k]
    generalize H.partition k = x
    rcases x with (((d | i) | j) | o) | o
    · exact hq_d0 d
    · exact hq_d1 i
    · exact hq_tail j
    · exact hq_o1 o
    · exact hq_o2 o
  have hqRange : LinearMap.range (LinearMap.inr K P Q) ≤ S := by
    rw [LinearMap.range_eq_map, ← H.qBasis.span_eq, Submodule.map_span]
    apply Submodule.span_le.mpr
    rintro _ ⟨_, ⟨k, rfl⟩, rfl⟩
    exact hq_all k
  have hp_d1 (i : H.delta1) :
      (H.pBasis (delta1PIndex H i), 0) ∈ S := by
    have hqA8 :
        (0, ((H.wBasis (Sum.inl (Sum.inl (Sum.inl i))) : ↥W) : P × Q).2) ∈ S :=
      hqRange ⟨_, rfl⟩
    have hd := S.sub_mem (hrow (Sum.inl (Sum.inl (Sum.inl i)))) hqA8
    change
      ((H.wBasis (Sum.inl (Sum.inl (Sum.inl i))) : ↥W) : P × Q) -
          (0, ((H.wBasis (Sum.inl (Sum.inl (Sum.inl i))) : ↥W) : P × Q).2) ∈ S at hd
    convert hd using 1
    ext
    · simpa [delta1PIndex] using (H.a8_fst i).symm
    · simp
  have hp_all (k : H.ι) : (H.pBasis k, 0) ∈ S := by
    rw [← H.partition.symm_apply_apply k]
    generalize H.partition k = x
    rcases x with (((d | i) | j) | o) | o
    · exact hp_d0 d
    · exact hp_d1 i
    · exact hp_tail j
    · exact hp_terminal (Sum.inl o)
    · exact hp_terminal (Sum.inr o)
  have hpRange : LinearMap.range (LinearMap.inl K P Q) ≤ S := by
    rw [LinearMap.range_eq_map, ← H.pBasis.span_eq, Submodule.map_span]
    apply Submodule.span_le.mpr
    rintro _ ⟨_, ⟨k, rfl⟩, rfl⟩
    exact hp_all k
  change S = ⊤
  rw [eq_top_iff]
  rintro ⟨p, q⟩ _
  have hp : (p, 0) ∈ S := hpRange ⟨p, rfl⟩
  have hq : (0, q) ∈ S := hqRange ⟨q, rfl⟩
  simpa using S.add_mem hp hq

/-- The A8--A11 rows and unmatched axes have exactly the ambient product
dimension. -/
theorem fineRow_sup_complement_card_eq_finrank
    [FiniteDimensional K (P × Q)] {hPQ : Module.finrank K P = Module.finrank K Q}
    {W : Submodule K (P × Q)}
    (H : TriangularPartition (K := K) hPQ W) :
    Nat.card
        (fineRowIndex H ⊕ fineComplementIndex H) =
      Module.finrank K (P × Q) := by
  classical
  letI : Fintype (((((H.delta0 ⊕ H.delta1) ⊕ H.deltaTail) ⊕ H.omega1) ⊕
      H.omega2)) := Fintype.ofEquiv H.ι H.partition
  letI : Fintype H.delta0 :=
    Fintype.ofInjective
      (fun d => H.partition.symm (Sum.inl (Sum.inl (Sum.inl (Sum.inl d)))))
      (fun a b hab => by have := H.partition.symm.injective hab; simp_all)
  letI : Fintype H.delta1 :=
    Fintype.ofInjective
      (fun i => H.partition.symm (Sum.inl (Sum.inl (Sum.inl (Sum.inr i)))))
      (fun a b hab => by have := H.partition.symm.injective hab; simp_all)
  letI : Fintype H.deltaTail :=
    Fintype.ofInjective
      (fun j => H.partition.symm (Sum.inl (Sum.inl (Sum.inr j))))
      (fun a b hab => by have := H.partition.symm.injective hab; simp_all)
  letI : Fintype H.omega1 :=
    Fintype.ofInjective (fun o => H.partition.symm (Sum.inl (Sum.inr o)))
      (fun a b hab => by have := H.partition.symm.injective hab; simp_all)
  letI : Fintype H.omega2 :=
    Fintype.ofInjective (fun o => H.partition.symm (Sum.inr o))
      (fun a b hab => by have := H.partition.symm.injective hab; simp_all)
  letI : FiniteDimensional K P :=
    FiniteDimensional.of_injective (LinearMap.inl K P Q) LinearMap.inl_injective
  letI : FiniteDimensional K Q :=
    FiniteDimensional.of_injective (LinearMap.inr K P Q) LinearMap.inr_injective
  have hpartition : Nat.card H.ι = Module.finrank K P := by
    rw [Nat.card_eq_fintype_card]
    exact (Module.finrank_eq_card_basis H.pBasis).symm
  have hιsplit : Nat.card H.ι =
      Nat.card H.delta0 + Nat.card H.delta1 + Nat.card H.deltaTail +
        Nat.card H.omega1 + Nat.card H.omega2 := by
    rw [Nat.card_congr H.partition]
    simp only [Nat.card_sum]
  rw [Module.finrank_prod, hPQ]
  simp only [fineRowIndex, fineComplementIndex, Nat.card_sum]
  omega

/-- The actual simultaneous Appendix A.3 product basis.  Its left summand is
the paper's A8--A11 row family, while its right summand consists exactly of the
unmatched coordinate axes. -/
noncomputable def fineProductBasis
    [FiniteDimensional K (P × Q)] {hPQ : Module.finrank K P = Module.finrank K Q}
    {W : Submodule K (P × Q)}
    (H : TriangularPartition (K := K) hPQ W)
    (hsemantic : terminalQSemantic H) :
    Module.Basis
      (fineRowIndex H ⊕ fineComplementIndex H)
      K (P × Q) := by
  classical
  letI : Fintype (((((H.delta0 ⊕ H.delta1) ⊕ H.deltaTail) ⊕ H.omega1) ⊕
      H.omega2)) := Fintype.ofEquiv H.ι H.partition
  letI : Fintype H.delta0 :=
    Fintype.ofInjective
      (fun d => H.partition.symm (Sum.inl (Sum.inl (Sum.inl (Sum.inl d)))))
      (fun a b hab => by have := H.partition.symm.injective hab; simp_all)
  letI : Fintype H.delta1 :=
    Fintype.ofInjective
      (fun i => H.partition.symm (Sum.inl (Sum.inl (Sum.inl (Sum.inr i)))))
      (fun a b hab => by have := H.partition.symm.injective hab; simp_all)
  letI : Fintype H.deltaTail :=
    Fintype.ofInjective
      (fun j => H.partition.symm (Sum.inl (Sum.inl (Sum.inr j))))
      (fun a b hab => by have := H.partition.symm.injective hab; simp_all)
  letI : Fintype H.omega1 :=
    Fintype.ofInjective (fun o => H.partition.symm (Sum.inl (Sum.inr o)))
      (fun a b hab => by have := H.partition.symm.injective hab; simp_all)
  letI : Fintype H.omega2 :=
    Fintype.ofInjective (fun o => H.partition.symm (Sum.inr o))
      (fun a b hab => by have := H.partition.symm.injective hab; simp_all)
  exact basisOfTopLeSpanOfCardEqFinrank
    (Sum.elim (fineRowFamily H)
      (fineComplementFamily H))
    (by
      rw [fineRow_sup_complement_span_eq_top H hsemantic])
    (by
      simpa [Nat.card_eq_fintype_card] using
        fineRow_sup_complement_card_eq_finrank H)

@[simp] theorem fineProductBasis_apply
    [FiniteDimensional K (P × Q)] {hPQ : Module.finrank K P = Module.finrank K Q}
    {W : Submodule K (P × Q)}
    (H : TriangularPartition (K := K) hPQ W)
    (hsemantic : terminalQSemantic H)
    (s : fineRowIndex H ⊕ fineComplementIndex H) :
    fineProductBasis H hsemantic s =
      Sum.elim (fineRowFamily H)
        (fineComplementFamily H) s := by
  classical
  letI : Fintype (((((H.delta0 ⊕ H.delta1) ⊕ H.deltaTail) ⊕ H.omega1) ⊕
      H.omega2)) := Fintype.ofEquiv H.ι H.partition
  letI : Fintype H.delta0 :=
    Fintype.ofInjective
      (fun d => H.partition.symm (Sum.inl (Sum.inl (Sum.inl (Sum.inl d)))))
      (fun a b hab => by have := H.partition.symm.injective hab; simp_all)
  letI : Fintype H.delta1 :=
    Fintype.ofInjective
      (fun i => H.partition.symm (Sum.inl (Sum.inl (Sum.inl (Sum.inr i)))))
      (fun a b hab => by have := H.partition.symm.injective hab; simp_all)
  letI : Fintype H.deltaTail :=
    Fintype.ofInjective
      (fun j => H.partition.symm (Sum.inl (Sum.inl (Sum.inr j))))
      (fun a b hab => by have := H.partition.symm.injective hab; simp_all)
  letI : Fintype H.omega1 :=
    Fintype.ofInjective (fun o => H.partition.symm (Sum.inl (Sum.inr o)))
      (fun a b hab => by have := H.partition.symm.injective hab; simp_all)
  letI : Fintype H.omega2 :=
    Fintype.ofInjective (fun o => H.partition.symm (Sum.inr o))
      (fun a b hab => by have := H.partition.symm.injective hab; simp_all)
  rw [fineProductBasis,
    coe_basisOfTopLeSpanOfCardEqFinrank]

end FinePartition
end Grassmann.Pseudorandom
