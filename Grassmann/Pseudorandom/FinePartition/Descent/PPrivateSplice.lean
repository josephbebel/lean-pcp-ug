import Grassmann.Pseudorandom.FinePartition.ActiveCoordinates

/-!
# Lemma A.3: inserting a `P`-private block

One step of the iteration in the proof of Lemma A.3 of Khot–Minzer–Safra, *Pseudorandom sets in
Grassmann graph have near-perfect expansion* (ECCC TR18-006, Appendix A).  A *`P`-private* block
is a family `gv` in `W` whose first coordinates are independent and meet neither projection of
the residual `W'` (the second one pulled back along the matching `e : P ≃ₗ[K] Q`).  If
`W = Span(gv) ⊕ W'`, then a `TriangularPartition` of `W'` extends to one of `W` by adding `gv`
to the family A₈ = `{p_i + σ(q) : i ∈ Δ₁}` of basis (19) (`splicePPrivateBlock`).  This is the
paper's step that adds `p_{t+1} + σ_{t+1}(q), …, p_d + σ_d(q)` to the partial basis and their
indices to `Δ₁`.  The `Q`-tail of the partition of `W'` (the A₉ blocks `B₂ ∪ … ∪ B_m`, indexed
by `Δ_{[2:m]}`) may be nonempty.
-/

noncomputable section

namespace Grassmann.Pseudorandom
namespace FinePartition

open Module

universe u v w

variable {K : Type u} {P : Type v} {Q : Type w}
variable [DivisionRing K] [AddCommGroup P] [AddCommGroup Q]
variable [Module K P] [Module K Q]

/--
Extension of a triangular partition by a `P`-private A₈ block.  Let `W = Span(gv) ⊕ W'`, where
the first coordinates of `gv` are linearly independent and their span is disjoint from
`W'_P ⊔ e⁻¹(W'_Q)`.  If `W'` has a `TriangularPartition` `H'` with `qBasis = e ∘ pBasis`
satisfying `terminalQSemantic`, then so does `W`.  The new partition adds `gv` to the `Δ₁`
block and keeps every A₈, A₉, A₁₀ and A₁₁ coordinate of `H'`; the matched basis vectors
for the new pivots replace `Δ₀` coordinates of `H'` (`exists_pBasis_inserting_private`).
The `Q`-tail of `H'` may be nonempty.
-/
theorem splicePPrivateBlock
    [FiniteDimensional K (P × Q)] (hPQ : finrank K P = finrank K Q)
    (e : P ≃ₗ[K] Q) (W : Submodule K (P × Q))
    {δ : Type (max v w)} {gv : δ → P × Q}
    {W' : Submodule K (P × Q)}
    (hgvfst : LinearIndependent K (fun i => (gv i).1))
    (hactiveDisjoint :
      Disjoint (Submodule.span K (Set.range (fun i => (gv i).1)))
        (W'.map (LinearMap.fst K P Q) ⊔
          matchedPullbackRightSubspace e (W'.map (LinearMap.snd K P Q))))
    (hdisjoint : Disjoint (Submodule.span K (Set.range gv)) W')
    (hjoin : Submodule.span K (Set.range gv) ⊔ W' = W)
    (H' : TriangularPartition (K := K) (P := P) (Q := Q) hPQ W')
    (hbasis : H'.qBasis = H'.pBasis.map e)
    (hsemantic : terminalQSemantic H') :
    ∃ H : TriangularPartition (K := K) (P := P) (Q := Q) hPQ W,
      H.qBasis = H.pBasis.map e ∧ terminalQSemantic H := by
  classical
  have : FiniteDimensional K P :=
    FiniteDimensional.of_injective
      (LinearMap.inl K P Q) LinearMap.inl_injective
  have : FiniteDimensional K Q :=
    FiniteDimensional.of_injective
      (LinearMap.inr K P Q) LinearMap.inr_injective
  let gvf : δ → P := fun i => (gv i).1
  obtain ⟨delta0, fintypeDelta0, partition, pBasis,
      hpDeltaOne, hpPrivate, hpTail, hpOmegaOne, hpOmegaTwo⟩ :=
    exists_pBasis_inserting_private e H' hbasis hsemantic gvf hgvfst hactiveDisjoint
  let : Fintype delta0 := fintypeDelta0
  let delta1 : Type (max v w) := H'.delta1 ⊕ δ
  let deltaTail : Type (max v w) := H'.deltaTail
  let omega1 : Type (max v w) := H'.omega1
  let omega2 : Type (max v w) := H'.omega2
  let qBasis : Module.Basis H'.ι K Q := pBasis.map e
  have hqTail : ∀ j : H'.deltaTail,
      qBasis (partition.symm (Sum.inl (Sum.inl (Sum.inr j)))) =
        H'.qBasis (H'.partition.symm (Sum.inl (Sum.inl (Sum.inr j)))) := by
    intro j
    change e (pBasis (partition.symm (Sum.inl (Sum.inl (Sum.inr j))))) = _
    rw [hpTail, hbasis]
    rfl
  have hqOmegaOne : ∀ o : H'.omega1,
      qBasis (partition.symm (Sum.inl (Sum.inr o))) =
        H'.qBasis (H'.partition.symm (Sum.inl (Sum.inr o))) := by
    intro o
    change e (pBasis (partition.symm (Sum.inl (Sum.inr o)))) = _
    rw [hpOmegaOne, hbasis]
    rfl
  have hqOmegaTwo : ∀ o : H'.omega2,
      qBasis (partition.symm (Sum.inr o)) =
        H'.qBasis (H'.partition.symm (Sum.inr o)) := by
    intro o
    change e (pBasis (partition.symm (Sum.inr o))) = _
    rw [hpOmegaTwo, hbasis]
    rfl
  have hgv : LinearIndependent K gv :=
    LinearIndependent.of_comp (LinearMap.fst K P Q) (by
      have hfun : (LinearMap.fst K P Q) ∘ gv = fun i => (gv i).1 := by
        funext i
        rfl
      rw [hfun]
      exact hgvfst)
  obtain ⟨wB, hwB⟩ := splice_basis W W' gv hgv hdisjoint hjoin H'.wBasis
  let ew : (((delta1 ⊕ deltaTail) ⊕ (omega1 ⊕ omega2)) ⊕ omega2) ≃
      δ ⊕ ((((H'.delta1 ⊕ H'.deltaTail) ⊕ (H'.omega1 ⊕ H'.omega2)) ⊕
        H'.omega2)) :=
  { toFun := fun s => match s with
      | Sum.inl (Sum.inl (Sum.inl (Sum.inl i))) =>
          Sum.inr (Sum.inl (Sum.inl (Sum.inl i)))
      | Sum.inl (Sum.inl (Sum.inl (Sum.inr i))) => Sum.inl i
      | Sum.inl (Sum.inl (Sum.inr j)) => Sum.inr (Sum.inl (Sum.inl (Sum.inr j)))
      | Sum.inl (Sum.inr o) => Sum.inr (Sum.inl (Sum.inr o))
      | Sum.inr o => Sum.inr (Sum.inr o)
    invFun := fun s => match s with
      | Sum.inl i => Sum.inl (Sum.inl (Sum.inl (Sum.inr i)))
      | Sum.inr (Sum.inl (Sum.inl (Sum.inl i))) =>
          Sum.inl (Sum.inl (Sum.inl (Sum.inl i)))
      | Sum.inr (Sum.inl (Sum.inl (Sum.inr j))) => Sum.inl (Sum.inl (Sum.inr j))
      | Sum.inr (Sum.inl (Sum.inr o)) => Sum.inl (Sum.inr o)
      | Sum.inr (Sum.inr o) => Sum.inr o
    left_inv := by rintro ((((_ | _) | _) | (_ | _)) | _) <;> rfl
    right_inv := by rintro (_ | (((_ | _) | (_ | _)) | _)) <;> rfl }
  let wBasis : Module.Basis (((delta1 ⊕ deltaTail) ⊕ (omega1 ⊕ omega2)) ⊕ omega2)
      K ↥W := wB.reindex ew.symm
  have hwBasis : ∀ s, ((wBasis s : ↥W) : P × Q) =
      ((wB (ew s) : ↥W) : P × Q) := by
    intro s
    simp only [wBasis, Module.Basis.reindex_apply, Equiv.symm_symm]
  let activeNew : Submodule K P :=
    Submodule.span K (Set.range
      (fun s : ((delta1 ⊕ deltaTail) ⊕ omega1) ⊕ omega2 =>
        pBasis (partition.symm
          (Sum.elim
            (Sum.elim
              (Sum.elim
                (fun i => Sum.inl (Sum.inl (Sum.inl (Sum.inr i))))
                (fun j => Sum.inl (Sum.inl (Sum.inr j))))
              (fun o => Sum.inl (Sum.inr o)))
            (fun o => Sum.inr o) s))))
  let laterNew : Submodule K P :=
    Submodule.span K (Set.range
      (fun s : deltaTail ⊕ (omega1 ⊕ omega2) =>
        pBasis (partition.symm
          (Sum.elim
            (fun j => Sum.inl (Sum.inl (Sum.inr j)))
            (Sum.elim
              (fun o => Sum.inl (Sum.inr o))
              (fun o => Sum.inr o)) s))))
  have hOldActive : activePSpan H' ≤ activeNew := by
    rw [activePSpan, Submodule.span_le]
    rintro _ ⟨s, rfl⟩
    rcases s with ((i | j) | o) | o
    · refine Submodule.subset_span ⟨Sum.inl (Sum.inl (Sum.inl (Sum.inl i))), ?_⟩
      change pBasis (partition.symm
        (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl i)))))) =
          H'.pBasis (H'.partition.symm
            (Sum.inl (Sum.inl (Sum.inl (Sum.inr i)))))
      exact hpDeltaOne i
    · refine Submodule.subset_span ⟨Sum.inl (Sum.inl (Sum.inr j)), ?_⟩
      change pBasis (partition.symm (Sum.inl (Sum.inl (Sum.inr j)))) =
        H'.pBasis (H'.partition.symm (Sum.inl (Sum.inl (Sum.inr j))))
      exact hpTail j
    · refine Submodule.subset_span ⟨Sum.inl (Sum.inr o), ?_⟩
      change pBasis (partition.symm (Sum.inl (Sum.inr o))) =
        H'.pBasis (H'.partition.symm (Sum.inl (Sum.inr o)))
      exact hpOmegaOne o
    · refine Submodule.subset_span ⟨Sum.inr o, ?_⟩
      change pBasis (partition.symm (Sum.inr o)) =
        H'.pBasis (H'.partition.symm (Sum.inr o))
      exact hpOmegaTwo o
  have hPrivateActive : Submodule.span K (Set.range gvf) ≤ activeNew := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    refine Submodule.subset_span ⟨Sum.inl (Sum.inl (Sum.inl (Sum.inr i))), ?_⟩
    change pBasis (partition.symm
      (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr i)))))) = gvf i
    exact hpPrivate i
  have hOldLater : laterPSpan H' ≤ laterNew := by
    rw [laterPSpan, Submodule.span_le]
    rintro _ ⟨s, rfl⟩
    rcases s with j | (o | o)
    · refine Submodule.subset_span ⟨Sum.inl j, ?_⟩
      change pBasis (partition.symm (Sum.inl (Sum.inl (Sum.inr j)))) =
        H'.pBasis (H'.partition.symm (Sum.inl (Sum.inl (Sum.inr j))))
      exact hpTail j
    · refine Submodule.subset_span ⟨Sum.inr (Sum.inl o), ?_⟩
      change pBasis (partition.symm (Sum.inl (Sum.inr o))) =
        H'.pBasis (H'.partition.symm (Sum.inl (Sum.inr o)))
      exact hpOmegaOne o
    · refine Submodule.subset_span ⟨Sum.inr (Sum.inr o), ?_⟩
      change pBasis (partition.symm (Sum.inr o)) =
        H'.pBasis (H'.partition.symm (Sum.inr o))
      exact hpOmegaTwo o
  have hWPsup : W.map (LinearMap.fst K P Q) =
      Submodule.span K (Set.range gvf) ⊔ W'.map (LinearMap.fst K P Q) := by
    rw [← hjoin, Submodule.map_sup, Submodule.map_span]
    congr 2
    rw [← Set.range_comp]
    rfl
  let H : TriangularPartition hPQ W :=
  { ι := H'.ι
    pBasis := pBasis
    qBasis := qBasis
    delta0 := delta0
    delta1 := delta1
    deltaTail := deltaTail
    omega1 := omega1
    omega2 := omega2
    partition := partition
    wBasis := wBasis
    a8_fst := by
      intro i
      rw [hwBasis]
      rcases i with i | i
      · show ((wB (Sum.inr (Sum.inl (Sum.inl (Sum.inl i)))) : ↥W) : P × Q).1 = _
        rw [hwB]
        simp only [Sum.elim_inr]
        rw [H'.a8_fst i]
        exact (hpDeltaOne i).symm
      · show ((wB (Sum.inl i) : ↥W) : P × Q).1 = _
        rw [hwB]
        simp only [Sum.elim_inl]
        exact (hpPrivate i).symm
    a9_snd := by
      intro j
      rw [hwBasis]
      show ((wB (Sum.inr (Sum.inl (Sum.inl (Sum.inr j)))) : ↥W) : P × Q).2 = _
      rw [hwB]
      simp only [Sum.elim_inr]
      rw [H'.a9_snd j]
      exact (hqTail j).symm
    a10_fst := by
      intro o
      rw [hwBasis]
      show ((wB (Sum.inr (Sum.inl (Sum.inr o))) : ↥W) : P × Q).1 = _
      rw [hwB]
      simp only [Sum.elim_inr]
      rw [H'.a10_fst o]
      rcases o with o | o
      · exact (hpOmegaOne o).symm
      · exact (hpOmegaTwo o).symm
    a11_fst := by
      intro o
      rw [hwBasis]
      show ((wB (Sum.inr (Sum.inr o)) : ↥W) : P × Q).1 = 0
      rw [hwB]
      simp only [Sum.elim_inr]
      exact H'.a11_fst o
    a11_snd := by
      intro o
      rw [hwBasis]
      show ((wB (Sum.inr (Sum.inr o)) : ↥W) : P × Q).2 = _
      rw [hwB]
      simp only [Sum.elim_inr]
      rw [H'.a11_snd o]
      exact (hqOmegaTwo o).symm
    hWP_le := by
      change W.map (LinearMap.fst K P Q) ≤ activeNew
      rw [hWPsup]
      exact sup_le hPrivateActive (H'.hWP_le.trans hOldActive)
    a9_fst_mem_tailOmega := by
      intro j
      change ((wBasis (Sum.inl (Sum.inl (Sum.inr j))) : ↥W) : P × Q).1 ∈ laterNew
      rw [hwBasis]
      show ((wB (Sum.inr (Sum.inl (Sum.inl (Sum.inr j)))) : ↥W) : P × Q).1 ∈ _
      rw [hwB]
      simp only [Sum.elim_inr]
      exact hOldLater (H'.a9_fst_mem_tailOmega j) }
  have hW'le : W' ≤ W := by
    rw [← hjoin]
    exact le_sup_right
  have hsemanticResult : terminalQSemantic H := by
    constructor
    · intro o
      change qBasis (partition.symm (Sum.inl (Sum.inr o))) ∈
        W.map (LinearMap.snd K P Q)
      rw [hqOmegaOne]
      exact Submodule.map_mono hW'le (hsemantic.1 o)
    · intro i
      change ((wBasis (Sum.inl (Sum.inr i)) : ↥W) : P × Q).2 ∈
        Submodule.span K (Set.range (fun o : omega1 =>
          qBasis (partition.symm (Sum.inl (Sum.inr o)))))
      rw [hwBasis]
      show ((wB (Sum.inr (Sum.inl (Sum.inr i))) : ↥W) : P × Q).2 ∈ _
      rw [hwB]
      simp only [Sum.elim_inr]
      have hspan : Submodule.span K (Set.range (fun o : omega1 =>
          qBasis (partition.symm (Sum.inl (Sum.inr o))))) = omega1QSpan H' := by
        congr 2
        funext o
        exact hqOmegaOne o
      rw [hspan]
      exact hsemantic.2 i
  refine ⟨H, ?_, hsemanticResult⟩
  rfl

end FinePartition
end Grassmann.Pseudorandom
