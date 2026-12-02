import Grassmann.Pseudorandom.FinePartition.Descent.TailCapacity

/-!
# Lemma A.3: the ordered `Q`-tail splice

`spliceQTail` prepends one peeled block to the `Q`-tail of a fine triangular partition of a
residual subspace, one step of the proof of Lemma A.3 of Khot–Minzer–Safra, *Pseudorandom sets in
Grassmann graph have near-perfect expansion* (ECCC TR18-006, Appendix A).  The `Q`-tail is the
family A₉ of basis (19), the blocks `B_k = {q_j + σ(p_{Δ[k+1:m]}) : j ∈ Δ_k}` indexed by
`Δ_{[2:m]}` (`deltaTail`); the new block becomes the earliest of them.
-/

noncomputable section

namespace Grassmann.Pseudorandom
namespace FinePartition

open Module

universe u v w x y

section LemmaA3FinePartition

variable {K : Type u} {P : Type v} {Q : Type w}
variable [DivisionRing K] [AddCommGroup P] [AddCommGroup Q]
variable [Module K P] [Module K Q]

/--
**Ordered `Q`-tail splice for Lemma A.3.**

Let `W = Span(gv) ⊕ W'`, where the second coordinates of `gv` are independent and span a
subspace disjoint from `W'_Q`, and every first coordinate of `gv` lies in `laterPSpan H'` (the
later tail and terminal `P`-coordinates of a partition `H'` of `W'`), as for the `B_k` of
Lemma A.3.  Suppose `H'` has empty `Δ₁`, at least `|δt|` unused `Δ₀` indices,
`qBasis = e ∘ pBasis`, `terminalQSemantic H'` and `laterPCoversQProjection e H'`.  Then `W` has a
`TriangularPartition` with all four of these properties, obtained by putting `gv` in front of
the `Q`-tail of `H'`. -/
theorem spliceQTail
    [FiniteDimensional K (P × Q)] (hPQ : finrank K P = finrank K Q)
    (e : P ≃ₗ[K] Q) (W : Submodule K (P × Q))
    {δt : Type (max v w)} {S : Submodule K Q} {gv : δt → P × Q}
    {W' : Submodule K (P × Q)}
    (hgvsnd_li : LinearIndependent K (fun i => (gv i).2))
    (hdissnd : Disjoint (Submodule.span K (Set.range (fun i => (gv i).2))) S)
    (hdisW' : Disjoint (Submodule.span K (Set.range gv)) W')
    (hjoinW' : Submodule.span K (Set.range gv) ⊔ W' = W)
    (hmapsnd : W'.map (LinearMap.snd K P Q) = S)
    (H' : TriangularPartition (K := K) (P := P) (Q := Q) hPQ W')
    (hNoDeltaOne : IsEmpty H'.delta1)
    (hfree : Nat.card δt ≤ Nat.card H'.delta0)
    (hgvfstLater : ∀ i, (gv i).1 ∈ laterPSpan H')
    (hbasisMatch : H'.qBasis = H'.pBasis.map e)
    (hsemantic : terminalQSemantic H')
    (hcoverage : laterPCoversQProjection e H') :
    ∃ H : TriangularPartition (K := K) (P := P) (Q := Q) hPQ W,
      IsEmpty H.delta1 ∧ terminalQSemantic H ∧
        H.qBasis = H.pBasis.map e ∧ laterPCoversQProjection e H := by
  classical
  have : FiniteDimensional K P :=
    FiniteDimensional.of_injective (LinearMap.inl K P Q) (LinearMap.inl_injective)
  have : FiniteDimensional K Q :=
    FiniteDimensional.of_injective (LinearMap.inr K P Q) (LinearMap.inr_injective)
  let hNoDelta1 : IsEmpty H'.delta1 := hNoDeltaOne
  -- `gv`'s coordinates as families.
  set gvs : δt → Q := fun i => (gv i).2 with hgvs
  -- `W_Q = span(gvs) ⊔ W'_Q` (internal direct sum `span gv ⊕ W' = W`).
  have hWQsup : W.map (LinearMap.snd K P Q) =
      Submodule.span K (Set.range gvs) ⊔ W'.map (LinearMap.snd K P Q) := by
    rw [← hjoinW', Submodule.map_sup, Submodule.map_span]
    congr 2
    rw [← Set.range_comp]; rfl
  -- `span(gvs)` disjoint from `W'_Q` (= `S`).
  have hdis_freshQ : Disjoint (Submodule.span K (Set.range gvs))
      (W'.map (LinearMap.snd K P Q)) := by
    rw [hmapsnd]; exact hdissnd
  have hWPsup : W.map (LinearMap.fst K P Q) =
      Submodule.span K (Set.range (fun i => (gv i).1)) ⊔
        W'.map (LinearMap.fst K P Q) := by
    rw [← hjoinW', Submodule.map_sup, Submodule.map_span]
    congr 2
    rw [← Set.range_comp]
    rfl
  -- Fintype on `H'.delta0` and an embedding `δt ↪ H'.delta0` from `hfree`.
  have hfd0 : Fintype H'.delta0 :=
    Fintype.ofInjective (fun i => H'.partition.symm (Sum.inl (Sum.inl (Sum.inl (Sum.inl i)))))
      (fun a b hab => by have := H'.partition.symm.injective hab; simp_all)
  have : Finite δt := hgvsnd_li.finite
  have : Fintype δt := Fintype.ofFinite δt
  have hcardle : Fintype.card δt ≤ Fintype.card H'.delta0 := by
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]; exact hfree
  obtain ⟨g⟩ := Function.Embedding.nonempty_of_card_le hcardle
  -- `H'.delta0 ≃ δ₀new ⊕ δt`: split off the image of `g`.
  let δ₀new : Type (max v w) := {d : H'.delta0 // d ∉ Set.range g}
  have : Fintype δ₀new := Subtype.fintype _
  let eΔ₀ : H'.delta0 ≃ δ₀new ⊕ δt :=
    (Equiv.sumCompl (· ∈ Set.range g)).symm.trans
      ((Equiv.sumCongr (Equiv.ofInjective g g.injective).symm
        (Equiv.refl δ₀new)).trans (Equiv.sumComm δt δ₀new))
  -- The blocks of the new partition.
  let delta1 : Type (max v w) := H'.delta1
  let deltaTail : Type (max v w) := H'.deltaTail ⊕ δt
  let omega1 : Type (max v w) := H'.omega1
  let omega2 : Type (max v w) := H'.omega2
  -- Pure inner shuffle `(((δ₀new ⊕ δt) ⊕ Δ₁) ⊕ Δtail') ≃ ((δ₀new ⊕ Δ₁) ⊕ (Δtail' ⊕ δt))`.
  let eInner : (((δ₀new ⊕ δt) ⊕ H'.delta1) ⊕ H'.deltaTail) ≃
      ((δ₀new ⊕ H'.delta1) ⊕ (H'.deltaTail ⊕ δt)) :=
  { toFun := fun s => match s with
      | Sum.inl (Sum.inl (Sum.inl d0)) => Sum.inl (Sum.inl d0)
      | Sum.inl (Sum.inl (Sum.inr i)) => Sum.inr (Sum.inr i)
      | Sum.inl (Sum.inr d1) => Sum.inl (Sum.inr d1)
      | Sum.inr t => Sum.inr (Sum.inl t)
    invFun := fun s => match s with
      | Sum.inl (Sum.inl d0) => Sum.inl (Sum.inl (Sum.inl d0))
      | Sum.inl (Sum.inr d1) => Sum.inl (Sum.inr d1)
      | Sum.inr (Sum.inl t) => Sum.inr t
      | Sum.inr (Sum.inr i) => Sum.inl (Sum.inl (Sum.inr i))
    left_inv := by rintro (((_ | _) | _) | _) <;> rfl
    right_inv := by rintro ((_ | _) | (_ | _)) <;> rfl }
  -- The reshuffle `old 5-way ≃ new 5-way`.
  let reshuffle :
      ((((H'.delta0 ⊕ H'.delta1) ⊕ H'.deltaTail) ⊕ H'.omega1) ⊕ H'.omega2) ≃
      ((((δ₀new ⊕ delta1) ⊕ deltaTail) ⊕ omega1) ⊕ omega2) :=
    (Equiv.sumCongr (Equiv.sumCongr (Equiv.sumCongr
      (Equiv.sumCongr eΔ₀ (Equiv.refl H'.delta1)) (Equiv.refl H'.deltaTail))
      (Equiv.refl H'.omega1)) (Equiv.refl H'.omega2)).trans
      (Equiv.sumCongr (Equiv.sumCongr eInner (Equiv.refl H'.omega1)) (Equiv.refl H'.omega2))
  let partition : H'.ι ≃ ((((δ₀new ⊕ delta1) ⊕ deltaTail) ⊕ omega1) ⊕ omega2) :=
    H'.partition.trans reshuffle
  -- Finiteness of the displayed blocks and the common ambient index.
  have : Fintype H'.delta1 :=
    Fintype.ofInjective (fun i => H'.partition.symm (Sum.inl (Sum.inl (Sum.inl (Sum.inr i)))))
      (fun a b hab => by have := H'.partition.symm.injective hab; simp_all)
  have : Fintype H'.deltaTail :=
    Fintype.ofInjective (fun i => H'.partition.symm (Sum.inl (Sum.inl (Sum.inr i))))
      (fun a b hab => by have := H'.partition.symm.injective hab; simp_all)
  have : Fintype H'.omega1 :=
    Fintype.ofInjective (fun o => H'.partition.symm (Sum.inl (Sum.inr o)))
      (fun a b hab => by have := H'.partition.symm.injective hab; simp_all)
  have : Fintype H'.omega2 :=
    Fintype.ofInjective (fun o => H'.partition.symm (Sum.inr o))
      (fun a b hab => by have := H'.partition.symm.injective hab; simp_all)
  have : Fintype H'.ι := Fintype.ofEquiv _ H'.partition.symm
  -- The spliced basis of `W` from `gv` (δt) and `H'.wBasis` (a basis of `W'`).
  have hgv_li : LinearIndependent K gv :=
    LinearIndependent.of_comp (LinearMap.snd K P Q) (by
      have hfun : (LinearMap.snd K P Q) ∘ gv = fun i => (gv i).2 := by funext i; rfl
      rw [hfun]; exact hgvsnd_li)
  obtain ⟨wB, hwB⟩ :=
    splice_basis W W' gv hgv_li hdisW' hjoinW' H'.wBasis
  let ew : (((delta1 ⊕ deltaTail) ⊕ (omega1 ⊕ omega2)) ⊕ omega2) ≃
      δt ⊕ ((((H'.delta1 ⊕ H'.deltaTail) ⊕ (H'.omega1 ⊕ H'.omega2)) ⊕ H'.omega2)) :=
  { toFun := fun s => match s with
      | Sum.inl (Sum.inl (Sum.inl d1)) => Sum.inr (Sum.inl (Sum.inl (Sum.inl d1)))
      | Sum.inl (Sum.inl (Sum.inr (Sum.inl j))) => Sum.inr (Sum.inl (Sum.inl (Sum.inr j)))
      | Sum.inl (Sum.inl (Sum.inr (Sum.inr i))) => Sum.inl i
      | Sum.inl (Sum.inr ω) => Sum.inr (Sum.inl (Sum.inr ω))
      | Sum.inr o2 => Sum.inr (Sum.inr o2)
    invFun := fun s => match s with
      | Sum.inl i => Sum.inl (Sum.inl (Sum.inr (Sum.inr i)))
      | Sum.inr (Sum.inl (Sum.inl (Sum.inl d1))) => Sum.inl (Sum.inl (Sum.inl d1))
      | Sum.inr (Sum.inl (Sum.inl (Sum.inr j))) => Sum.inl (Sum.inl (Sum.inr (Sum.inl j)))
      | Sum.inr (Sum.inl (Sum.inr ω)) => Sum.inl (Sum.inr ω)
      | Sum.inr (Sum.inr o2) => Sum.inr o2
    left_inv := by rintro (((_ | (_ | _)) | _) | _) <;> rfl
    right_inv := by rintro (_ | (((_ | _) | _) | _)) <;> rfl }
  let wBasis : Module.Basis (((delta1 ⊕ deltaTail) ⊕ (omega1 ⊕ omega2)) ⊕ omega2)
      K ↥W := wB.reindex ew.symm
  have hwBasis_val : ∀ s, ((wBasis s : ↥W) : P × Q) = ((wB (ew s) : ↥W) : P × Q) := by
    intro s; simp only [wBasis, Module.Basis.reindex_apply, Equiv.symm_symm]
  obtain ⟨qBasisSemantic, hqSemantic_tail_old, hqSemantic_tail_new,
      hqSemantic_omega1, hqSemantic_omega2⟩ :=
    exists_semanticTailBasis H' hsemantic gvs hgvsnd_li hdis_freshQ
      partition
  let pBasisSemantic : Module.Basis H'.ι K P := qBasisSemantic.map e.symm
  have hpSemantic_tail_old : ∀ j : H'.deltaTail,
      pBasisSemantic
          (partition.symm (Sum.inl (Sum.inl (Sum.inr (Sum.inl j))))) =
        H'.pBasis (H'.partition.symm (Sum.inl (Sum.inl (Sum.inr j)))) := by
    intro j
    change e.symm (qBasisSemantic
        (partition.symm (Sum.inl (Sum.inl (Sum.inr (Sum.inl j)))))) = _
    rw [hqSemantic_tail_old, hbasisMatch]
    simp
  have hpSemantic_tail_new : ∀ i : δt,
      pBasisSemantic
          (partition.symm (Sum.inl (Sum.inl (Sum.inr (Sum.inr i))))) =
        e.symm (gvs i) := by
    intro i
    change e.symm (qBasisSemantic
      (partition.symm (Sum.inl (Sum.inl (Sum.inr (Sum.inr i)))))) = _
    rw [hqSemantic_tail_new]
  have hpSemantic_omega1 : ∀ o : omega1,
      pBasisSemantic (partition.symm (Sum.inl (Sum.inr o))) =
        H'.pBasis (H'.partition.symm (Sum.inl (Sum.inr o))) := by
    intro o
    change e.symm (qBasisSemantic (partition.symm (Sum.inl (Sum.inr o)))) = _
    rw [hqSemantic_omega1, hbasisMatch]
    simp
  have hpSemantic_omega2 : ∀ o : omega2,
      pBasisSemantic (partition.symm (Sum.inr o)) =
        H'.pBasis (H'.partition.symm (Sum.inr o)) := by
    intro o
    change e.symm (qBasisSemantic (partition.symm (Sum.inr o))) = _
    rw [hqSemantic_omega2, hbasisMatch]
    simp
  have hLaterPSpan : laterPSpan H' ≤
      Submodule.span K (Set.range
        (fun s : deltaTail ⊕ (omega1 ⊕ omega2) =>
          pBasisSemantic (partition.symm
            (Sum.elim
              (fun j => Sum.inl (Sum.inl (Sum.inr j)))
              (Sum.elim
                (fun o => Sum.inl (Sum.inr o))
                (fun o => Sum.inr o)) s)))) := by
    unfold laterPSpan
    apply Submodule.span_mono
    rintro _ ⟨s, rfl⟩
    rcases s with j | (o1 | o2)
    · refine ⟨Sum.inl (Sum.inl j), ?_⟩
      simp only [Sum.elim_inl]
      exact hpSemantic_tail_old j
    · refine ⟨Sum.inr (Sum.inl o1), ?_⟩
      simp only [Sum.elim_inl, Sum.elim_inr]
      exact hpSemantic_omega1 o1
    · refine ⟨Sum.inr (Sum.inr o2), ?_⟩
      simp only [Sum.elim_inr]
      exact hpSemantic_omega2 o2
  let activePSpanNew : Submodule K P :=
    Submodule.span K (Set.range
      (fun s : ((delta1 ⊕ deltaTail) ⊕ omega1) ⊕ omega2 =>
        pBasisSemantic (partition.symm
          (Sum.elim
            (Sum.elim
              (Sum.elim
                (fun i => Sum.inl (Sum.inl (Sum.inl (Sum.inr i))))
                (fun j => Sum.inl (Sum.inl (Sum.inr j))))
              (fun o => Sum.inl (Sum.inr o)))
            (fun o => Sum.inr o) s))))
  have hLaterToActive :
      Submodule.span K (Set.range
        (fun s : deltaTail ⊕ (omega1 ⊕ omega2) =>
          pBasisSemantic (partition.symm
            (Sum.elim
              (fun j => Sum.inl (Sum.inl (Sum.inr j)))
              (Sum.elim
                (fun o => Sum.inl (Sum.inr o))
                (fun o => Sum.inr o)) s)))) ≤ activePSpanNew := by
    apply Submodule.span_mono
    rintro _ ⟨s, rfl⟩
    rcases s with j | (o1 | o2)
    · exact ⟨Sum.inl (Sum.inl (Sum.inr j)), rfl⟩
    · exact ⟨Sum.inl (Sum.inr o1), rfl⟩
    · exact ⟨Sum.inr o2, rfl⟩
  let Hsemantic : TriangularPartition hPQ W :=
    { ι := H'.ι
      pBasis := pBasisSemantic
      qBasis := qBasisSemantic
      delta0 := δ₀new
      delta1 := delta1
      deltaTail := deltaTail
      omega1 := omega1
      omega2 := omega2
      partition := partition
      wBasis := wBasis
      a8_fst := fun i => isEmptyElim i
      a9_snd := by
        intro j
        rcases j with j | i
        · rw [hwBasis_val]
          show ((wB (Sum.inr (Sum.inl (Sum.inl (Sum.inr j)))) : ↥W) : P × Q).2 = _
          rw [hwB]
          show ((H'.wBasis (Sum.inl (Sum.inl (Sum.inr j))) : ↥W') : P × Q).2 = _
          rw [H'.a9_snd j, hqSemantic_tail_old]
        · rw [hwBasis_val]
          show ((wB (Sum.inl i) : ↥W) : P × Q).2 = _
          rw [hwB]
          show (gv i).2 = _
          rw [hqSemantic_tail_new]
      a11_snd := by
        intro o
        rw [hwBasis_val]
        show ((wB (Sum.inr (Sum.inr o)) : ↥W) : P × Q).2 = _
        rw [hwB]
        show ((H'.wBasis (Sum.inr o) : ↥W') : P × Q).2 = _
        rw [H'.a11_snd o, hqSemantic_omega2]
      a10_fst := by
        intro ω
        rw [hwBasis_val]
        show ((wB (Sum.inr (Sum.inl (Sum.inr ω))) : ↥W) : P × Q).1 = _
        rw [hwB]
        show ((H'.wBasis (Sum.inl (Sum.inr ω)) : ↥W') : P × Q).1 = _
        rw [H'.a10_fst ω]
        rcases ω with o | o
        · exact (hpSemantic_omega1 o).symm
        · exact (hpSemantic_omega2 o).symm
      a11_fst := by
        intro o
        rw [hwBasis_val]
        show ((wB (Sum.inr (Sum.inr o)) : ↥W) : P × Q).1 = 0
        rw [hwB]
        exact H'.a11_fst o
      hWP_le := by
        change W.map (LinearMap.fst K P Q) ≤ activePSpanNew
        rw [hWPsup]
        apply sup_le
        · refine le_trans ?_ hLaterToActive
          rw [Submodule.span_le]
          rintro _ ⟨i, rfl⟩
          exact hLaterPSpan (hgvfstLater i)
        · refine le_trans H'.hWP_le (Submodule.span_mono ?_)
          rintro _ ⟨s, rfl⟩
          rcases s with ((d1 | j) | o1) | o2
          · exact isEmptyElim d1
          · refine ⟨Sum.inl (Sum.inl (Sum.inr (Sum.inl j))), ?_⟩
            simpa only [Sum.elim_inl, Sum.elim_inr] using
              hpSemantic_tail_old j
          · refine ⟨Sum.inl (Sum.inr o1), ?_⟩
            simpa only [Sum.elim_inl, Sum.elim_inr] using
              hpSemantic_omega1 o1
          · refine ⟨Sum.inr o2, ?_⟩
            simpa only [Sum.elim_inl, Sum.elim_inr] using
              hpSemantic_omega2 o2
      a9_fst_mem_tailOmega := by
        intro j
        rcases j with j | i
        · rw [hwBasis_val]
          show ((wB (Sum.inr (Sum.inl (Sum.inl (Sum.inr j)))) : ↥W) : P × Q).1 ∈ _
          rw [hwB]
          exact hLaterPSpan (H'.a9_fst_mem_tailOmega j)
        · rw [hwBasis_val]
          show ((wB (Sum.inl i) : ↥W) : P × Q).1 ∈ _
          rw [hwB]
          exact hLaterPSpan (hgvfstLater i) }
  have hW'le : W' ≤ W := by
    rw [← hjoinW']
    exact le_sup_right
  have hsemanticResult : terminalQSemantic Hsemantic := by
    constructor
    · intro o
      change qBasisSemantic (partition.symm (Sum.inl (Sum.inr o))) ∈
        W.map (LinearMap.snd K P Q)
      rw [hqSemantic_omega1]
      exact Submodule.map_mono hW'le (hsemantic.1 o)
    · intro i
      change ((wBasis (Sum.inl (Sum.inr i)) : ↥W) : P × Q).2 ∈
        Submodule.span K (Set.range (fun o : omega1 =>
          qBasisSemantic (partition.symm (Sum.inl (Sum.inr o)))))
      have hphysical :
          ((wBasis (Sum.inl (Sum.inr i)) : ↥W) : P × Q).2 =
            ((H'.wBasis (Sum.inl (Sum.inr i)) : ↥W') : P × Q).2 := by
        rw [hwBasis_val]
        show ((wB (Sum.inr (Sum.inl (Sum.inr i))) : ↥W) : P × Q).2 = _
        rw [hwB]
        rfl
      rw [hphysical]
      have hspan :
          Submodule.span K (Set.range (fun o : omega1 =>
            qBasisSemantic (partition.symm (Sum.inl (Sum.inr o))))) =
            omega1QSpan H' := by
        congr 2
        funext o
        exact hqSemantic_omega1 o
      rw [hspan]
      exact hsemantic.2 i
  have hbasisResult : Hsemantic.qBasis = Hsemantic.pBasis.map e := by
    ext i
    simp [Hsemantic, pBasisSemantic]
  have hcoverageResult : laterPCoversQProjection e Hsemantic := by
    intro p hp
    have hpullbackFresh : ∀ q, q ∈ Submodule.span K (Set.range gvs) →
        e.symm q ∈ laterPSpan Hsemantic := by
      intro q hq
      induction hq using Submodule.span_induction with
      | mem _ hmem =>
        rcases hmem with ⟨i, rfl⟩
        unfold laterPSpan
        apply Submodule.subset_span
        refine ⟨Sum.inl (Sum.inr i), ?_⟩
        simp only [Sum.elim_inl]
        exact hpSemantic_tail_new i
      | zero => simp
      | add x y _ _ hx hy =>
        simpa using Submodule.add_mem _ hx hy
      | smul c x _ hx =>
        simpa using Submodule.smul_mem _ c hx
    rw [hWQsup] at hp
    rw [Submodule.mem_sup] at hp
    rcases hp with ⟨qFresh, hqFresh, qResidual, hqResidual, hsum⟩
    have hfreshPullback := hpullbackFresh qFresh hqFresh
    have hresidualPullback : e.symm qResidual ∈ laterPSpan Hsemantic := by
      apply hLaterPSpan
      apply hcoverage
      simpa using hqResidual
    have hpEq : p = e.symm qFresh + e.symm qResidual := by
      apply e.injective
      simpa using hsum.symm
    rw [hpEq]
    exact add_mem hfreshPullback hresidualPullback
  exact ⟨Hsemantic, hNoDelta1, hsemanticResult, hbasisResult,
    hcoverageResult⟩

end LemmaA3FinePartition
end FinePartition
end Grassmann.Pseudorandom
