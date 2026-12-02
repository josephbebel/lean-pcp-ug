import Grassmann.Pseudorandom.Eq30.StaticBatch.Basic

/-!
# The three-way split of the outer variables in Lemma 7.2

The proof of Lemma 7.2 of Khot–Minzer–Safra, *Pseudorandom sets in Grassmann graph have
near-perfect expansion* (ECCC TR18-006), bounds `Term₁` of equation (30), which pairs `M₁` with
`M₃`. It separates the *static* coordinates (those held fixed while the live `K` variables are
Fourier-expanded) outside the two conditional square masses into three blocks:

* `(g, r(3), u_Γ)`, common to M₁ and M₃;
* `(r(1) \ r(3), v, p_Ω)`, averaged only in M₁;
* `(w, q_Ω)`, averaged only in M₃.

Here `r(s)` are the §5.1 rows common to exactly three matrices that lie in `M_s`, `u_Γ` are the
pivots of the family `A₁₂`, and `p_Ω`, `q_Ω` are the `P` and `Q` copies of the `Ω₁ ∪ Ω₂`
coordinates (the two copies produced by Cauchy–Schwarz).

This file gives the corresponding finite reindexing (`termOneStaticOuterEquiv`) and the Fubini
identity in that order (`avg_termOneStaticOuter_eq_common_first_third`).
-/

noncomputable section

namespace Grassmann.Pseudorandom

open Boolean

universe v

/-- The coordinates `(g, r(3), u_Γ)` shared by the M₁ and M₃ conditional square masses. -/
abbrev MainTheorem.Eq30.TermOneCommonOuterIndex
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A) :=
  (Fin data.HN.carriers.g ⊕
      Fin (data.HN.carriers.rRows - data.HN.carriers.r13)) ⊕
    Fin data.HN.carriers.gamma

/-- The outer coordinates `(r(1) ∖ r(3), v, Ω₁, Ω₂)` averaged only in the M₁ factor. -/
abbrev MainTheorem.Eq30.TermOneFirstPrivateIndex
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A) :=
  (Fin data.HN.carriers.r13 ⊕ Fin data.HN.carriers.v) ⊕
    (Fin data.HN.carriers.omega1 ⊕ Fin data.HN.carriers.omega2)

/-- The outer coordinates `(w, Ω₁, Ω₂)` averaged only in the M₃ factor. -/
abbrev MainTheorem.Eq30.TermOneThirdPrivateIndex
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A) :=
  Fin data.HN.carriers.w ⊕
    (Fin data.HN.carriers.omega1 ⊕ Fin data.HN.carriers.omega2)

/-- Split the index type of the §5.1 removed rows `r` (the rows common to exactly three of the
matrices) into `r(3)` and `r(1) \ r(3)`. -/
def MainTheorem.Eq30.termOneRemovedRowEquiv
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A) :
    Fin data.HN.carriers.rRows ≃
      Fin (data.HN.carriers.rRows - data.HN.carriers.r13) ⊕
        Fin data.HN.carriers.r13 := by
  let n01 := data.HN.carriers.n0 + data.HN.carriers.n1
  let split :
      Fin data.HN.carriers.rRows ≃
        Fin n01 ⊕
          (Fin data.HN.carriers.n2 ⊕ Fin data.HN.carriers.n3) :=
    (finCongr (by
      dsimp [NormalForm.Blocks.rRows, n01]
      omega)).trans
      (finSumFinEquiv.symm.trans
        (Equiv.sumCongr (Equiv.refl _) finSumFinEquiv.symm))
  let reorder :
      (Fin n01 ⊕
          (Fin data.HN.carriers.n2 ⊕ Fin data.HN.carriers.n3)) ≃
        ((Fin n01 ⊕ Fin data.HN.carriers.n3) ⊕
          Fin data.HN.carriers.n2) := {
    toFun
      | Sum.inl first => Sum.inl (Sum.inl first)
      | Sum.inr (Sum.inl middle) => Sum.inr middle
      | Sum.inr (Sum.inr third) => Sum.inl (Sum.inr third)
    invFun
      | Sum.inl (Sum.inl first) => Sum.inl first
      | Sum.inl (Sum.inr third) => Sum.inr (Sum.inr third)
      | Sum.inr middle => Sum.inr (Sum.inl middle)
    left_inv := by
      intro x
      rcases x with x | x | x <;> rfl
    right_inv := by
      intro x
      rcases x with (x | x) | x <;> rfl }
  have hcommon :
      n01 + data.HN.carriers.n3 =
        data.HN.carriers.rRows - data.HN.carriers.r13 := by
    rw [data.HN.carriers.r13_eq_n2]
    dsimp [NormalForm.Blocks.rRows, n01]
    omega
  have hprivate :
      data.HN.carriers.n2 = data.HN.carriers.r13 :=
    data.HN.carriers.r13_eq_n2.symm
  exact split |>.trans reorder |>.trans
    (Equiv.sumCongr finSumFinEquiv (Equiv.refl _)) |>.trans
    (Equiv.sumCongr (finCongr hcommon) (finCongr hprivate))

/-- The removed-row split sends the middle block `n2 = r(1) \ r(3)`
to the M₁-private summand. -/
theorem MainTheorem.Eq30.termOneRemovedRowEquiv_n2
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A)
    (i : Fin data.HN.carriers.n2) :
    MainTheorem.Eq30.termOneRemovedRowEquiv data
        ⟨data.HN.carriers.n0 + data.HN.carriers.n1 + i,
          by
            dsimp [NormalForm.Blocks.rRows]
            omega⟩ =
      Sum.inr (Fin.cast data.HN.carriers.r13_eq_n2.symm i) := by
  apply (MainTheorem.Eq30.termOneRemovedRowEquiv data).symm.injective
  rw [Equiv.symm_apply_apply]
  apply Fin.ext
  simp [MainTheorem.Eq30.termOneRemovedRowEquiv, finSumFinEquiv]

/-- Conversely, an M₁-private removed-row coordinate is placed in the
middle `n2` block of the removed rows. -/
theorem MainTheorem.Eq30.termOneRemovedRowEquiv_symm_private
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A)
    (i : Fin data.HN.carriers.r13) :
    (MainTheorem.Eq30.termOneRemovedRowEquiv data).symm (Sum.inr i) =
      ⟨data.HN.carriers.n0 + data.HN.carriers.n1 +
          Fin.cast data.HN.carriers.r13_eq_n2 i,
        by
          have hi : (i : ℕ) < data.HN.carriers.n2 := by
            simpa [data.HN.carriers.r13_eq_n2] using i.isLt
          dsimp [NormalForm.Blocks.rRows]
          omega⟩ := by
  apply (MainTheorem.Eq30.termOneRemovedRowEquiv data).injective
  rw [Equiv.apply_symm_apply]
  rw [MainTheorem.Eq30.termOneRemovedRowEquiv_n2]
  simp

/-- Reorder the static core `(g, r, v, Γ, w)` of the cleaned (`σ`-free) coordinates into common,
M₁-private and M₃-private coordinates. -/
def MainTheorem.Eq30.termOneStaticCoreEquiv
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A) :
    CleanKStaticCoreIndex data.HN.carriers.g data.HN.carriers.rRows
        data.HN.carriers.v data.HN.carriers.gamma data.HN.carriers.w ≃
      ((MainTheorem.Eq30.TermOneCommonOuterIndex data ⊕
          (Fin data.HN.carriers.r13 ⊕ Fin data.HN.carriers.v)) ⊕
        Fin data.HN.carriers.w) where
  toFun
    | Sum.inl (Sum.inl (Sum.inl (Sum.inl g))) =>
        Sum.inl (Sum.inl (Sum.inl (Sum.inl g)))
    | Sum.inl (Sum.inl (Sum.inl (Sum.inr row))) =>
        match MainTheorem.Eq30.termOneRemovedRowEquiv data row with
        | Sum.inl common => Sum.inl (Sum.inl (Sum.inl (Sum.inr common)))
        | Sum.inr first => Sum.inl (Sum.inr (Sum.inl first))
    | Sum.inl (Sum.inl (Sum.inr value)) =>
        Sum.inl (Sum.inr (Sum.inr value))
    | Sum.inl (Sum.inr gamma) =>
        Sum.inl (Sum.inl (Sum.inr gamma))
    | Sum.inr value => Sum.inr value
  invFun
    | Sum.inl (Sum.inl (Sum.inl (Sum.inl g))) =>
        Sum.inl (Sum.inl (Sum.inl (Sum.inl g)))
    | Sum.inl (Sum.inl (Sum.inl (Sum.inr common))) =>
        Sum.inl (Sum.inl (Sum.inl (Sum.inr
          ((MainTheorem.Eq30.termOneRemovedRowEquiv data).symm
            (Sum.inl common)))))
    | Sum.inl (Sum.inl (Sum.inr gamma)) =>
        Sum.inl (Sum.inr gamma)
    | Sum.inl (Sum.inr (Sum.inl first)) =>
        Sum.inl (Sum.inl (Sum.inl (Sum.inr
          ((MainTheorem.Eq30.termOneRemovedRowEquiv data).symm
            (Sum.inr first)))))
    | Sum.inl (Sum.inr (Sum.inr value)) =>
        Sum.inl (Sum.inl (Sum.inr value))
    | Sum.inr value => Sum.inr value
  left_inv x := by
    rcases x with ((((g | row) | value) | gamma) | value)
    · rfl
    · generalize hrow :
        MainTheorem.Eq30.termOneRemovedRowEquiv data row = split
      rcases split with common | first
      · simp only [hrow]
        congr 4
        rw [← hrow, Equiv.symm_apply_apply]
      · simp only [hrow]
        congr 4
        rw [← hrow, Equiv.symm_apply_apply]
    · rfl
    · rfl
    · rfl
  right_inv x := by
    rcases x with (((g | common) | gamma) | (first | value)) | value
    · rfl
    · simp only
      rw [Equiv.apply_symm_apply]
    · rfl
    · simp only
      rw [Equiv.apply_symm_apply]
    · rfl
    · rfl

/-- The equivalence between `FinalStaticOuter` and `CleanKStaticOuterAssignment`, obtained by
identifying the geometric block sizes (after Step 3 of the construction in §5.5) with the
numeric normal-form counts `data.HN.carriers`. -/
def MainTheorem.Eq30.termOneStaticCountEquiv
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A) (V : Type v) :
    MainTheorem.Eq30.FinalStaticOuter data V ≃
      CleanKStaticOuterAssignment V data.HN.carriers.g data.HN.carriers.rRows
        data.HN.carriers.v data.HN.carriers.omega1
        data.HN.carriers.omega2 data.HN.carriers.gamma
        data.HN.carriers.w := by
  let coreIndex :=
    Equiv.sumCongr
      (Equiv.sumCongr
        (Equiv.sumCongr
          (Equiv.sumCongr
            (finCongr data.countsMatch.g_eq.symm)
            (finCongr data.countsMatch.rRows_eq.symm))
          (finCongr data.countsMatch.v_eq.symm))
        (finCongr data.countsMatch.gamma_eq.symm))
      (finCongr data.countsMatch.w_eq.symm)
  let omegaIndex := Equiv.sumCongr
    (finCongr data.countsMatch.omega1_eq.symm)
    (finCongr data.countsMatch.omega2_eq.symm)
  exact Equiv.prodCongr
    (Equiv.prodCongr
      (Equiv.arrowCongr coreIndex (Equiv.refl V))
      (Equiv.arrowCongr omegaIndex (Equiv.refl V)))
    (Equiv.arrowCongr omegaIndex (Equiv.refl V))

/-- The three-way split of the static outer variables into common, M₁-private and M₃-private
blocks, used before Lemma A.5 is applied. -/
def MainTheorem.Eq30.termOneStaticOuterEquiv
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A) (V : Type v) :
    MainTheorem.Eq30.FinalStaticOuter data V ≃
      (((MainTheorem.Eq30.TermOneCommonOuterIndex data → V) ×
          (MainTheorem.Eq30.TermOneFirstPrivateIndex data → V)) ×
        (MainTheorem.Eq30.TermOneThirdPrivateIndex data → V)) := by
  let Common := MainTheorem.Eq30.TermOneCommonOuterIndex data
  let FirstCore := Fin data.HN.carriers.r13 ⊕ Fin data.HN.carriers.v
  let Omega := Fin data.HN.carriers.omega1 ⊕ Fin data.HN.carriers.omega2
  let core :=
    (Equiv.arrowCongr
      (MainTheorem.Eq30.termOneStaticCoreEquiv data) (Equiv.refl V)).trans
      ((Equiv.sumArrowEquivProdArrow _ _ _).trans
        (Equiv.prodCongr (Equiv.sumArrowEquivProdArrow _ _ _)
          (Equiv.refl _)))
  let split :=
    (MainTheorem.Eq30.termOneStaticCountEquiv data V).trans
      (Equiv.prodCongr
        (Equiv.prodCongr core (Equiv.refl (Omega → V)))
        (Equiv.refl (Omega → V)))
  let reorder :
      (((((Common → V) × (FirstCore → V)) ×
          (Fin data.HN.carriers.w → V)) × (Omega → V)) × (Omega → V)) ≃
        ((((Common → V) ×
            ((FirstCore ⊕ Omega) → V)) ×
          ((Fin data.HN.carriers.w ⊕ Omega) → V))) := {
    toFun := fun values =>
      ((values.1.1.1.1,
          (Equiv.sumArrowEquivProdArrow _ _ _).symm
            (values.1.1.1.2, values.1.2)),
        (Equiv.sumArrowEquivProdArrow _ _ _).symm
          (values.1.1.2, values.2))
    invFun := fun values =>
      ((((values.1.1,
          ((Equiv.sumArrowEquivProdArrow _ _ _) values.1.2).1),
        ((Equiv.sumArrowEquivProdArrow _ _ _) values.2).1),
        ((Equiv.sumArrowEquivProdArrow _ _ _) values.1.2).2),
        ((Equiv.sumArrowEquivProdArrow _ _ _) values.2).2)
    left_inv := by
      rintro ⟨⟨⟨⟨common, first⟩, third⟩, pOmega⟩, qOmega⟩
      rfl
    right_inv := by
      rintro ⟨⟨common, first⟩, third⟩
      simp }
  exact split.trans reorder

/-- The index type of the M₁-private outer coordinates: the removed `n2 = r13` rows and `v` lie
in the static core, while the two `Ω` blocks are taken from the `P` copy of the outer assignment. -/
abbrev MainTheorem.Eq30.TermOneFirstPrivateOuterIndex
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A) :=
  CleanKStaticCoreIndex
      (Module.finrank F2
        (NormalForm.Assembly.generatedFactorFourwiseIntersection A))
      (Module.finrank F2
        (NormalForm.Assembly.generatedFactorFirstThreeIntersection A))
      (NormalForm.BlockCounts.coreIntersectionCount A)
      (FinePartition.A11.FinalPureLeftBasis.finalGammaCount
        A data.source.finePartition)
      (NormalForm.BlockCounts.pureRightCount A) ⊕
    (Fin data.source.omega1Count ⊕ Fin data.source.omega2Count)

/-- Embed the paper's M₁-private outer coordinates in the index type of the semantic static
outer assignment. The first clause uses the middle `n2` removed-row
block selected by `termOneRemovedRowEquiv`. -/
def MainTheorem.Eq30.termOneFirstPrivateOuterCoord
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A) :
    MainTheorem.Eq30.TermOneFirstPrivateIndex data →
      MainTheorem.Eq30.TermOneFirstPrivateOuterIndex data
  | Sum.inl (Sum.inl i) =>
      Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr
        (Fin.cast data.countsMatch.rRows_eq
          ((MainTheorem.Eq30.termOneRemovedRowEquiv data).symm
            (Sum.inr i)))))))
  | Sum.inl (Sum.inr i) =>
      Sum.inl (Sum.inl (Sum.inl (Sum.inr
        (Fin.cast data.countsMatch.v_eq i))))
  | Sum.inr (Sum.inl i) =>
      Sum.inr (Sum.inl (Fin.cast data.countsMatch.omega1_eq i))
  | Sum.inr (Sum.inr i) =>
      Sum.inr (Sum.inr (Fin.cast data.countsMatch.omega2_eq i))

/-- Reading the reconstructed semantic outer assignment at an M₁-private
coordinate returns the corresponding value supplied to the
common/M₁-private/M₃-private reindexing. -/
theorem MainTheorem.Eq30.termOneStaticOuterEquiv_symm_firstPrivate_apply
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A) (V : Type v)
    (common : MainTheorem.Eq30.TermOneCommonOuterIndex data → V)
    (first : MainTheorem.Eq30.TermOneFirstPrivateIndex data → V)
    (third : MainTheorem.Eq30.TermOneThirdPrivateIndex data → V)
    (i : MainTheorem.Eq30.TermOneFirstPrivateIndex data) :
    Sum.elim
        ((MainTheorem.Eq30.termOneStaticOuterEquiv data V).symm
          ((common, first), third)).1.1
        ((MainTheorem.Eq30.termOneStaticOuterEquiv data V).symm
          ((common, first), third)).1.2
        (MainTheorem.Eq30.termOneFirstPrivateOuterCoord data i) =
      first i := by
  let e := MainTheorem.Eq30.termOneStaticOuterEquiv data V
  let x := ((common, first), third)
  have h := e.apply_symm_apply x
  have hfirst := congrArg (fun y => y.1.2) h
  have heval := congrFun hfirst i
  dsimp only [e, x] at heval
  rcases i with (i | i) | (i | i) <;>
    simp [MainTheorem.Eq30.termOneStaticOuterEquiv,
      MainTheorem.Eq30.termOneStaticCountEquiv,
      MainTheorem.Eq30.termOneStaticCoreEquiv,
      MainTheorem.Eq30.termOneFirstPrivateOuterCoord] at heval ⊢

/-- Finite Fubini in the common/M₁-private/M₃-private order used in the proof of Lemma 7.2: the
average over static outer assignments equals the iterated average over the common, M₁-private
and M₃-private blocks. -/
theorem MainTheorem.Eq30.avg_termOneStaticOuter_eq_common_first_third
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [Nonempty V]
    (data : Basis26.NormalForm A)
    (F : MainTheorem.Eq30.FinalStaticOuter data V → ℝ) :
    Probability.avg F =
      Probability.avg
        (fun common : MainTheorem.Eq30.TermOneCommonOuterIndex data → V =>
          Probability.avg
            (fun first :
                MainTheorem.Eq30.TermOneFirstPrivateIndex data → V =>
              Probability.avg
                (fun third :
                    MainTheorem.Eq30.TermOneThirdPrivateIndex data → V =>
                  F ((MainTheorem.Eq30.termOneStaticOuterEquiv
                    data V).symm ((common, first), third))))) := by
  let e := MainTheorem.Eq30.termOneStaticOuterEquiv data V
  calc
    Probability.avg F =
        Probability.avg (fun values => F (e.symm values)) := by
      convert avg_comp_equiv e (fun values => F (e.symm values)) using 1
      simp
    _ = Probability.avg
        (fun values :
            (MainTheorem.Eq30.TermOneCommonOuterIndex data → V) ×
              (MainTheorem.Eq30.TermOneFirstPrivateIndex data → V) =>
          Probability.avg
            (fun third :
                MainTheorem.Eq30.TermOneThirdPrivateIndex data → V =>
              F (e.symm (values, third)))) := by
      exact Probability.avg_prod_eq_avg_avg
        (f := fun values third => F (e.symm (values, third)))
    _ = _ := by
      exact Probability.avg_prod_eq_avg_avg
        (f := fun common first =>
          Probability.avg (fun third => F (e.symm ((common, first), third))))

end Grassmann.Pseudorandom
