import Grassmann.Pseudorandom.Eq30.Psi.Cauchy

/-!
# Term2 physical-static split in equation (30)

The final Term2 rearrangement separates the physical variables retained by
M2 from those averaged in the M4 first factor.  The three-wise removed-row
block is split by its semantic omitted-row label: blocks `0`, `2`, and `3`
remain with M2, while block `1`, the block omitted from M2, moves to M4.
The P-copy Omega variables move with that omitted block and `Gamma`, while the
Q-copy remains with the M2 outer block.
-/

noncomputable section

namespace Grassmann.Pseudorandom

open Boolean

universe v

/-- The semantic H3 coordinates present in M2: the blocks omitted from M1,
M3, and M4. -/
abbrev MainTheorem.Eq30.TermTwoPresentH3Index
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A) :=
  Fin data.HN.carriers.n0 ⊕
    (Fin data.HN.carriers.n2 ⊕ Fin data.HN.carriers.n3)

noncomputable instance MainTheorem.Eq30.instDecidableEqTermTwoPresentH3Index
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A) :
    DecidableEq (MainTheorem.Eq30.TermTwoPresentH3Index data) :=
  Classical.decEq _

/-- The semantic H3 block omitted from M2 and therefore retained by M4. -/
abbrev MainTheorem.Eq30.TermTwoOmittedH3Index
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A) :=
  Fin data.HN.carriers.n1

/-- Physical static coordinates retained by the M2 side of Term2. -/
abbrev MainTheorem.Eq30.TermTwoOuterStaticIndex
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A) :=
  ((((Fin data.HN.carriers.g ⊕ MainTheorem.Eq30.TermTwoPresentH3Index data) ⊕
      Fin data.HN.carriers.v) ⊕ Fin data.HN.carriers.w) ⊕
    (Fin data.HN.carriers.omega1 ⊕ Fin data.HN.carriers.omega2))

/-- Physical static coordinates averaged in the M4 first factor before the
`Psi7b` and Delta-tail batches are appended. -/
abbrev MainTheorem.Eq30.TermTwoM4StaticIndex
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A) :=
  (MainTheorem.Eq30.TermTwoOmittedH3Index data ⊕
      Fin data.HN.carriers.gamma) ⊕
    (Fin data.HN.carriers.omega1 ⊕ Fin data.HN.carriers.omega2)

/-- Canonically expose the four semantic omitted-row blocks inside the flat
H3 carrier. -/
def MainTheorem.Eq30.termTwoH3BlockEquiv
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A) :
    Fin data.HN.carriers.rRows ≃
      ThreeWiseRemovedIndex data.HN.carriers.n0
        data.HN.carriers.n1 data.HN.carriers.n2 data.HN.carriers.n3 :=
  (finCongr (by
    dsimp [NormalForm.Blocks.rRows]
    omega)).trans
    (finSumFinEquiv.symm.trans
      (Equiv.sumCongr (Equiv.refl _)
        (finSumFinEquiv.symm.trans
          (Equiv.sumCongr (Equiv.refl _) finSumFinEquiv.symm))))

/-- Split the semantic H3 index into the blocks present in M2 and the one
block omitted from M2. -/
def MainTheorem.Eq30.termTwoSemanticH3Split
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A) :
    ThreeWiseRemovedIndex data.HN.carriers.n0
        data.HN.carriers.n1 data.HN.carriers.n2 data.HN.carriers.n3 ≃
      MainTheorem.Eq30.TermTwoPresentH3Index data ⊕
        MainTheorem.Eq30.TermTwoOmittedH3Index data where
  toFun
    | Sum.inl first => Sum.inl (Sum.inl first)
    | Sum.inr (Sum.inl second) => Sum.inr second
    | Sum.inr (Sum.inr (Sum.inl third)) => Sum.inl (Sum.inr (Sum.inl third))
    | Sum.inr (Sum.inr (Sum.inr fourth)) => Sum.inl (Sum.inr (Sum.inr fourth))
  invFun
    | Sum.inl (Sum.inl first) => Sum.inl first
    | Sum.inl (Sum.inr (Sum.inl third)) => Sum.inr (Sum.inr (Sum.inl third))
    | Sum.inl (Sum.inr (Sum.inr fourth)) => Sum.inr (Sum.inr (Sum.inr fourth))
    | Sum.inr second => Sum.inr (Sum.inl second)
  left_inv index := by
    rcases index with first | second | third | fourth <;> rfl
  right_inv index := by
    rcases index with (first | third | fourth) | second <;> rfl

/-- Split the three-wise removed rows into the semantic M2-present blocks and
the actual block omitted from M2. -/
def MainTheorem.Eq30.termTwoSemanticRemovedRowEquiv
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A) :
    Fin data.HN.carriers.rRows ≃
      MainTheorem.Eq30.TermTwoPresentH3Index data ⊕
        MainTheorem.Eq30.TermTwoOmittedH3Index data :=
  (MainTheorem.Eq30.termTwoH3BlockEquiv data).trans
    (MainTheorem.Eq30.termTwoSemanticH3Split data)

/-- Reorder the physical static core into the Term2 outer and M4-inner
coordinates. -/
def MainTheorem.Eq30.termTwoStaticCoreEquiv
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A) :
    CleanKStaticCoreIndex data.HN.carriers.g data.HN.carriers.rRows
        data.HN.carriers.v data.HN.carriers.gamma data.HN.carriers.w ≃
      (((Fin data.HN.carriers.g ⊕
          MainTheorem.Eq30.TermTwoPresentH3Index data) ⊕
          Fin data.HN.carriers.v) ⊕ Fin data.HN.carriers.w) ⊕
        (MainTheorem.Eq30.TermTwoOmittedH3Index data ⊕
          Fin data.HN.carriers.gamma) where
  toFun
    | Sum.inl (Sum.inl (Sum.inl (Sum.inl g))) =>
        Sum.inl (Sum.inl (Sum.inl (Sum.inl g)))
    | Sum.inl (Sum.inl (Sum.inl (Sum.inr r))) =>
        match MainTheorem.Eq30.termTwoSemanticRemovedRowEquiv data r with
        | Sum.inl present => Sum.inl (Sum.inl (Sum.inl (Sum.inr present)))
        | Sum.inr omitted => Sum.inr (Sum.inl omitted)
    | Sum.inl (Sum.inl (Sum.inr v)) =>
        Sum.inl (Sum.inl (Sum.inr v))
    | Sum.inl (Sum.inr gamma) => Sum.inr (Sum.inr gamma)
    | Sum.inr w => Sum.inl (Sum.inr w)
  invFun
    | Sum.inl (Sum.inl (Sum.inl (Sum.inl g))) =>
        Sum.inl (Sum.inl (Sum.inl (Sum.inl g)))
    | Sum.inl (Sum.inl (Sum.inl (Sum.inr present))) =>
        Sum.inl (Sum.inl (Sum.inl (Sum.inr
          ((MainTheorem.Eq30.termTwoSemanticRemovedRowEquiv data).symm (Sum.inl present)))))
    | Sum.inl (Sum.inl (Sum.inr v)) =>
        Sum.inl (Sum.inl (Sum.inr v))
    | Sum.inl (Sum.inr w) => Sum.inr w
    | Sum.inr (Sum.inl omitted) =>
        Sum.inl (Sum.inl (Sum.inl (Sum.inr
          ((MainTheorem.Eq30.termTwoSemanticRemovedRowEquiv data).symm (Sum.inr omitted)))))
    | Sum.inr (Sum.inr gamma) => Sum.inl (Sum.inr gamma)
  left_inv x := by
    rcases x with ((((g | r) | v) | gamma) | w)
    · rfl
    · generalize hr : MainTheorem.Eq30.termTwoSemanticRemovedRowEquiv data r = split
      rcases split with present | omitted
      · simp only [hr]
        congr 4
        rw [← hr, Equiv.symm_apply_apply]
      · simp only [hr]
        congr 4
        rw [← hr, Equiv.symm_apply_apply]
    · rfl
    · rfl
    · rfl
  right_inv x := by
    rcases x with (((g | present) | v) | w) | (omitted | gamma)
    · rfl
    · simp only
      rw [Equiv.apply_symm_apply]
    · rfl
    · rfl
    · simp only
      rw [Equiv.apply_symm_apply]
    · rfl

-- TODO(orphan-sweep): `termTwoStaticCountEquiv`, `termTwoStaticOuterEquiv`, and
-- `avg_termTwoStaticOuter_eq_avg_avg` were retired here.  They assumed
-- `StaticOuter data V`'s gamma slot has size
-- `FinePartition.A11.FinalPureLeftBasis.finalGammaCount A source.finePartition`
-- (via `data.countsMatch.gamma_eq`), matching it to
-- `CleanKStaticCoreIndex`'s gamma parameter with a plain `finCongr`.  The
-- live `StaticOuter` actually carries `FinePartition.FourthRowRank.fourthGamma A`
-- there, and `finalGammaCount = fourthGamma + <remainder>`
-- (see `MainTheorem/Eq30/FinalFourthGammaBarSquare.lean:272`) is an additive
-- decomposition, not a bare equality, so the `finCongr` does not typecheck.
-- Repairing this needs a real bridging `Equiv` for that decomposition, which
-- is unproved here; this module and its only consumer
-- (`MainTheorem/Eq30/FourthSecondShear.lean`) are both unreferenced by
-- `Paper.Root`/`Grassmann.Pseudorandom.All`, so the gap is not on the paper's
-- proof path.

end Grassmann.Pseudorandom
