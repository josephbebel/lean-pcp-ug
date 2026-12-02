import PCP.Dinur.GameMembership.Finite
import Games.LabelCover.ThreeSATReduction
import UniqueGames.DKKMS.GameEncoding

/-! The bundled Label Cover game associated with a typed 3SAT instance. -/

namespace PCP.EncodedLabelCoverGame

open Games

/-- Boolean labels use `false ↦ 0` and `true ↦ 1`. -/
def boolFin2Equiv : Bool ≃ Fin 2 where
  toFun b := if b then 1 else 0
  invFun i := i.val = 1
  left_inv := by
    intro b
    cases b <;> rfl
  right_inv := by
    intro i
    apply Fin.ext
    fin_cases i <;> rfl

/-- Pairs of Boolean labels as `Fin 4`, via `(y, z) ↦ 2*y + z` (first bit most significant). -/
def boolPairFin4Equiv : Bool × Bool ≃ Fin 4 :=
  (Equiv.prodCongr boolFin2Equiv boolFin2Equiv).trans finProdFinEquiv

/-- Ordered clause labels use `4*x + 2*y + z`. -/
def boolTripleFin8Equiv : Bool × Bool × Bool ≃ Fin 8 :=
  (Equiv.prodCongr boolFin2Equiv boolPairFin4Equiv).trans finProdFinEquiv

/-- The flat constraint-table address of vertex pair `(v, j)` and labels `(b, (x, y, z))` is
`16 * (v * c + j) + 8*b + 4*x + 2*y + z`. -/
theorem constraintTableIndex_value {n c : ℕ}
    (v : Fin n) (j : Fin c) (b x y z : Bool) :
    (finProdFinEquiv
      (finProdFinEquiv (v, j),
        finProdFinEquiv (boolFin2Equiv b, boolTripleFin8Equiv (x, y, z)))).val =
      16 * (v.val * c + j.val) +
        8 * (if b then 1 else 0) + 4 * (if x then 1 else 0) +
          2 * (if y then 1 else 0) + (if z then 1 else 0) := by
  cases b <;> cases x <;> cases y <;> cases z <;>
    simp [boolFin2Equiv, boolPairFin4Equiv, boolTripleFin8Equiv,
      finProdFinEquiv] <;> ring

/-- The Label-Cover constraints of `Games.ThreeSATReduction` after relabeling both alphabets
by their explicit finite codecs. The predicate is retained on every vertex pair,
including nonedges, as required by the bundled-game table format. -/
noncomputable def relabelledLabelCover (ψ : Games.ThreeSAT)
    (hφ : ψ.clauses.length > 0) (hv : ψ.numVars > 0) :
    LabelCover (Fin ψ.numVars) (Fin ψ.clauses.length) (Fin 2) (Fin 8) :=
  { edges := Games.ThreeSATReduction.edges ψ
    constraint := fun e => Finset.univ.filter fun q =>
      (boolFin2Equiv.symm q.1, boolTripleFin8Equiv.symm q.2) ∈
        Games.ThreeSATReduction.edgeConstraint ψ e.1 e.2
    edges_nonempty := Games.ThreeSATReduction.edges_nonempty ψ hφ hv }

/-- The 3SAT-to-Label-Cover game of `ψ` as a `BundledGame`: `ψ.numVars` variable vertices with
two labels on the left, `ψ.clauses.length` clause vertices with eight labels on the right. -/
noncomputable def bundledThreeSATGame (ψ : Games.ThreeSAT)
    (hφ : ψ.clauses.length > 0) (hv : ψ.numVars > 0) : UniqueGames.DKKMS.BundledGame :=
  { nA := ψ.numVars
    nB := ψ.clauses.length
    sA := 2
    sB := 8
    game := relabelledLabelCover ψ hφ hv }

/-- The addressed bundled constraint bit is exactly the membership bit of the
3SAT-to-Label-Cover constraint table. -/
theorem bundled_constraintBit_cell (ψ : Games.ThreeSAT)
    (hφ : ψ.clauses.length > 0) (hv : ψ.numVars > 0)
    (v : Fin ψ.numVars) (j : Fin ψ.clauses.length) (b x y z : Bool) :
    let q := finProdFinEquiv (v, j)
    let labels := finProdFinEquiv
      (boolFin2Equiv b, boolTripleFin8Equiv (x, y, z))
    UniqueGames.DKKMS.bitAt (bundledThreeSATGame ψ hφ hv).constraintBits
      (finProdFinEquiv (q, labels)) =
      decide ((b, (x, y, z)) ∈ Games.ThreeSATReduction.edgeConstraint ψ v j) := by
  dsimp only
  let q : Fin (ψ.numVars * ψ.clauses.length) := finProdFinEquiv (v, j)
  let labels : Fin (2 * 8) :=
    finProdFinEquiv (boolFin2Equiv b, boolTripleFin8Equiv (x, y, z))
  let i : Fin (ψ.numVars * ψ.clauses.length * (2 * 8)) :=
    finProdFinEquiv (q, labels)
  have hq : finProdFinEquiv.symm q = (v, j) :=
    finProdFinEquiv.symm_apply_apply _
  have hlabels : finProdFinEquiv.symm labels =
      (boolFin2Equiv b, boolTripleFin8Equiv (x, y, z)) :=
    finProdFinEquiv.symm_apply_apply _
  have hi : finProdFinEquiv.symm i = (q, labels) :=
    finProdFinEquiv.symm_apply_apply _
  change UniqueGames.DKKMS.bitAt (bundledThreeSATGame ψ hφ hv).constraintBits (i : ℕ) = _
  unfold bundledThreeSATGame
  simp only [UniqueGames.DKKMS.BundledGame.constraintBits, UniqueGames.DKKMS.bitAt_ofFn]
  rw [hi]
  rw [hq, hlabels]
  simp [relabelledLabelCover, Finset.mem_filter, Equiv.symm_apply_apply]

/-- Relabeling preserves whether the finite Label-Cover instance is
satisfiable. -/
theorem relabelled_sat_iff (ψ : Games.ThreeSAT)
    (hφ : ψ.clauses.length > 0) (hv : ψ.numVars > 0) :
    (relabelledLabelCover ψ hφ hv).IsSatisfiable ↔
      (Games.ThreeSATReduction.labelCoverOfThreeSAT ψ hφ hv).IsSatisfiable := by
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨⟨(fun v => boolFin2Equiv.symm (c.labelA v)),
      (fun j => boolTripleFin8Equiv.symm (c.labelB j))⟩, ?_⟩
    intro e he
    have h := hc e he
    change (c.labelA e.1, c.labelB e.2) ∈
      (relabelledLabelCover ψ hφ hv).constraint e at h
    simp only [relabelledLabelCover, Finset.mem_filter, Finset.mem_univ, true_and] at h
    exact h
  · rintro ⟨c, hc⟩
    refine ⟨⟨(fun v => boolFin2Equiv (c.labelA v)),
      (fun j => boolTripleFin8Equiv (c.labelB j))⟩, ?_⟩
    intro e he
    have h := hc e he
    change (c.labelA e.1, c.labelB e.2) ∈
      (Games.ThreeSATReduction.labelCoverOfThreeSAT ψ hφ hv).constraint e at h
    simp only [Games.ThreeSATReduction.labelCoverOfThreeSAT] at h
    change (boolFin2Equiv (c.labelA e.1),
      boolTripleFin8Equiv (c.labelB e.2)) ∈
        (relabelledLabelCover ψ hφ hv).constraint e
    simp [relabelledLabelCover, h]

/-- The bundled 3SAT-to-Label-Cover game is satisfiable exactly when the input 3SAT instance
is satisfiable. -/
theorem bundledThreeSATGame_sat_iff (ψ : Games.ThreeSAT)
    (hφ : ψ.clauses.length > 0) (hv : ψ.numVars > 0) :
    (bundledThreeSATGame ψ hφ hv).game.IsSatisfiable ↔
      Games.ThreeSAT.IsSatisfiable ψ := by
  change (relabelledLabelCover ψ hφ hv).IsSatisfiable ↔ _
  rw [relabelled_sat_iff]
  exact (Games.ThreeSATReduction.sat_iff_labelCover_sat ψ hφ hv).symm

/-- The bundled 3SAT-to-Label-Cover game has value one (`Yes 1`) exactly when the 3SAT
instance is satisfiable. -/
theorem bundledThreeSATGame_yes_one_iff (ψ : Games.ThreeSAT)
    (hφ : ψ.clauses.length > 0) (hv : ψ.numVars > 0) :
    (bundledThreeSATGame ψ hφ hv).Yes 1 ↔
      Games.ThreeSAT.IsSatisfiable ψ := by
  rw [PCP.Dinur.bundledGame_yes_one_iff_satisfiable]
  exact bundledThreeSATGame_sat_iff ψ hφ hv

end PCP.EncodedLabelCoverGame
