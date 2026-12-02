import Grassmann.Pseudorandom.Theorem215.Reindexing.SignedDiagonalFourfoldReindex

/-!
# The `K₁` coefficient map and the role splittings of the live coordinates

Coordinate lemmas for Lemmas 7.2 and 7.3 of Khot–Minzer–Safra, *Pseudorandom sets in Grassmann
graph have near-perfect expansion* (ECCC TR18-006). The *live* coordinates are the
`K`-coordinates of the split `(J_s, K_s)` of Section 7, made of the blocks `A, Y, Z` and `P, Q`
(the `a, y, z` variables of the Lemma A.2 blocks and the `p, q, z` variables on `Δ₀'`, `Δ₀''`,
`Δ₁`). The letters `W, Y, Z, B, P, T, Q, N, S, D, X` are the frequency blocks (roles) of
equation (29); a role is *shared* when both factors of the Term read it and *left* when only
the first does.

* `tupleLinearMapAction_eq29ClearedK1Map_eq_targetValues`: the coefficient map
  `eq29ClearedK1Map` reads the seven live coordinates `eq29ClearedK1Target k`.
* `avg_termOneD1LiveRoleEquiv_eq_avg_avg_avg`: an average over live assignments is an iterated
  average over the shared frequencies `(W, Y, D)` of Lemma 7.2, the left frequencies
  `(Q, N, P, T)`, and the remaining live coordinates.
* `termTwoD1LiveRoleEquiv` and its average form: the same splitting for Lemma 7.3, with shared
  block `(W, Z, P, Q)`, left block `(Y, B, T, N)` and the remaining coordinates
  `TermTwoD1LiveRightAssignment`.
-/

noncomputable section

namespace Grassmann.Pseudorandom


open Fourier.NormalForm

universe v

open Boolean
/-- The coefficient map `eq29ClearedK1Map` sends a live assignment `x` to the tuple
`k ↦ x (eq29ClearedK1Target k)`. -/
theorem tupleLinearMapAction_eq29ClearedK1Map_eq_targetValues
    {V : Type v} [AddCommGroup V] [Module F2 V]
    (sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 : ℕ)
    (x : HVertex
      (CleanKVariableIndex sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right
        delta1) V) :
    tupleLinearMapAction
        (eq29ClearedK1Map sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a
          d0Right delta1) x =
      fun k =>
        x (eq29ClearedK1Target (sigma3 := sigma3) (sigma4 := sigma4) k) := by
  classical
  ext k
  simp [tupleLinearMapAction, eq29ClearedK1Map,
    eq29ClearedK1Rows, frequencyCombination]

/-- Reindexing both a tuple and its coefficient vector preserves their linear combination. -/
theorem frequencyCombination_comp_equiv
    {α β : Type*} [Fintype α] [Fintype β]
    {V : Type v} [AddCommMonoid V] [Module F2 V]
    (e : α ≃ β) (x : α → V) (c : α → F2) :
    frequencyCombination x c =
      frequencyCombination (fun b => x (e.symm b)) (fun b => c (e.symm b)) := by
  unfold frequencyCombination
  rw [Fintype.linearCombination_apply, Fintype.linearCombination_apply]
  rw [← Equiv.sum_comp e]
  simp

open Boolean
/--
The average over live assignments `(ayz, pq)` of a function of their image under
`termOneD1LiveRoleEquiv` equals the iterated average over the shared frequencies `(W, Y, D)`, the
left frequencies `(Q, N, P, T)` and the remaining live coordinates. This is the splitting of the
live average used in Lemma 7.2.
-/
theorem avg_termOneD1LiveRoleEquiv_eq_avg_avg_avg
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    [Nonempty V]
    (data : Basis26.NormalForm A)
    (F :
      Eq29.ClearedFrequency.TermOneShared V data.HN.carriers.sigma1
        data.HN.carriers.sigma2 data.HN.carriers.d0Right →
        Eq29.ClearedFrequency.TermOneLeft V data.HN.carriers.psi7a
          data.HN.carriers.delta1 data.HN.carriers.phi5 data.HN.carriers.phi6 →
          TermOneD1LiveRightAssignment data V → ℝ) :
    Probability.avg (fun ayz : termOneD1AYZAssignment data V =>
        Probability.avg (fun pq : termOneD1PQAssignment data V =>
          let roles := termOneD1LiveRoleEquiv data V (ayz, pq)
          F roles.1 roles.2.1 roles.2.2)) =
      Probability.avg
        (fun shared :
            Eq29.ClearedFrequency.TermOneShared V data.HN.carriers.sigma1
              data.HN.carriers.sigma2 data.HN.carriers.d0Right =>
          Probability.avg
            (fun left :
                Eq29.ClearedFrequency.TermOneLeft V data.HN.carriers.psi7a
                  data.HN.carriers.delta1 data.HN.carriers.phi5
                  data.HN.carriers.phi6 =>
              Probability.avg (fun right : TermOneD1LiveRightAssignment data V =>
                F shared left right))) := by
  classical
  let Shared :=
    Eq29.ClearedFrequency.TermOneShared V data.HN.carriers.sigma1
      data.HN.carriers.sigma2 data.HN.carriers.d0Right
  let Left :=
    Eq29.ClearedFrequency.TermOneLeft V data.HN.carriers.psi7a
      data.HN.carriers.delta1 data.HN.carriers.phi5 data.HN.carriers.phi6
  let Right := TermOneD1LiveRightAssignment data V
  let e := termOneD1LiveRoleEquiv data V
  calc
    Probability.avg (fun ayz : termOneD1AYZAssignment data V =>
        Probability.avg (fun pq : termOneD1PQAssignment data V =>
          let roles := e (ayz, pq)
          F roles.1 roles.2.1 roles.2.2))
        =
      Probability.avg
        (fun blocks : termOneD1AYZAssignment data V × termOneD1PQAssignment data V =>
          let roles := e blocks
          F roles.1 roles.2.1 roles.2.2) := by
          exact (Probability.avg_prod_eq_avg_avg
            (f := fun ayz (pq : termOneD1PQAssignment data V) =>
              let roles := e (ayz, pq)
              F roles.1 roles.2.1 roles.2.2)).symm
    _ =
      Probability.avg
        (fun roles : Shared × Left × Right =>
          F roles.1 roles.2.1 roles.2.2) := by
          exact avg_comp_equiv e
            (fun roles : Shared × Left × Right =>
              F roles.1 roles.2.1 roles.2.2)
    _ =
      Probability.avg
        (fun shared : Shared =>
          Probability.avg (fun lr : Left × Right => F shared lr.1 lr.2)) := by
          exact Probability.avg_prod_eq_avg_avg
            (f := fun shared (lr : Left × Right) => F shared lr.1 lr.2)
    _ =
      Probability.avg
        (fun shared : Shared =>
          Probability.avg (fun left : Left => Probability.avg (fun right : Right =>
            F shared left right))) := by
          apply Probability.avg_eq_of_const
          intro shared
          exact Probability.avg_prod_eq_avg_avg
            (f := fun left (right : Right) => F shared left right)

open Fourier.NormalForm in
/--
The live coordinates not read by `M₄` in Lemma 7.3. The `M₄` factor reads the live coordinates
`a₁, a₂, a₃, a₄, y₅, y₆, p₀, p₁` (`aⱼ = a_{Σⱼ}`, `y₅ = y_{Φ₅}`, `y₆ = y_{Φ₆}`,
`p₀ = p_{Δ₀'}`, `p₁ = p_{Δ₁}`), which form the shared block `(W, Z, P, Q)` and the left block
`(Y, B, T, N)`; the fields of this structure are the remaining live coordinates.
-/
structure TermTwoD1LiveRightAssignment
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A) (V : Type v) where
  y1 : Fin data.HN.carriers.sigma1 → V
  z1 : Fin data.HN.carriers.sigma1 → V
  y2 : Fin data.HN.carriers.sigma2 → V
  z3 : Fin data.HN.carriers.sigma3 → V
  z5 : Fin data.HN.carriers.phi5 → V
  q0 : Fin data.HN.carriers.psi7a → V
  z0 : Fin data.HN.carriers.psi7a → V
  p0pp : Fin data.HN.carriers.d0Right → V
  q0pp : Fin data.HN.carriers.d0Right → V
  q1 : Fin data.HN.carriers.delta1 → V
  deriving DecidableEq

open Fourier.NormalForm in
/-- The product of the coordinate types of `TermTwoD1LiveRightAssignment`, in field order. -/
abbrev TermTwoD1LiveRightAssignmentTuple
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A) (V : Type v) :=
  (Fin data.HN.carriers.sigma1 → V) ×
    (Fin data.HN.carriers.sigma1 → V) ×
      (Fin data.HN.carriers.sigma2 → V) ×
        (Fin data.HN.carriers.sigma3 → V) ×
          (Fin data.HN.carriers.phi5 → V) ×
            (Fin data.HN.carriers.psi7a → V) ×
              (Fin data.HN.carriers.psi7a → V) ×
                (Fin data.HN.carriers.d0Right → V) ×
                  (Fin data.HN.carriers.d0Right → V) ×
                    (Fin data.HN.carriers.delta1 → V)

open Fourier.NormalForm in
/-- The equivalence between `TermTwoD1LiveRightAssignment` and the product
`TermTwoD1LiveRightAssignmentTuple`. -/
def termTwoD1LiveRightAssignmentEquivTuple
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A) (V : Type v) :
    TermTwoD1LiveRightAssignment data V ≃
      TermTwoD1LiveRightAssignmentTuple data V where
  toFun right :=
    (right.y1, right.z1, right.y2, right.z3, right.z5,
      right.q0, right.z0, right.p0pp, right.q0pp, right.q1)
  invFun
    | (y1, z1, y2, z3, z5, q0, z0, p0pp, q0pp, q1) =>
        {
          y1 := y1
          z1 := z1
          y2 := y2
          z3 := z3
          z5 := z5
          q0 := q0
          z0 := z0
          p0pp := p0pp
          q0pp := q0pp
          q1 := q1 }
  left_inv right := by
    cases right
    rfl
  right_inv := by
    rintro ⟨y1, z1, y2, z3, z5, q0, z0, p0pp, q0pp, q1⟩
    rfl

open Fourier.NormalForm in
instance instFintypeTermTwoD1LiveRightAssignment
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V]
    (data : Basis26.NormalForm A) :
    Fintype (TermTwoD1LiveRightAssignment data V) :=
  Fintype.ofEquiv (TermTwoD1LiveRightAssignmentTuple data V)
    (termTwoD1LiveRightAssignmentEquivTuple data V).symm

open Fourier.NormalForm in
instance instNonemptyTermTwoD1LiveRightAssignment
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Zero V]
    (data : Basis26.NormalForm A) :
    Nonempty (TermTwoD1LiveRightAssignment data V) :=
  ⟨{
    y1 := 0
    z1 := 0
    y2 := 0
    z3 := 0
    z5 := 0
    q0 := 0
    z0 := 0
    p0pp := 0
    q0pp := 0
    q1 := 0 }⟩

open Fourier.NormalForm in
/--
The splitting of a live assignment `(A, Y, Z)`, `(P, Q)` for Lemma 7.3: into the `M₄` shared
block `(W, Z, P, Q) = (a₁, a₃, y₅, p₀)`, the `M₄` left block `(Y, B, T, N) = (a₂, a₄, y₆, p₁)`,
and the remaining live coordinates. The analogue for Lemma 7.2 is `termOneD1LiveRoleEquiv`.
-/
def termTwoD1LiveRoleEquiv
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A) (V : Type v) :
    termOneD1AYZAssignment data V × termOneD1PQAssignment data V ≃
      Eq29.ClearedFrequency.TermTwoShared V data.HN.carriers.sigma1
        data.HN.carriers.sigma3 data.HN.carriers.phi5 data.HN.carriers.psi7a ×
        Eq29.ClearedFrequency.TermTwoLeft V data.HN.carriers.sigma2
          data.HN.carriers.sigma4 data.HN.carriers.phi6 data.HN.carriers.delta1 ×
          TermTwoD1LiveRightAssignment data V where
  toFun blocks :=
    let ayz := blocks.1
    let pq := blocks.2
    ({ W := ayz.a1, Z := ayz.a3, P := ayz.y5, Q := pq.p0 },
      { Y := ayz.a2, B := ayz.a4, T := ayz.y6, N := pq.p1 },
      {
        y1 := ayz.y1
        z1 := ayz.z1
        y2 := ayz.y2
        z3 := ayz.z3
        z5 := ayz.z5
        q0 := pq.q0
        z0 := pq.z0
        p0pp := pq.p0pp
        q0pp := pq.q0pp
        q1 := pq.q1 })
  invFun roles :=
    let shared := roles.1
    let left := roles.2.1
    let right := roles.2.2
    ({
        a1 := shared.W
        y1 := right.y1
        z1 := right.z1
        a2 := left.Y
        y2 := right.y2
        a3 := shared.Z
        z3 := right.z3
        a4 := left.B
        y5 := shared.P
        z5 := right.z5
        y6 := left.T },
      {
        p0 := shared.Q
        q0 := right.q0
        z0 := right.z0
        p0pp := right.p0pp
        q0pp := right.q0pp
        p1 := left.N
        q1 := right.q1 })
  left_inv blocks := by
    cases blocks with
    | mk ayz pq =>
      cases ayz
      cases pq
      rfl
  right_inv roles := by
    rcases roles with ⟨shared, left, right⟩
    cases shared
    cases left
    cases right
    rfl

open Boolean
/-- The average over live assignments of a function of their image under
`termTwoD1LiveRoleEquiv` is the iterated average over the shared block, the left block and the
remaining live coordinates. -/
theorem avg_termTwoD1LiveRoleEquiv_eq_avg_avg_avg
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    [Nonempty V]
    (data : Basis26.NormalForm A)
    (F :
      Eq29.ClearedFrequency.TermTwoShared V data.HN.carriers.sigma1
        data.HN.carriers.sigma3 data.HN.carriers.phi5 data.HN.carriers.psi7a →
        Eq29.ClearedFrequency.TermTwoLeft V data.HN.carriers.sigma2
          data.HN.carriers.sigma4 data.HN.carriers.phi6 data.HN.carriers.delta1 →
          TermTwoD1LiveRightAssignment data V → ℝ) :
    Probability.avg (fun ayz : termOneD1AYZAssignment data V =>
        Probability.avg (fun pq : termOneD1PQAssignment data V =>
          let roles := termTwoD1LiveRoleEquiv data V (ayz, pq)
          F roles.1 roles.2.1 roles.2.2)) =
      Probability.avg
        (fun shared :
            Eq29.ClearedFrequency.TermTwoShared V data.HN.carriers.sigma1
              data.HN.carriers.sigma3 data.HN.carriers.phi5
              data.HN.carriers.psi7a =>
          Probability.avg
            (fun left :
                Eq29.ClearedFrequency.TermTwoLeft V data.HN.carriers.sigma2
                  data.HN.carriers.sigma4 data.HN.carriers.phi6
                  data.HN.carriers.delta1 =>
              Probability.avg (fun right : TermTwoD1LiveRightAssignment data V =>
                F shared left right))) := by
  classical
  let Shared :=
    Eq29.ClearedFrequency.TermTwoShared V data.HN.carriers.sigma1
      data.HN.carriers.sigma3 data.HN.carriers.phi5 data.HN.carriers.psi7a
  let Left :=
    Eq29.ClearedFrequency.TermTwoLeft V data.HN.carriers.sigma2
      data.HN.carriers.sigma4 data.HN.carriers.phi6 data.HN.carriers.delta1
  let Right := TermTwoD1LiveRightAssignment data V
  let e := termTwoD1LiveRoleEquiv data V
  calc
    Probability.avg (fun ayz : termOneD1AYZAssignment data V =>
        Probability.avg (fun pq : termOneD1PQAssignment data V =>
          let roles := e (ayz, pq)
          F roles.1 roles.2.1 roles.2.2))
        =
      Probability.avg
        (fun blocks : termOneD1AYZAssignment data V × termOneD1PQAssignment data V =>
          let roles := e blocks
          F roles.1 roles.2.1 roles.2.2) := by
          exact (Probability.avg_prod_eq_avg_avg
            (f := fun ayz (pq : termOneD1PQAssignment data V) =>
              let roles := e (ayz, pq)
              F roles.1 roles.2.1 roles.2.2)).symm
    _ =
      Probability.avg
        (fun roles : Shared × Left × Right =>
          F roles.1 roles.2.1 roles.2.2) := by
          exact avg_comp_equiv e
            (fun roles : Shared × Left × Right =>
              F roles.1 roles.2.1 roles.2.2)
    _ =
      Probability.avg
        (fun shared : Shared =>
          Probability.avg (fun lr : Left × Right => F shared lr.1 lr.2)) := by
          exact Probability.avg_prod_eq_avg_avg
            (f := fun shared (lr : Left × Right) => F shared lr.1 lr.2)
    _ =
      Probability.avg
        (fun shared : Shared =>
          Probability.avg (fun left : Left => Probability.avg (fun right : Right =>
            F shared left right))) := by
          apply Probability.avg_eq_of_const
          intro shared
          exact Probability.avg_prod_eq_avg_avg
            (f := fun left (right : Right) => F shared left right)

open Fourier.NormalForm in
/-- The equivalence between assignments to the live coordinates and pairs of `A, Y, Z` and
`P, Q` block assignments. -/
@[irreducible]
def termOneD1LiveBlockEquiv
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A) (V : Type v) :
    HVertex (termOneD1LiveIndex data) V ≃
      termOneD1AYZAssignment data V × termOneD1PQAssignment data V :=
  cleanKVariableAssignmentEquiv V data.HN.carriers.sigma1 data.HN.carriers.sigma2
    data.HN.carriers.sigma3 data.HN.carriers.sigma4 data.HN.carriers.phi5
    data.HN.carriers.phi6 data.HN.carriers.psi7a data.HN.carriers.d0Right
    data.HN.carriers.delta1

open Boolean
/-- The live assignment with Lemma 7.2 shared block `shared`, left block `left` and remaining
live coordinates `right`. -/
def termOneD1EffectiveLiveAssignment
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A)
    (V : Type v) [AddCommGroup V] [Module F2 V]
    (shared :
      Eq29.ClearedFrequency.TermOneShared V data.HN.carriers.sigma1
        data.HN.carriers.sigma2 data.HN.carriers.d0Right)
    (left :
      Eq29.ClearedFrequency.TermOneLeft V data.HN.carriers.psi7a
        data.HN.carriers.delta1 data.HN.carriers.phi5 data.HN.carriers.phi6)
    (right : TermOneD1LiveRightAssignment data V) :
    HVertex (termOneD1LiveIndex data) V :=
  (termOneD1LiveBlockEquiv data V).symm
    ((termOneD1LiveRoleEquiv data V).symm (shared, left, right))

open Boolean
/-- The assignment to all coordinates `data.form18BasisIndex` that is `static` on the static
coordinates and `termOneD1EffectiveLiveAssignment shared left right` on the live coordinates. -/
def termOneD1EffectiveSplitAssignment
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A)
    (V : Type v) [AddCommGroup V] [Module F2 V]
    (static : HVertex (termOneD1StaticIndex data) V)
    (shared :
      Eq29.ClearedFrequency.TermOneShared V data.HN.carriers.sigma1
        data.HN.carriers.sigma2 data.HN.carriers.d0Right)
    (left :
      Eq29.ClearedFrequency.TermOneLeft V data.HN.carriers.psi7a
        data.HN.carriers.delta1 data.HN.carriers.phi5 data.HN.carriers.phi6)
    (right : TermOneD1LiveRightAssignment data V) : HVertex data.form18BasisIndex V :=
  fun j =>
    Sum.elim static (termOneD1EffectiveLiveAssignment data V shared left right)
      (data.blockSplitEquiv j)

end Grassmann.Pseudorandom
