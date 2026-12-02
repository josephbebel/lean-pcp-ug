import Grassmann.Pseudorandom.Section7.BlockCoordinates
import Grassmann.Pseudorandom.Fourier.Support
import Grassmann.Pseudorandom.FourWise.FourierExpansion

/-!
# Averages over the Section 7 normal-form coordinates

In Section 7 of Khot–Minzer–Safra, *Pseudorandom sets in Grassmann graph have near-perfect
expansion* (ECCC TR18-006), each input of (26) is split as `(J_s, K_s)` and `λ_s` is
Fourier-expanded in the `K_s` variables; the *cleaned* `K` expansion is this expansion with the
`σ(·)` terms of (26) removed. A product of the four expansions is averaged over the `K` variables
and collapses, by character orthogonality, to a sum of Fourier coefficients weighted by indicator
products (the passage from (27) to (28) and (29)). This file proves that collapse with the
variables indexed by a single index type `CleanKVariableIndex` (the *live* coordinates):

* uniform averages over an assignment on `CleanKVariableIndex` are iterated averages over its
  blocks `A1, …, Y6` (the `a, y, z` coordinates of the Lemma A.2 blocks: `A1 = a_{Σ₁}`,
  `Y1 = y_{Φ₁}`, `Z1 = z_{Ψ₁}`, …, `Y6 = y_{Φ₆}`) and `P0, …, Q1` (`P0 = p_{Δ₀'}`,
  `Q0 = q_{Δ₀'}`, `Z0 = z_{Ψ₇a}`, `P0'' = p_{Δ₀''}`, `Q0'' = q_{Δ₀''}`, `P1 = p_{Δ₁}`,
  `Q1 = q_{Δ₁}`);
* the character product `cleanKCharacterProduct` averages to the indicator product
  `cleanKIndicatorProduct`, also inside weighted sums and for products of four Fourier
  expansions whose frequencies add up to `cleanKCharacterFrequency`;
* the same statements on the Section 7 ambient index type `AmbientIndex`, for functions that
  depend only on the live coordinates: averaging over the remaining (*static*) coordinates
  changes nothing.

The Fourier expansion itself is in `Grassmann.Pseudorandom.FourWise.FourierExpansion`.
-/

noncomputable section

namespace Grassmann.Pseudorandom
namespace Fourier.NormalForm

open Boolean

/--
The uniform average over assignments on `A ⊕ B` equals the iterated uniform average over
assignments on `A` and on `B`.
-/
theorem avg_sumArrow_eq_avg_avg
    {A B V : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    [Fintype V] [Nonempty V] (F : (A → V) → (B → V) → ℝ) :
    Probability.avg (fun x : A ⊕ B → V =>
      F (fun a => x (Sum.inl a)) (fun b => x (Sum.inr b))) =
      Probability.avg (fun xa : A → V => Probability.avg (fun xb : B → V => F xa xb)) := by
  calc
    Probability.avg (fun x : A ⊕ B → V =>
      F (fun a => x (Sum.inl a)) (fun b => x (Sum.inr b)))
        =
          Probability.avg (fun p : (A → V) × (B → V) => F p.1 p.2) := by
            exact avg_comp_equiv (Equiv.sumArrowEquivProdArrow A B V)
              (fun p : (A → V) × (B → V) => F p.1 p.2)
    _ = Probability.avg (fun xa : A → V => Probability.avg (fun xb : B → V => F xa xb)) := by
          exact Probability.avg_prod_eq_avg_avg F

/--
The uniform average of `G` over assignments on `A ⊕ B` equals the iterated average of
`G (Sum.elim a b)` over assignments `a` on `A` and `b` on `B`.
-/
theorem avg_sumElim_eq_avg_avg
    {A B V : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    [Fintype V] [Nonempty V] (G : (A ⊕ B → V) → ℝ) :
    Probability.avg G =
      Probability.avg (fun xa : A → V => Probability.avg (fun xb : B → V => G (Sum.elim xa xb))) := by
  calc
    Probability.avg G =
        Probability.avg (fun x : A ⊕ B → V =>
          G (Sum.elim (fun a => x (Sum.inl a)) (fun b => x (Sum.inr b)))) := by
          apply Probability.avg_eq_of_const
          intro x
          congr 1
          funext j
          cases j <;> rfl
    _ = Probability.avg (fun xa : A → V =>
          Probability.avg (fun xb : B → V => G (Sum.elim xa xb))) := by
          exact avg_sumArrow_eq_avg_avg (F := fun xa xb => G (Sum.elim xa xb))

/-- The uniform average over a seven-fold product as a seven-fold iterated average. -/
theorem avg_sevenProduct_eq_iterated
    {A B C D E G H : Type*}
    [Fintype A] [Fintype B] [Fintype C] [Fintype D] [Fintype E] [Fintype G]
    [Fintype H] [Nonempty A] [Nonempty B] [Nonempty C] [Nonempty D]
    [Nonempty E] [Nonempty G] [Nonempty H]
    (F : A → B → C → D → E → G → H → ℝ) :
    Probability.avg (fun p : A × B × C × D × E × G × H =>
      F p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2.1
        p.2.2.2.2.2.2) =
      Probability.avg (fun a : A =>
        Probability.avg (fun b : B =>
          Probability.avg (fun c : C =>
            Probability.avg (fun d : D =>
              Probability.avg (fun e : E =>
                Probability.avg (fun g : G =>
                  Probability.avg (fun h : H =>
                    F a b c d e g h))))))) := by
  refine (Probability.avg_prod_eq_avg_avg
    (A := A) (B := B × C × D × E × G × H)
    (f := fun a rest =>
      F a rest.1 rest.2.1 rest.2.2.1 rest.2.2.2.1 rest.2.2.2.2.1
        rest.2.2.2.2.2)).trans ?_
  apply Probability.avg_eq_of_const
  intro a
  refine (Probability.avg_prod_eq_avg_avg
    (A := B) (B := C × D × E × G × H)
    (f := fun b rest =>
      F a b rest.1 rest.2.1 rest.2.2.1 rest.2.2.2.1 rest.2.2.2.2)).trans ?_
  apply Probability.avg_eq_of_const
  intro b
  refine (Probability.avg_prod_eq_avg_avg
    (A := C) (B := D × E × G × H)
    (f := fun c rest => F a b c rest.1 rest.2.1 rest.2.2.1 rest.2.2.2)).trans ?_
  apply Probability.avg_eq_of_const
  intro c
  refine (Probability.avg_prod_eq_avg_avg
    (A := D) (B := E × G × H)
    (f := fun d rest => F a b c d rest.1 rest.2.1 rest.2.2)).trans ?_
  apply Probability.avg_eq_of_const
  intro d
  refine (Probability.avg_prod_eq_avg_avg
    (A := E) (B := G × H)
    (f := fun e rest => F a b c d e rest.1 rest.2)).trans ?_
  apply Probability.avg_eq_of_const
  intro e
  exact Probability.avg_prod_eq_avg_avg (f := fun g h => F a b c d e g h)

/-- The uniform average over an eleven-fold product as an eleven-fold iterated average. -/
theorem avg_elevenProduct_eq_iterated
    {T1 T2 T3 T4 T5 T6 T7 T8 T9 T10 T11 : Type*}
    [Fintype T1] [Fintype T2] [Fintype T3] [Fintype T4] [Fintype T5]
    [Fintype T6] [Fintype T7] [Fintype T8] [Fintype T9] [Fintype T10]
    [Fintype T11] [Nonempty T1] [Nonempty T2] [Nonempty T3] [Nonempty T4]
    [Nonempty T5] [Nonempty T6] [Nonempty T7] [Nonempty T8] [Nonempty T9]
    [Nonempty T10] [Nonempty T11]
    (F : T1 → T2 → T3 → T4 → T5 → T6 → T7 → T8 → T9 → T10 → T11 → ℝ) :
    Probability.avg (fun p : T1 × T2 × T3 × T4 × T5 × T6 × T7 × T8 × T9 × T10 × T11 =>
      F p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2.1
        p.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.2.1
        p.2.2.2.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.2.2.2) =
      Probability.avg (fun t1 : T1 =>
        Probability.avg (fun t2 : T2 =>
          Probability.avg (fun t3 : T3 =>
            Probability.avg (fun t4 : T4 =>
              Probability.avg (fun t5 : T5 =>
                Probability.avg (fun t6 : T6 =>
                  Probability.avg (fun t7 : T7 =>
                    Probability.avg (fun t8 : T8 =>
                      Probability.avg (fun t9 : T9 =>
                        Probability.avg (fun t10 : T10 =>
                          Probability.avg (fun t11 : T11 =>
                            F t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11))))))))))) := by
  refine (Probability.avg_prod_eq_avg_avg
    (A := T1) (B := T2 × T3 × T4 × T5 × T6 × T7 × T8 × T9 × T10 × T11)
    (f := fun t1 rest =>
      F t1 rest.1 rest.2.1 rest.2.2.1 rest.2.2.2.1 rest.2.2.2.2.1
        rest.2.2.2.2.2.1 rest.2.2.2.2.2.2.1 rest.2.2.2.2.2.2.2.1
        rest.2.2.2.2.2.2.2.2.1 rest.2.2.2.2.2.2.2.2.2)).trans ?_
  apply Probability.avg_eq_of_const
  intro t1
  refine (Probability.avg_prod_eq_avg_avg
    (A := T2) (B := T3 × T4 × T5 × T6 × T7 × T8 × T9 × T10 × T11)
    (f := fun t2 rest =>
      F t1 t2 rest.1 rest.2.1 rest.2.2.1 rest.2.2.2.1 rest.2.2.2.2.1
        rest.2.2.2.2.2.1 rest.2.2.2.2.2.2.1 rest.2.2.2.2.2.2.2.1
        rest.2.2.2.2.2.2.2.2)).trans ?_
  apply Probability.avg_eq_of_const
  intro t2
  refine (Probability.avg_prod_eq_avg_avg
    (A := T3) (B := T4 × T5 × T6 × T7 × T8 × T9 × T10 × T11)
    (f := fun t3 rest =>
      F t1 t2 t3 rest.1 rest.2.1 rest.2.2.1 rest.2.2.2.1 rest.2.2.2.2.1
        rest.2.2.2.2.2.1 rest.2.2.2.2.2.2.1 rest.2.2.2.2.2.2.2)).trans ?_
  apply Probability.avg_eq_of_const
  intro t3
  refine (Probability.avg_prod_eq_avg_avg
    (A := T4) (B := T5 × T6 × T7 × T8 × T9 × T10 × T11)
    (f := fun t4 rest =>
      F t1 t2 t3 t4 rest.1 rest.2.1 rest.2.2.1 rest.2.2.2.1
        rest.2.2.2.2.1 rest.2.2.2.2.2.1 rest.2.2.2.2.2.2)).trans ?_
  apply Probability.avg_eq_of_const
  intro t4
  exact avg_sevenProduct_eq_iterated
    (A := T5) (B := T6) (C := T7) (D := T8) (E := T9) (G := T10) (H := T11)
    (F := fun t5 t6 t7 t8 t9 t10 t11 =>
      F t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11)

/--
Uniform averaging over one assignment on `CleanKVariableIndex` is iterated uniform averaging over
the corresponding `A, Y, Z` and `P, Q` block assignments (`CleanKAYZAssignment`,
`CleanKPQAssignment`).
-/
theorem avg_cleanKVariableAssignment_eq_avg_avg
    {V : Type*} [Fintype V] [Nonempty V]
    (sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 : ℕ)
    (F :
      CleanKAYZAssignment V sigma1 sigma2 sigma3 sigma4 phi5 phi6 →
        CleanKPQAssignment V psi7a d0Right delta1 → ℝ) :
    Probability.avg
        (fun x :
            CleanKVariableIndex sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a
                d0Right delta1 → V =>
          let blocks :=
            cleanKVariableAssignmentEquiv V sigma1 sigma2 sigma3 sigma4 phi5
              phi6 psi7a d0Right delta1 x
          F blocks.1 blocks.2) =
      Probability.avg
        (fun ayz : CleanKAYZAssignment V sigma1 sigma2 sigma3 sigma4 phi5 phi6 =>
          Probability.avg
            (fun pq : CleanKPQAssignment V psi7a d0Right delta1 =>
              F ayz pq)) := by
  calc
    Probability.avg
        (fun x :
            CleanKVariableIndex sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a
                d0Right delta1 → V =>
          let blocks :=
            cleanKVariableAssignmentEquiv V sigma1 sigma2 sigma3 sigma4 phi5
              phi6 psi7a d0Right delta1 x
          F blocks.1 blocks.2)
        =
          Probability.avg
            (fun blocks :
                CleanKAYZAssignment V sigma1 sigma2 sigma3 sigma4 phi5 phi6 ×
                  CleanKPQAssignment V psi7a d0Right delta1 =>
              F blocks.1 blocks.2) := by
            exact avg_comp_equiv
              (cleanKVariableAssignmentEquiv V sigma1 sigma2 sigma3 sigma4 phi5
                phi6 psi7a d0Right delta1)
              (fun blocks :
                  CleanKAYZAssignment V sigma1 sigma2 sigma3 sigma4 phi5 phi6 ×
                    CleanKPQAssignment V psi7a d0Right delta1 =>
                F blocks.1 blocks.2)
    _ =
      Probability.avg
        (fun ayz : CleanKAYZAssignment V sigma1 sigma2 sigma3 sigma4 phi5 phi6 =>
          Probability.avg
            (fun pq : CleanKPQAssignment V psi7a d0Right delta1 =>
              F ayz pq)) := by
        let v : V := Classical.choice ‹Nonempty V›
        let : Nonempty (CleanKAYZAssignment V sigma1 sigma2 sigma3 sigma4 phi5 phi6) :=
          ⟨{
            a1 := fun _ => v
            y1 := fun _ => v
            z1 := fun _ => v
            a2 := fun _ => v
            y2 := fun _ => v
            a3 := fun _ => v
            z3 := fun _ => v
            a4 := fun _ => v
            y5 := fun _ => v
            z5 := fun _ => v
            y6 := fun _ => v }⟩
        let : Nonempty (CleanKPQAssignment V psi7a d0Right delta1) :=
          ⟨{
            p0 := fun _ => v
            q0 := fun _ => v
            z0 := fun _ => v
            p0pp := fun _ => v
            q0pp := fun _ => v
            p1 := fun _ => v
            q1 := fun _ => v }⟩
        exact Probability.avg_prod_eq_avg_avg
          (A := CleanKAYZAssignment V sigma1 sigma2 sigma3 sigma4 phi5 phi6)
          (B := CleanKPQAssignment V psi7a d0Right delta1)
          (f := F)

/-- Product-coordinate representation of a cleaned `A,Y,Z` block assignment. -/
abbrev CleanKAYZAssignmentProduct
    (V : Type*) (sigma1 sigma2 sigma3 sigma4 phi5 phi6 : ℕ) :=
  (Fin sigma1 → V) × (Fin sigma1 → V) × (Fin sigma1 → V) ×
    (Fin sigma2 → V) × (Fin sigma2 → V) ×
      (Fin sigma3 → V) × (Fin sigma3 → V) × (Fin sigma4 → V) ×
        (Fin phi5 → V) × (Fin phi5 → V) × (Fin phi6 → V)

/-- The product-coordinate view of `CleanKAYZAssignment`. -/
def cleanKAYZAssignmentProductEquiv
    (V : Type*) (sigma1 sigma2 sigma3 sigma4 phi5 phi6 : ℕ) :
    CleanKAYZAssignmentProduct V sigma1 sigma2 sigma3 sigma4 phi5 phi6 ≃
      CleanKAYZAssignment V sigma1 sigma2 sigma3 sigma4 phi5 phi6 where
  toFun p := {
    a1 := p.1
    y1 := p.2.1
    z1 := p.2.2.1
    a2 := p.2.2.2.1
    y2 := p.2.2.2.2.1
    a3 := p.2.2.2.2.2.1
    z3 := p.2.2.2.2.2.2.1
    a4 := p.2.2.2.2.2.2.2.1
    y5 := p.2.2.2.2.2.2.2.2.1
    z5 := p.2.2.2.2.2.2.2.2.2.1
    y6 := p.2.2.2.2.2.2.2.2.2.2 }
  invFun S := (S.a1, S.y1, S.z1, S.a2, S.y2, S.a3, S.z3, S.a4, S.y5, S.z5, S.y6)
  left_inv p := by
    rcases p with ⟨a1, y1, z1, a2, y2, a3, z3, a4, y5, z5, y6⟩
    rfl
  right_inv S := by
    cases S
    rfl

/--
Uniform averaging over a `CleanKAYZAssignment` is the nested uniform average over the blocks
`A1, Y1, Z1, A2, Y2, A3, Z3, A4, Y5, Z5, Y6`.
-/
theorem avg_cleanKAYZAssignment_eq_avg_blocks
    {V : Type*} [Fintype V] [Nonempty V]
    (sigma1 sigma2 sigma3 sigma4 phi5 phi6 : ℕ)
    (F : (Fin sigma1 → V) → (Fin sigma1 → V) → (Fin sigma1 → V) →
      (Fin sigma2 → V) → (Fin sigma2 → V) →
      (Fin sigma3 → V) → (Fin sigma3 → V) → (Fin sigma4 → V) →
      (Fin phi5 → V) → (Fin phi5 → V) → (Fin phi6 → V) → ℝ) :
    Probability.avg (fun ayz : CleanKAYZAssignment V sigma1 sigma2 sigma3 sigma4 phi5 phi6 =>
      F ayz.a1 ayz.y1 ayz.z1 ayz.a2 ayz.y2 ayz.a3 ayz.z3 ayz.a4 ayz.y5 ayz.z5
        ayz.y6) =
      Probability.avg (fun a1 : Fin sigma1 → V =>
        Probability.avg (fun y1 : Fin sigma1 → V =>
          Probability.avg (fun z1 : Fin sigma1 → V =>
            Probability.avg (fun a2 : Fin sigma2 → V =>
              Probability.avg (fun y2 : Fin sigma2 → V =>
                Probability.avg (fun a3 : Fin sigma3 → V =>
                  Probability.avg (fun z3 : Fin sigma3 → V =>
                    Probability.avg (fun a4 : Fin sigma4 → V =>
                      Probability.avg (fun y5 : Fin phi5 → V =>
                        Probability.avg (fun z5 : Fin phi5 → V =>
                          Probability.avg (fun y6 : Fin phi6 → V =>
                            F a1 y1 z1 a2 y2 a3 z3 a4 y5 z5 y6))))))))))) := by
  rw [(avg_comp_equiv
    (cleanKAYZAssignmentProductEquiv V sigma1 sigma2 sigma3 sigma4 phi5 phi6)
    (fun ayz : CleanKAYZAssignment V sigma1 sigma2 sigma3 sigma4 phi5 phi6 =>
      F ayz.a1 ayz.y1 ayz.z1 ayz.a2 ayz.y2 ayz.a3 ayz.z3 ayz.a4 ayz.y5 ayz.z5
        ayz.y6)).symm]
  change Probability.avg
      (fun p :
          (Fin sigma1 → V) × (Fin sigma1 → V) × (Fin sigma1 → V) ×
            (Fin sigma2 → V) × (Fin sigma2 → V) ×
              (Fin sigma3 → V) × (Fin sigma3 → V) × (Fin sigma4 → V) ×
                (Fin phi5 → V) × (Fin phi5 → V) × (Fin phi6 → V) =>
        F p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2.1
          p.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.2.1
          p.2.2.2.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.2.2.2) = _
  exact avg_elevenProduct_eq_iterated F

/-- Product-coordinate representation of a cleaned `P,Q` block assignment. -/
abbrev CleanKPQAssignmentProduct (V : Type*) (psi7a d0Right delta1 : ℕ) :=
  (Fin psi7a → V) × (Fin psi7a → V) × (Fin psi7a → V) ×
    (Fin d0Right → V) × (Fin d0Right → V) ×
      (Fin delta1 → V) × (Fin delta1 → V)

/-- The product-coordinate view of `CleanKPQAssignment`. -/
def cleanKPQAssignmentProductEquiv (V : Type*) (psi7a d0Right delta1 : ℕ) :
    CleanKPQAssignmentProduct V psi7a d0Right delta1 ≃
      CleanKPQAssignment V psi7a d0Right delta1 where
  toFun p := {
    p0 := p.1
    q0 := p.2.1
    z0 := p.2.2.1
    p0pp := p.2.2.2.1
    q0pp := p.2.2.2.2.1
    p1 := p.2.2.2.2.2.1
    q1 := p.2.2.2.2.2.2 }
  invFun S := (S.p0, S.q0, S.z0, S.p0pp, S.q0pp, S.p1, S.q1)
  left_inv p := by
    rcases p with ⟨p0, q0, z0, p0pp, q0pp, p1, q1⟩
    rfl
  right_inv S := by
    cases S
    rfl

/--
Uniform averaging over a `CleanKPQAssignment` is the nested uniform average over the blocks
`P0, Q0, Z0, P0'', Q0'', P1, Q1`.
-/
theorem avg_cleanKPQAssignment_eq_avg_blocks
    {V : Type*} [Fintype V] [Nonempty V]
    (psi7a d0Right delta1 : ℕ)
    (F : (Fin psi7a → V) → (Fin psi7a → V) → (Fin psi7a → V) →
      (Fin d0Right → V) → (Fin d0Right → V) →
      (Fin delta1 → V) → (Fin delta1 → V) → ℝ) :
    Probability.avg (fun pq : CleanKPQAssignment V psi7a d0Right delta1 =>
      F pq.p0 pq.q0 pq.z0 pq.p0pp pq.q0pp pq.p1 pq.q1) =
      Probability.avg (fun p0 : Fin psi7a → V =>
        Probability.avg (fun q0 : Fin psi7a → V =>
          Probability.avg (fun z0 : Fin psi7a → V =>
            Probability.avg (fun p0pp : Fin d0Right → V =>
              Probability.avg (fun q0pp : Fin d0Right → V =>
                Probability.avg (fun p1 : Fin delta1 → V =>
                  Probability.avg (fun q1 : Fin delta1 → V =>
                    F p0 q0 z0 p0pp q0pp p1 q1))))))) := by
  rw [(avg_comp_equiv (cleanKPQAssignmentProductEquiv V psi7a d0Right delta1)
    (fun pq : CleanKPQAssignment V psi7a d0Right delta1 =>
      F pq.p0 pq.q0 pq.z0 pq.p0pp pq.q0pp pq.p1 pq.q1)).symm]
  change Probability.avg
      (fun p :
          (Fin psi7a → V) × (Fin psi7a → V) × (Fin psi7a → V) ×
            (Fin d0Right → V) × (Fin d0Right → V) ×
              (Fin delta1 → V) × (Fin delta1 → V) =>
        F p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2.1
          p.2.2.2.2.2.2) = _
  exact avg_sevenProduct_eq_iterated F

/--
Section 7 Fourier orthogonality for the `Δ₀'`, `Δ₀''` and `Δ₁` variables: for an
orthogonal pairing `B`, the average of `section7PQCharacterBlock` over a `CleanKPQAssignment` is
`section7PQIndicator`.
-/
theorem avg_cleanKPQAssignment_section7PQCharacterBlock_eq_indicator
    {V : Type*} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (B : Pairing V) (hB : PairingOrthogonal B)
    (psi7a d0Right delta1 : ℕ)
    (P0 Q0 Z0 D0 E0 : Fin psi7a → V)
    (P0pp Q0pp D0pp : Fin d0Right → V)
    (P1 Q1 Dp1 Ep1 : Fin delta1 → V) :
    Probability.avg (fun pq : CleanKPQAssignment V psi7a d0Right delta1 =>
      section7PQCharacterBlock B P0 Q0 Z0 D0 E0 P0pp Q0pp D0pp P1 Q1 Dp1 Ep1
        pq.p0 pq.q0 pq.z0 pq.p0pp pq.q0pp pq.p1 pq.q1) =
      section7PQIndicator P0 Q0 Z0 D0 E0 P0pp Q0pp D0pp P1 Q1 Dp1 Ep1 := by
  rw [avg_cleanKPQAssignment_eq_avg_blocks]
  exact avg_section7_pq_character_blocks_eq_indicators B hB P0 Q0 Z0 D0 E0
    P0pp Q0pp D0pp P1 Q1 Dp1 Ep1

/--
Section 7 Fourier orthogonality for the `Σ` and `Φ` variables: for an orthogonal pairing
`B`, the average of `section7AYZCharacterBlock` over a `CleanKAYZAssignment` is
`section7AYZIndicator`.
-/
theorem avg_cleanKAYZAssignment_section7AYZCharacterBlock_eq_indicator
    {V : Type*} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (B : Pairing V) (hB : PairingOrthogonal B)
    (sigma1 sigma2 sigma3 sigma4 phi5 phi6 : ℕ)
    (A1 Y1 Z1 D1 : Fin sigma1 → V) (A2 Y2 D2 : Fin sigma2 → V)
    (A3 Z3 D3 : Fin sigma3 → V) (A4 D4 : Fin sigma4 → V)
    (Y5 Z5 D5 : Fin phi5 → V) (Y6 D6 : Fin phi6 → V) :
    Probability.avg (fun ayz : CleanKAYZAssignment V sigma1 sigma2 sigma3 sigma4 phi5 phi6 =>
      section7AYZCharacterBlock B A1 Y1 Z1 D1 A2 Y2 D2 A3 Z3 D3 A4 D4
        Y5 Z5 D5 Y6 D6
        ayz.a1 ayz.y1 ayz.z1 ayz.a2 ayz.y2 ayz.a3 ayz.z3 ayz.a4 ayz.y5 ayz.z5
        ayz.y6) =
      section7AYZIndicator A1 Y1 Z1 D1 A2 Y2 D2 A3 Z3 D3 A4 D4 Y5 Z5 D5 Y6 D6 := by
  rw [avg_cleanKAYZAssignment_eq_avg_blocks]
  exact avg_section7_ayz_character_blocks_eq_indicators B hB A1 Y1 Z1 D1 A2 Y2 D2
    A3 Z3 D3 A4 D4 Y5 Z5 D5 Y6 D6

/--
For an orthogonal pairing `B`, the average over assignments on `CleanKVariableIndex` of the
product of the `A,Y,Z` and `P,Q` character blocks is the product of the two indicators.
-/
theorem avg_cleanKVariableAssignment_section7CleanKCharacterBlocks_eq_indicators
    {V : Type*} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (B : Pairing V) (hB : PairingOrthogonal B)
    (sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 : ℕ)
    (A1 Y1 Z1 D1 : Fin sigma1 → V) (A2 Y2 D2 : Fin sigma2 → V)
    (A3 Z3 D3 : Fin sigma3 → V) (A4 D4 : Fin sigma4 → V)
    (Y5 Z5 D5 : Fin phi5 → V) (Y6 D6 : Fin phi6 → V)
    (P0 Q0 Z0 D0 E0 : Fin psi7a → V) (P0pp Q0pp D0pp : Fin d0Right → V)
    (P1 Q1 Dp1 Ep1 : Fin delta1 → V) :
    Probability.avg
        (fun x :
            CleanKVariableIndex sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a
                d0Right delta1 → V =>
          let blocks :=
            cleanKVariableAssignmentEquiv V sigma1 sigma2 sigma3 sigma4 phi5
              phi6 psi7a d0Right delta1 x
          section7AYZCharacterBlock B A1 Y1 Z1 D1 A2 Y2 D2 A3 Z3 D3 A4 D4
              Y5 Z5 D5 Y6 D6
              blocks.1.a1 blocks.1.y1 blocks.1.z1 blocks.1.a2 blocks.1.y2
              blocks.1.a3 blocks.1.z3 blocks.1.a4 blocks.1.y5 blocks.1.z5
              blocks.1.y6 *
            section7PQCharacterBlock B P0 Q0 Z0 D0 E0 P0pp Q0pp D0pp P1 Q1
              Dp1 Ep1
              blocks.2.p0 blocks.2.q0 blocks.2.z0 blocks.2.p0pp blocks.2.q0pp
              blocks.2.p1 blocks.2.q1) =
      section7AYZIndicator A1 Y1 Z1 D1 A2 Y2 D2 A3 Z3 D3 A4 D4 Y5 Z5 D5 Y6 D6 *
        section7PQIndicator P0 Q0 Z0 D0 E0 P0pp Q0pp D0pp P1 Q1 Dp1 Ep1 := by
  let blockProduct :
      CleanKAYZAssignment V sigma1 sigma2 sigma3 sigma4 phi5 phi6 →
        CleanKPQAssignment V psi7a d0Right delta1 → ℝ :=
    fun ayz pq =>
      section7AYZCharacterBlock B A1 Y1 Z1 D1 A2 Y2 D2 A3 Z3 D3 A4 D4
          Y5 Z5 D5 Y6 D6
          ayz.a1 ayz.y1 ayz.z1 ayz.a2 ayz.y2 ayz.a3 ayz.z3 ayz.a4
          ayz.y5 ayz.z5 ayz.y6 *
        section7PQCharacterBlock B P0 Q0 Z0 D0 E0 P0pp Q0pp D0pp P1 Q1 Dp1 Ep1
          pq.p0 pq.q0 pq.z0 pq.p0pp pq.q0pp pq.p1 pq.q1
  change Probability.avg
      (fun x :
          CleanKVariableIndex sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a
              d0Right delta1 → V =>
        let blocks :=
          cleanKVariableAssignmentEquiv V sigma1 sigma2 sigma3 sigma4 phi5
            phi6 psi7a d0Right delta1 x
        blockProduct blocks.1 blocks.2) = _
  refine (avg_cleanKVariableAssignment_eq_avg_avg
    sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1
    blockProduct).trans ?_
  dsimp [blockProduct]
  calc
    Probability.avg
        (fun ayz : CleanKAYZAssignment V sigma1 sigma2 sigma3 sigma4 phi5 phi6 =>
          Probability.avg
            (fun pq : CleanKPQAssignment V psi7a d0Right delta1 =>
              section7AYZCharacterBlock B A1 Y1 Z1 D1 A2 Y2 D2 A3 Z3 D3 A4 D4
                  Y5 Z5 D5 Y6 D6
                  ayz.a1 ayz.y1 ayz.z1 ayz.a2 ayz.y2 ayz.a3 ayz.z3 ayz.a4
                  ayz.y5 ayz.z5 ayz.y6 *
                section7PQCharacterBlock B P0 Q0 Z0 D0 E0 P0pp Q0pp D0pp P1 Q1
                  Dp1 Ep1
                  pq.p0 pq.q0 pq.z0 pq.p0pp pq.q0pp pq.p1 pq.q1))
        =
          Probability.avg
            (fun ayz : CleanKAYZAssignment V sigma1 sigma2 sigma3 sigma4 phi5 phi6 =>
              section7AYZCharacterBlock B A1 Y1 Z1 D1 A2 Y2 D2 A3 Z3 D3 A4 D4
                  Y5 Z5 D5 Y6 D6
                  ayz.a1 ayz.y1 ayz.z1 ayz.a2 ayz.y2 ayz.a3 ayz.z3 ayz.a4
                  ayz.y5 ayz.z5 ayz.y6 *
                section7PQIndicator P0 Q0 Z0 D0 E0 P0pp Q0pp D0pp P1 Q1 Dp1
                  Ep1) := by
            apply Probability.avg_eq_of_const
            intro ayz
            rw [Probability.avg_mul_left]
            rw [avg_cleanKPQAssignment_section7PQCharacterBlock_eq_indicator
              B hB psi7a d0Right delta1 P0 Q0 Z0 D0 E0 P0pp Q0pp D0pp P1 Q1
              Dp1 Ep1]
    _ =
        section7AYZIndicator A1 Y1 Z1 D1 A2 Y2 D2 A3 Z3 D3 A4 D4 Y5 Z5 D5 Y6 D6 *
          section7PQIndicator P0 Q0 Z0 D0 E0 P0pp Q0pp D0pp P1 Q1 Dp1 Ep1 := by
          calc
            Probability.avg
                (fun ayz :
                    CleanKAYZAssignment V sigma1 sigma2 sigma3 sigma4 phi5 phi6 =>
                  section7AYZCharacterBlock B A1 Y1 Z1 D1 A2 Y2 D2 A3 Z3 D3 A4 D4
                      Y5 Z5 D5 Y6 D6
                      ayz.a1 ayz.y1 ayz.z1 ayz.a2 ayz.y2 ayz.a3 ayz.z3 ayz.a4
                      ayz.y5 ayz.z5 ayz.y6 *
                    section7PQIndicator P0 Q0 Z0 D0 E0 P0pp Q0pp D0pp P1 Q1 Dp1
                      Ep1)
                =
                  Probability.avg
                    (fun ayz :
                        CleanKAYZAssignment V sigma1 sigma2 sigma3 sigma4 phi5 phi6 =>
                      section7PQIndicator P0 Q0 Z0 D0 E0 P0pp Q0pp D0pp P1 Q1
                          Dp1 Ep1 *
                        section7AYZCharacterBlock B A1 Y1 Z1 D1 A2 Y2 D2 A3 Z3 D3
                          A4 D4 Y5 Z5 D5 Y6 D6
                          ayz.a1 ayz.y1 ayz.z1 ayz.a2 ayz.y2 ayz.a3 ayz.z3
                          ayz.a4 ayz.y5 ayz.z5 ayz.y6) := by
                    apply Probability.avg_eq_of_const
                    intro ayz
                    ring
            _ =
                section7PQIndicator P0 Q0 Z0 D0 E0 P0pp Q0pp D0pp P1 Q1 Dp1 Ep1 *
                  section7AYZIndicator A1 Y1 Z1 D1 A2 Y2 D2 A3 Z3 D3 A4 D4 Y5
                    Z5 D5 Y6 D6 := by
                  rw [Probability.avg_mul_left]
                  rw [avg_cleanKAYZAssignment_section7AYZCharacterBlock_eq_indicator
                    B hB sigma1 sigma2 sigma3 sigma4 phi5 phi6 A1 Y1 Z1 D1 A2
                    Y2 D2 A3 Z3 D3 A4 D4 Y5 Z5 D5 Y6 D6]
            _ =
                section7AYZIndicator A1 Y1 Z1 D1 A2 Y2 D2 A3 Z3 D3 A4 D4 Y5 Z5
                    D5 Y6 D6 *
                  section7PQIndicator P0 Q0 Z0 D0 E0 P0pp Q0pp D0pp P1 Q1 Dp1
                    Ep1 := by
                  ring

/--
If a function on assignments to `CleanKAmbientSplitIndex` depends only on the cleaned `K`
(right) summand, its uniform average equals the average of that function of the live coordinates.
-/
theorem avg_cleanKAmbientSplit_liveFunction_eq_avg_live
    {V : Type*} [Fintype V] [Nonempty V]
    (g rRows v deltaTail omega1 omega2 gamma gammaBar w psi7b sigma1 sigma2
      sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 : ℕ)
    (F :
      (CleanKVariableIndex sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a
          d0Right delta1 → V) → ℝ) :
    Probability.avg
        (fun x :
            CleanKAmbientSplitIndex g rRows v deltaTail omega1 omega2 gamma
                gammaBar w psi7b sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a
                d0Right delta1 → V =>
          F (fun i => x (Sum.inr i))) =
      Probability.avg F := by
  calc
    Probability.avg
        (fun x :
            CleanKAmbientSplitIndex g rRows v deltaTail omega1 omega2 gamma
                gammaBar w psi7b sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a
                d0Right delta1 → V =>
          F (fun i => x (Sum.inr i)))
        =
          Probability.avg
            (fun _ :
                CleanKAmbientStaticIndex g rRows v deltaTail omega1 omega2 gamma
                    gammaBar w psi7b → V =>
              Probability.avg
                (fun live :
                    CleanKVariableIndex sigma1 sigma2 sigma3 sigma4 phi5 phi6
                        psi7a d0Right delta1 → V =>
                  F live)) := by
            exact avg_sumArrow_eq_avg_avg
              (A := CleanKAmbientStaticIndex g rRows v deltaTail omega1 omega2
                gamma gammaBar w psi7b)
              (B := CleanKVariableIndex sigma1 sigma2 sigma3 sigma4 phi5 phi6
                psi7a d0Right delta1)
              (V := V) (F := fun _ live => F live)
    _ = Probability.avg F := by
        rw [Probability.avg_const]

/--
`avg_cleanKAmbientSplit_liveFunction_eq_avg_live` on the ambient index type `AmbientIndex`, via
`cleanKAmbientSplitEquivAmbient`.
-/
theorem avg_ambientIndex_cleanKLiveFunction_eq_avg_live
    {V : Type*} [Fintype V] [Nonempty V]
    (g rRows v d0Left d0Right delta1 deltaTail omega1 omega2 gamma gammaBar w
      sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a psi7b : ℕ)
    (hpsi : psi7a = d0Left)
    (F :
      (CleanKVariableIndex sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a
          d0Right delta1 → V) → ℝ) :
    Probability.avg
        (fun x :
            AmbientIndex g rRows v d0Left d0Right delta1 deltaTail omega1 omega2
                gamma gammaBar w sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a
                psi7b → V =>
          F
            (fun i =>
              x (cleanKAmbientSplitEquivAmbient g rRows v d0Left d0Right delta1
                deltaTail omega1 omega2 gamma gammaBar w sigma1 sigma2 sigma3
                sigma4 phi5 phi6 psi7a psi7b hpsi (Sum.inr i)))) =
      Probability.avg F := by
  let e :=
    cleanKAmbientSplitEquivAmbient g rRows v d0Left d0Right delta1 deltaTail
      omega1 omega2 gamma gammaBar w sigma1 sigma2 sigma3 sigma4 phi5 phi6
      psi7a psi7b hpsi
  let transport :
      (CleanKAmbientSplitIndex g rRows v deltaTail omega1 omega2 gamma gammaBar
          w psi7b sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 → V) ≃
        (AmbientIndex g rRows v d0Left d0Right delta1 deltaTail omega1 omega2
          gamma gammaBar w sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a psi7b → V) :=
    Equiv.arrowCongr e (Equiv.refl V)
  let ambientFunction :
      (AmbientIndex g rRows v d0Left d0Right delta1 deltaTail omega1 omega2
          gamma gammaBar w sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a psi7b → V) →
        ℝ :=
    fun x =>
      F
        (fun i => x (e (Sum.inr i)))
  change Probability.avg ambientFunction = Probability.avg F
  calc
    Probability.avg ambientFunction =
        Probability.avg
          (fun x :
              CleanKAmbientSplitIndex g rRows v deltaTail omega1 omega2 gamma
                  gammaBar w psi7b sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a
                  d0Right delta1 → V =>
            ambientFunction (transport x)) := by
          exact (avg_comp_equiv transport ambientFunction).symm
    _ =
        Probability.avg
          (fun x :
              CleanKAmbientSplitIndex g rRows v deltaTail omega1 omega2 gamma
                  gammaBar w psi7b sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a
                  d0Right delta1 → V =>
            F (fun i => x (Sum.inr i))) := by
          apply Probability.avg_eq_of_const
          intro x
          simp [ambientFunction, transport]
    _ = Probability.avg F :=
        avg_cleanKAmbientSplit_liveFunction_eq_avg_live
          g rRows v deltaTail omega1 omega2 gamma gammaBar w psi7b sigma1 sigma2
          sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 F

/--
The character-product collapse
`avg_cleanKVariableAssignment_section7CleanKCharacterBlocks_eq_indicators` for assignments on
`CleanKAmbientSplitIndex`: the static coordinates average out, leaving the same `A,Y,Z` and
`P,Q` indicators.
-/
theorem avg_cleanKAmbientSplit_section7CleanKCharacterBlocks_eq_indicators
    {V : Type*} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (B : Pairing V) (hB : PairingOrthogonal B)
    (g rRows v deltaTail omega1 omega2 gamma gammaBar w psi7b sigma1 sigma2
      sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 : ℕ)
    (A1 Y1 Z1 D1 : Fin sigma1 → V) (A2 Y2 D2 : Fin sigma2 → V)
    (A3 Z3 D3 : Fin sigma3 → V) (A4 D4 : Fin sigma4 → V)
    (Y5 Z5 D5 : Fin phi5 → V) (Y6 D6 : Fin phi6 → V)
    (P0 Q0 Z0 D0 E0 : Fin psi7a → V) (P0pp Q0pp D0pp : Fin d0Right → V)
    (P1 Q1 Dp1 Ep1 : Fin delta1 → V) :
    Probability.avg
        (fun x :
            CleanKAmbientSplitIndex g rRows v deltaTail omega1 omega2 gamma
                gammaBar w psi7b sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a
                d0Right delta1 → V =>
          let live :
              CleanKVariableIndex sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a
                d0Right delta1 → V :=
            fun i => x (Sum.inr i)
          let blocks :=
            cleanKVariableAssignmentEquiv V sigma1 sigma2 sigma3 sigma4 phi5
              phi6 psi7a d0Right delta1 live
          section7AYZCharacterBlock B A1 Y1 Z1 D1 A2 Y2 D2 A3 Z3 D3 A4 D4
              Y5 Z5 D5 Y6 D6
              blocks.1.a1 blocks.1.y1 blocks.1.z1 blocks.1.a2 blocks.1.y2
              blocks.1.a3 blocks.1.z3 blocks.1.a4 blocks.1.y5 blocks.1.z5
              blocks.1.y6 *
            section7PQCharacterBlock B P0 Q0 Z0 D0 E0 P0pp Q0pp D0pp P1 Q1
              Dp1 Ep1
              blocks.2.p0 blocks.2.q0 blocks.2.z0 blocks.2.p0pp blocks.2.q0pp
              blocks.2.p1 blocks.2.q1) =
      section7AYZIndicator A1 Y1 Z1 D1 A2 Y2 D2 A3 Z3 D3 A4 D4 Y5 Z5 D5 Y6 D6 *
        section7PQIndicator P0 Q0 Z0 D0 E0 P0pp Q0pp D0pp P1 Q1 Dp1 Ep1 := by
  let F :
      (CleanKVariableIndex sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a
          d0Right delta1 → V) → ℝ :=
    fun live =>
      let blocks :=
        cleanKVariableAssignmentEquiv V sigma1 sigma2 sigma3 sigma4 phi5 phi6
          psi7a d0Right delta1 live
      section7AYZCharacterBlock B A1 Y1 Z1 D1 A2 Y2 D2 A3 Z3 D3 A4 D4
          Y5 Z5 D5 Y6 D6
          blocks.1.a1 blocks.1.y1 blocks.1.z1 blocks.1.a2 blocks.1.y2
          blocks.1.a3 blocks.1.z3 blocks.1.a4 blocks.1.y5 blocks.1.z5
          blocks.1.y6 *
        section7PQCharacterBlock B P0 Q0 Z0 D0 E0 P0pp Q0pp D0pp P1 Q1 Dp1
          Ep1
          blocks.2.p0 blocks.2.q0 blocks.2.z0 blocks.2.p0pp blocks.2.q0pp
          blocks.2.p1 blocks.2.q1
  change Probability.avg
      (fun x :
          CleanKAmbientSplitIndex g rRows v deltaTail omega1 omega2 gamma
              gammaBar w psi7b sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a
              d0Right delta1 → V =>
        F (fun i => x (Sum.inr i))) = _
  refine (avg_cleanKAmbientSplit_liveFunction_eq_avg_live
    g rRows v deltaTail omega1 omega2 gamma gammaBar w psi7b sigma1 sigma2
    sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 F).trans ?_
  exact avg_cleanKVariableAssignment_section7CleanKCharacterBlocks_eq_indicators
    B hB sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1
    A1 Y1 Z1 D1 A2 Y2 D2 A3 Z3 D3 A4 D4 Y5 Z5 D5 Y6 D6
    P0 Q0 Z0 D0 E0 P0pp Q0pp D0pp P1 Q1 Dp1 Ep1

/--
The character-product collapse on the ambient index type `AmbientIndex` of the Section 7
estimates, obtained from the split form through `cleanKAmbientSplitEquivAmbient`.
-/
theorem avg_ambientIndex_section7CleanKCharacterBlocks_eq_indicators
    {V : Type*} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (B : Pairing V) (hB : PairingOrthogonal B)
    (g rRows v d0Left d0Right delta1 deltaTail omega1 omega2 gamma gammaBar w
      sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a psi7b : ℕ)
    (hpsi : psi7a = d0Left)
    (A1 Y1 Z1 D1 : Fin sigma1 → V) (A2 Y2 D2 : Fin sigma2 → V)
    (A3 Z3 D3 : Fin sigma3 → V) (A4 D4 : Fin sigma4 → V)
    (Y5 Z5 D5 : Fin phi5 → V) (Y6 D6 : Fin phi6 → V)
    (P0 Q0 Z0 D0 E0 : Fin psi7a → V) (P0pp Q0pp D0pp : Fin d0Right → V)
    (P1 Q1 Dp1 Ep1 : Fin delta1 → V) :
    Probability.avg
        (fun x :
            AmbientIndex g rRows v d0Left d0Right delta1 deltaTail omega1 omega2
                gamma gammaBar w sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a
                psi7b → V =>
          let live :
              CleanKVariableIndex sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a
                d0Right delta1 → V :=
            fun i =>
              x (cleanKAmbientSplitEquivAmbient g rRows v d0Left d0Right delta1
                deltaTail omega1 omega2 gamma gammaBar w sigma1 sigma2 sigma3
                sigma4 phi5 phi6 psi7a psi7b hpsi (Sum.inr i))
          let blocks :=
            cleanKVariableAssignmentEquiv V sigma1 sigma2 sigma3 sigma4 phi5
              phi6 psi7a d0Right delta1 live
          section7AYZCharacterBlock B A1 Y1 Z1 D1 A2 Y2 D2 A3 Z3 D3 A4 D4
              Y5 Z5 D5 Y6 D6
              blocks.1.a1 blocks.1.y1 blocks.1.z1 blocks.1.a2 blocks.1.y2
              blocks.1.a3 blocks.1.z3 blocks.1.a4 blocks.1.y5 blocks.1.z5
              blocks.1.y6 *
            section7PQCharacterBlock B P0 Q0 Z0 D0 E0 P0pp Q0pp D0pp P1 Q1
              Dp1 Ep1
              blocks.2.p0 blocks.2.q0 blocks.2.z0 blocks.2.p0pp blocks.2.q0pp
              blocks.2.p1 blocks.2.q1) =
      section7AYZIndicator A1 Y1 Z1 D1 A2 Y2 D2 A3 Z3 D3 A4 D4 Y5 Z5 D5 Y6 D6 *
        section7PQIndicator P0 Q0 Z0 D0 E0 P0pp Q0pp D0pp P1 Q1 Dp1 Ep1 := by
  let F :
      (CleanKVariableIndex sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a
          d0Right delta1 → V) → ℝ :=
    fun live =>
      let blocks :=
        cleanKVariableAssignmentEquiv V sigma1 sigma2 sigma3 sigma4 phi5 phi6
          psi7a d0Right delta1 live
      section7AYZCharacterBlock B A1 Y1 Z1 D1 A2 Y2 D2 A3 Z3 D3 A4 D4
          Y5 Z5 D5 Y6 D6
          blocks.1.a1 blocks.1.y1 blocks.1.z1 blocks.1.a2 blocks.1.y2
          blocks.1.a3 blocks.1.z3 blocks.1.a4 blocks.1.y5 blocks.1.z5
          blocks.1.y6 *
        section7PQCharacterBlock B P0 Q0 Z0 D0 E0 P0pp Q0pp D0pp P1 Q1 Dp1
          Ep1
          blocks.2.p0 blocks.2.q0 blocks.2.z0 blocks.2.p0pp blocks.2.q0pp
          blocks.2.p1 blocks.2.q1
  change Probability.avg
      (fun x :
          AmbientIndex g rRows v d0Left d0Right delta1 deltaTail omega1 omega2
              gamma gammaBar w sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a
              psi7b → V =>
        F
          (fun i =>
            x (cleanKAmbientSplitEquivAmbient g rRows v d0Left d0Right delta1
              deltaTail omega1 omega2 gamma gammaBar w sigma1 sigma2 sigma3
              sigma4 phi5 phi6 psi7a psi7b hpsi (Sum.inr i)))) = _
  refine (avg_ambientIndex_cleanKLiveFunction_eq_avg_live
    g rRows v d0Left d0Right delta1 deltaTail omega1 omega2 gamma gammaBar w
    sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a psi7b hpsi F).trans ?_
  exact avg_cleanKVariableAssignment_section7CleanKCharacterBlocks_eq_indicators
    B hB sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1
    A1 Y1 Z1 D1 A2 Y2 D2 A3 Z3 D3 A4 D4 Y5 Z5 D5 Y6 D6
    P0 Q0 Z0 D0 E0 P0pp Q0pp D0pp P1 Q1 Dp1 Ep1

/--
The product of the `A, Y, Z` and `P, Q` character blocks of Section 7, as a function of one
assignment on `CleanKVariableIndex`. This is the expression that appears once the four Fourier
expansions are written in the frequency blocks of the live coordinates.
-/
def cleanKCharacterProduct
    {V : Type*} [AddCommGroup V] [Module F2 V] (B : Pairing V)
    {sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 : ℕ}
    (A1 Y1 Z1 D1 : Fin sigma1 → V) (A2 Y2 D2 : Fin sigma2 → V)
    (A3 Z3 D3 : Fin sigma3 → V) (A4 D4 : Fin sigma4 → V)
    (Y5 Z5 D5 : Fin phi5 → V) (Y6 D6 : Fin phi6 → V)
    (P0 Q0 Z0 D0 E0 : Fin psi7a → V) (P0pp Q0pp D0pp : Fin d0Right → V)
    (P1 Q1 Dp1 Ep1 : Fin delta1 → V)
    (live :
      CleanKVariableIndex sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a
        d0Right delta1 → V) : ℝ :=
  let blocks :=
    cleanKVariableAssignmentEquiv V sigma1 sigma2 sigma3 sigma4 phi5 phi6
      psi7a d0Right delta1 live
  section7AYZCharacterBlock B A1 Y1 Z1 D1 A2 Y2 D2 A3 Z3 D3 A4 D4
      Y5 Z5 D5 Y6 D6
      blocks.1.a1 blocks.1.y1 blocks.1.z1 blocks.1.a2 blocks.1.y2
      blocks.1.a3 blocks.1.z3 blocks.1.a4 blocks.1.y5 blocks.1.z5 blocks.1.y6 *
    section7PQCharacterBlock B P0 Q0 Z0 D0 E0 P0pp Q0pp D0pp P1 Q1 Dp1 Ep1
      blocks.2.p0 blocks.2.q0 blocks.2.z0 blocks.2.p0pp blocks.2.q0pp
      blocks.2.p1 blocks.2.q1

/-- The product `section7AYZIndicator · section7PQIndicator` of the indicators to which the
Section 7 character blocks average. -/
def cleanKIndicatorProduct
    {V : Type*} [DecidableEq V] [AddCommGroup V] [Module F2 V]
    {sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 : ℕ}
    (A1 Y1 Z1 D1 : Fin sigma1 → V) (A2 Y2 D2 : Fin sigma2 → V)
    (A3 Z3 D3 : Fin sigma3 → V) (A4 D4 : Fin sigma4 → V)
    (Y5 Z5 D5 : Fin phi5 → V) (Y6 D6 : Fin phi6 → V)
    (P0 Q0 Z0 D0 E0 : Fin psi7a → V) (P0pp Q0pp D0pp : Fin d0Right → V)
    (P1 Q1 Dp1 Ep1 : Fin delta1 → V) : ℝ :=
  section7AYZIndicator A1 Y1 Z1 D1 A2 Y2 D2 A3 Z3 D3 A4 D4 Y5 Z5 D5 Y6 D6 *
    section7PQIndicator P0 Q0 Z0 D0 E0 P0pp Q0pp D0pp P1 Q1 Dp1 Ep1

/--
The frequency tuple on `CleanKVariableIndex` assembled from the Section 7 block frequencies. For
example, the `(a+y+z)₁` block contributes `D1` to the `a1`, `y1` and `z1` coordinates, and `p0`
receives `P0 + D0 + E0`.
-/
def cleanKCharacterFrequency
    {V : Type*} [AddCommGroup V]
    {sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 : ℕ}
    (A1 Y1 Z1 D1 : Fin sigma1 → V) (A2 Y2 D2 : Fin sigma2 → V)
    (A3 Z3 D3 : Fin sigma3 → V) (A4 D4 : Fin sigma4 → V)
    (Y5 Z5 D5 : Fin phi5 → V) (Y6 D6 : Fin phi6 → V)
    (P0 Q0 Z0 D0 E0 : Fin psi7a → V) (P0pp Q0pp D0pp : Fin d0Right → V)
    (P1 Q1 Dp1 Ep1 : Fin delta1 → V) :
    CleanKVariableIndex sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right
      delta1 → V :=
  (cleanKVariableAssignmentEquiv V sigma1 sigma2 sigma3 sigma4 phi5 phi6
    psi7a d0Right delta1).symm
    ({
      a1 := fun i => A1 i + D1 i
      y1 := fun i => Y1 i + D1 i
      z1 := fun i => Z1 i + D1 i
      a2 := fun i => A2 i + D2 i
      y2 := fun i => Y2 i + D2 i
      a3 := fun i => A3 i + D3 i
      z3 := fun i => Z3 i + D3 i
      a4 := fun i => A4 i + D4 i
      y5 := fun i => Y5 i + D5 i
      z5 := fun i => Z5 i + D5 i
      y6 := fun i => Y6 i + D6 i },
    {
      p0 := fun i => P0 i + D0 i + E0 i
      q0 := fun i => Q0 i + D0 i
      z0 := fun i => Z0 i + E0 i
      p0pp := fun i => P0pp i + D0pp i
      q0pp := fun i => Q0pp i + D0pp i
      p1 := fun i => P1 i + Dp1 i + Ep1 i
      q1 := fun i => Q1 i + Dp1 i })

/--
Blockwise extensionality for `cleanKCharacterFrequency`: a frequency tuple equals it as soon as
each block agrees. This is how the frequency hypothesis `hfreq` of the Section 7 Fourier collapse
is proved from explicit coordinate maps for `K₁, …, K₄`.
-/
theorem cleanKCharacterFrequency_eq_of_block_eq
    {V : Type*} [AddCommGroup V]
    {sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 : ℕ}
    {T :
      CleanKVariableIndex sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right
        delta1 → V}
    (A1 Y1 Z1 D1 : Fin sigma1 → V) (A2 Y2 D2 : Fin sigma2 → V)
    (A3 Z3 D3 : Fin sigma3 → V) (A4 D4 : Fin sigma4 → V)
    (Y5 Z5 D5 : Fin phi5 → V) (Y6 D6 : Fin phi6 → V)
    (P0 Q0 Z0 D0 E0 : Fin psi7a → V) (P0pp Q0pp D0pp : Fin d0Right → V)
    (P1 Q1 Dp1 Ep1 : Fin delta1 → V)
    (hA1 : ∀ i, T (Sum.inl (cleanKAYZ_A1Index i)) = A1 i + D1 i)
    (hY1 : ∀ i, T (Sum.inl (cleanKAYZ_Y1Index i)) = Y1 i + D1 i)
    (hZ1 : ∀ i, T (Sum.inl (cleanKAYZ_Z1Index i)) = Z1 i + D1 i)
    (hA2 : ∀ i, T (Sum.inl (cleanKAYZ_A2Index i)) = A2 i + D2 i)
    (hY2 : ∀ i, T (Sum.inl (cleanKAYZ_Y2Index i)) = Y2 i + D2 i)
    (hA3 : ∀ i, T (Sum.inl (cleanKAYZ_A3Index i)) = A3 i + D3 i)
    (hZ3 : ∀ i, T (Sum.inl (cleanKAYZ_Z3Index i)) = Z3 i + D3 i)
    (hA4 : ∀ i, T (Sum.inl (cleanKAYZ_A4Index i)) = A4 i + D4 i)
    (hY5 : ∀ i, T (Sum.inl (cleanKAYZ_Y5Index i)) = Y5 i + D5 i)
    (hZ5 : ∀ i, T (Sum.inl (cleanKAYZ_Z5Index i)) = Z5 i + D5 i)
    (hY6 : ∀ i, T (Sum.inl (cleanKAYZ_Y6Index i)) = Y6 i + D6 i)
    (hP0 : ∀ i, T (Sum.inr (cleanKPQ_P0Index i)) = P0 i + D0 i + E0 i)
    (hQ0 : ∀ i, T (Sum.inr (cleanKPQ_Q0Index i)) = Q0 i + D0 i)
    (hZ0 : ∀ i, T (Sum.inr (cleanKPQ_Z0Index i)) = Z0 i + E0 i)
    (hP0pp : ∀ i, T (Sum.inr (cleanKPQ_P0ppIndex i)) = P0pp i + D0pp i)
    (hQ0pp : ∀ i, T (Sum.inr (cleanKPQ_Q0ppIndex i)) = Q0pp i + D0pp i)
    (hP1 : ∀ i, T (Sum.inr (cleanKPQ_P1Index i)) = P1 i + Dp1 i + Ep1 i)
    (hQ1 : ∀ i, T (Sum.inr (cleanKPQ_Q1Index i)) = Q1 i + Dp1 i) :
    T =
      cleanKCharacterFrequency A1 Y1 Z1 D1 A2 Y2 D2 A3 Z3 D3 A4 D4
        Y5 Z5 D5 Y6 D6 P0 Q0 Z0 D0 E0 P0pp Q0pp D0pp P1 Q1 Dp1 Ep1 := by
  funext idx
  rcases idx with ayz | pq
  · have hayz :
        (fun x :
            CleanKAYZIndex sigma1 sigma2 sigma3 sigma4 phi5 phi6 =>
          T (Sum.inl x)) =
          fun x =>
            cleanKCharacterFrequency A1 Y1 Z1 D1 A2 Y2 D2 A3 Z3 D3 A4 D4
              Y5 Z5 D5 Y6 D6 P0 Q0 Z0 D0 E0 P0pp Q0pp D0pp P1 Q1 Dp1 Ep1
              (Sum.inl x) := by
      apply cleanKAYZ_function_ext <;> intro i
      · change T (Sum.inl (cleanKAYZ_A1Index i)) = A1 i + D1 i
        exact hA1 i
      · change T (Sum.inl (cleanKAYZ_Y1Index i)) = Y1 i + D1 i
        exact hY1 i
      · change T (Sum.inl (cleanKAYZ_Z1Index i)) = Z1 i + D1 i
        exact hZ1 i
      · change T (Sum.inl (cleanKAYZ_A2Index i)) = A2 i + D2 i
        exact hA2 i
      · change T (Sum.inl (cleanKAYZ_Y2Index i)) = Y2 i + D2 i
        exact hY2 i
      · change T (Sum.inl (cleanKAYZ_A3Index i)) = A3 i + D3 i
        exact hA3 i
      · change T (Sum.inl (cleanKAYZ_Z3Index i)) = Z3 i + D3 i
        exact hZ3 i
      · change T (Sum.inl (cleanKAYZ_A4Index i)) = A4 i + D4 i
        exact hA4 i
      · change T (Sum.inl (cleanKAYZ_Y5Index i)) = Y5 i + D5 i
        exact hY5 i
      · change T (Sum.inl (cleanKAYZ_Z5Index i)) = Z5 i + D5 i
        exact hZ5 i
      · change T (Sum.inl (cleanKAYZ_Y6Index i)) = Y6 i + D6 i
        exact hY6 i
    exact congrFun hayz ayz
  · have hpq :
        (fun x : CleanKPQIndex psi7a d0Right delta1 => T (Sum.inr x)) =
          fun x =>
            cleanKCharacterFrequency A1 Y1 Z1 D1 A2 Y2 D2 A3 Z3 D3 A4 D4
              Y5 Z5 D5 Y6 D6 P0 Q0 Z0 D0 E0 P0pp Q0pp D0pp P1 Q1 Dp1 Ep1
              (Sum.inr x) := by
      apply cleanKPQ_function_ext <;> intro i
      · change T (Sum.inr (cleanKPQ_P0Index i)) = P0 i + D0 i + E0 i
        exact hP0 i
      · change T (Sum.inr (cleanKPQ_Q0Index i)) = Q0 i + D0 i
        exact hQ0 i
      · change T (Sum.inr (cleanKPQ_Z0Index i)) = Z0 i + E0 i
        exact hZ0 i
      · change T (Sum.inr (cleanKPQ_P0ppIndex i)) = P0pp i + D0pp i
        exact hP0pp i
      · change T (Sum.inr (cleanKPQ_Q0ppIndex i)) = Q0pp i + D0pp i
        exact hQ0pp i
      · change T (Sum.inr (cleanKPQ_P1Index i)) = P1 i + Dp1 i + Ep1 i
        exact hP1 i
      · change T (Sum.inr (cleanKPQ_Q1Index i)) = Q1 i + Dp1 i
        exact hQ1 i
    exact congrFun hpq pq

/--
`cleanKCharacterProduct` is the tuple character `hCharacter` at the frequency
`cleanKCharacterFrequency`.
-/
theorem cleanKCharacterProduct_eq_hCharacter_cleanKCharacterFrequency
    {V : Type*} [AddCommGroup V] [Module F2 V] (B : Pairing V)
    {sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 : ℕ}
    (A1 Y1 Z1 D1 : Fin sigma1 → V) (A2 Y2 D2 : Fin sigma2 → V)
    (A3 Z3 D3 : Fin sigma3 → V) (A4 D4 : Fin sigma4 → V)
    (Y5 Z5 D5 : Fin phi5 → V) (Y6 D6 : Fin phi6 → V)
    (P0 Q0 Z0 D0 E0 : Fin psi7a → V) (P0pp Q0pp D0pp : Fin d0Right → V)
    (P1 Q1 Dp1 Ep1 : Fin delta1 → V)
    (live :
      CleanKVariableIndex sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a
        d0Right delta1 → V) :
    cleanKCharacterProduct B A1 Y1 Z1 D1 A2 Y2 D2 A3 Z3 D3 A4 D4 Y5 Z5 D5
        Y6 D6 P0 Q0 Z0 D0 E0 P0pp Q0pp D0pp P1 Q1 Dp1 Ep1 live =
      hCharacter B
        (cleanKCharacterFrequency A1 Y1 Z1 D1 A2 Y2 D2 A3 Z3 D3 A4 D4
          Y5 Z5 D5 Y6 D6 P0 Q0 Z0 D0 E0 P0pp Q0pp D0pp P1 Q1 Dp1 Ep1)
        live := by
  classical
  unfold cleanKCharacterProduct cleanKCharacterFrequency section7AYZCharacterBlock
    section7PQCharacterBlock section7ThreeSumTwoSumCharacterBlock
    section7TwoSumPairCharacterBlock section7ThreeSumCharacterBlock
    section7TwoSumCharacterBlock section7PairCharacterBlock
    section7Delta0PrimeCharacterBlock section7Delta0DoublePrimeCharacterBlock
    section7Delta1CharacterBlock
  simp [cleanKVariableAssignmentEquiv, cleanKAYZAssignmentEquiv,
    cleanKPQAssignmentEquiv, hCharacter, CleanKVariableIndex, CleanKAYZIndex,
    CleanKPQIndex, ThriceIndex, TwiceIndex, cleanKAYZ_A1Index, cleanKAYZ_Y1Index,
    cleanKAYZ_Z1Index, cleanKAYZ_A2Index, cleanKAYZ_Y2Index, cleanKAYZ_A3Index,
    cleanKAYZ_Z3Index, cleanKAYZ_A4Index, cleanKAYZ_Y5Index, cleanKAYZ_Z5Index,
    cleanKAYZ_Y6Index, cleanKPQ_P0Index, cleanKPQ_Q0Index, cleanKPQ_Z0Index,
    cleanKPQ_P0ppIndex, cleanKPQ_Q0ppIndex, cleanKPQ_P1Index, cleanKPQ_Q1Index,
    Finset.prod_mul_distrib, walsh_add_right, walsh_add_left]
  ring_nf

/--
The indicator product `cleanKIndicatorProduct` has absolute value at most one.
-/
theorem abs_cleanKIndicatorProduct_le_one
    {V : Type*} [DecidableEq V] [AddCommGroup V] [Module F2 V]
    {sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 : ℕ}
    (A1 Y1 Z1 D1 : Fin sigma1 → V) (A2 Y2 D2 : Fin sigma2 → V)
    (A3 Z3 D3 : Fin sigma3 → V) (A4 D4 : Fin sigma4 → V)
    (Y5 Z5 D5 : Fin phi5 → V) (Y6 D6 : Fin phi6 → V)
    (P0 Q0 Z0 D0 E0 : Fin psi7a → V) (P0pp Q0pp D0pp : Fin d0Right → V)
    (P1 Q1 Dp1 Ep1 : Fin delta1 → V) :
    |cleanKIndicatorProduct A1 Y1 Z1 D1 A2 Y2 D2 A3 Z3 D3 A4 D4 Y5 Z5 D5
        Y6 D6 P0 Q0 Z0 D0 E0 P0pp Q0pp D0pp P1 Q1 Dp1 Ep1| ≤ 1 := by
  unfold cleanKIndicatorProduct
  exact abs_section7_cleanK_indicator_product_le_one A1 Y1 Z1 D1 A2 Y2 D2
    A3 Z3 D3 A4 D4 Y5 Z5 D5 Y6 D6 P0 Q0 Z0 D0 E0 P0pp Q0pp D0pp P1 Q1 Dp1 Ep1

/--
Weighted-sum form of the character collapse: for an orthogonal pairing, the average over
assignments on `CleanKVariableIndex` of `∑_freq coeff freq · cleanKCharacterProduct …` equals
`∑_freq coeff freq · cleanKIndicatorProduct …`. This is the shape of a product of four Fourier
expansions after it is multiplied out.
-/
theorem avg_cleanKVariableAssignment_sum_cleanKCharacterProduct_eq_sum_indicatorProduct
    {Freq V : Type*} [Fintype Freq]
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (B : Pairing V) (hB : PairingOrthogonal B)
    {sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 : ℕ}
    (coeff : Freq → ℝ)
    (A1 Y1 Z1 D1 : Freq → Fin sigma1 → V)
    (A2 Y2 D2 : Freq → Fin sigma2 → V)
    (A3 Z3 D3 : Freq → Fin sigma3 → V)
    (A4 D4 : Freq → Fin sigma4 → V)
    (Y5 Z5 D5 : Freq → Fin phi5 → V)
    (Y6 D6 : Freq → Fin phi6 → V)
    (P0 Q0 Z0 D0 E0 : Freq → Fin psi7a → V)
    (P0pp Q0pp D0pp : Freq → Fin d0Right → V)
    (P1 Q1 Dp1 Ep1 : Freq → Fin delta1 → V) :
    Probability.avg
        (fun live :
            CleanKVariableIndex sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a
                d0Right delta1 → V =>
          ∑ freq : Freq,
            coeff freq *
              cleanKCharacterProduct B
                (A1 freq) (Y1 freq) (Z1 freq) (D1 freq)
                (A2 freq) (Y2 freq) (D2 freq)
                (A3 freq) (Z3 freq) (D3 freq)
                (A4 freq) (D4 freq)
                (Y5 freq) (Z5 freq) (D5 freq)
                (Y6 freq) (D6 freq)
                (P0 freq) (Q0 freq) (Z0 freq) (D0 freq) (E0 freq)
                (P0pp freq) (Q0pp freq) (D0pp freq)
                (P1 freq) (Q1 freq) (Dp1 freq) (Ep1 freq)
                live) =
      ∑ freq : Freq,
        coeff freq *
          cleanKIndicatorProduct
            (A1 freq) (Y1 freq) (Z1 freq) (D1 freq)
            (A2 freq) (Y2 freq) (D2 freq)
            (A3 freq) (Z3 freq) (D3 freq)
            (A4 freq) (D4 freq)
            (Y5 freq) (Z5 freq) (D5 freq)
            (Y6 freq) (D6 freq)
            (P0 freq) (Q0 freq) (Z0 freq) (D0 freq) (E0 freq)
            (P0pp freq) (Q0pp freq) (D0pp freq)
            (P1 freq) (Q1 freq) (Dp1 freq) (Ep1 freq) := by
  rw [Probability.avg_sum_comm]
  apply Finset.sum_congr rfl
  intro freq _
  rw [Probability.avg_mul_left]
  unfold cleanKCharacterProduct cleanKIndicatorProduct
  rw [avg_cleanKVariableAssignment_section7CleanKCharacterBlocks_eq_indicators
    B hB sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1
    (A1 freq) (Y1 freq) (Z1 freq) (D1 freq)
    (A2 freq) (Y2 freq) (D2 freq)
    (A3 freq) (Z3 freq) (D3 freq)
    (A4 freq) (D4 freq)
    (Y5 freq) (Z5 freq) (D5 freq)
    (Y6 freq) (D6 freq)
    (P0 freq) (Q0 freq) (Z0 freq) (D0 freq) (E0 freq)
    (P0pp freq) (Q0pp freq) (D0pp freq)
    (P1 freq) (Q1 freq) (Dp1 freq) (Ep1 freq)]

/--
`avg_cleanKVariableAssignment_sum_cleanKCharacterProduct_eq_sum_indicatorProduct` for functions
on `AmbientIndex` that depend only on the live coordinates: the static coordinates average out.
-/
theorem avg_ambientIndex_sum_cleanKCharacterProduct_eq_sum_indicatorProduct
    {Freq V : Type*} [Fintype Freq]
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (B : Pairing V) (hB : PairingOrthogonal B)
    (g rRows v d0Left d0Right delta1 deltaTail omega1 omega2 gamma gammaBar w
      sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a psi7b : ℕ)
    (hpsi : psi7a = d0Left)
    (coeff : Freq → ℝ)
    (A1 Y1 Z1 D1 : Freq → Fin sigma1 → V)
    (A2 Y2 D2 : Freq → Fin sigma2 → V)
    (A3 Z3 D3 : Freq → Fin sigma3 → V)
    (A4 D4 : Freq → Fin sigma4 → V)
    (Y5 Z5 D5 : Freq → Fin phi5 → V)
    (Y6 D6 : Freq → Fin phi6 → V)
    (P0 Q0 Z0 D0 E0 : Freq → Fin psi7a → V)
    (P0pp Q0pp D0pp : Freq → Fin d0Right → V)
    (P1 Q1 Dp1 Ep1 : Freq → Fin delta1 → V) :
    Probability.avg
        (fun x :
            AmbientIndex g rRows v d0Left d0Right delta1 deltaTail omega1 omega2
                gamma gammaBar w sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a
                psi7b → V =>
          ∑ freq : Freq,
            coeff freq *
              cleanKCharacterProduct B
                (A1 freq) (Y1 freq) (Z1 freq) (D1 freq)
                (A2 freq) (Y2 freq) (D2 freq)
                (A3 freq) (Z3 freq) (D3 freq)
                (A4 freq) (D4 freq)
                (Y5 freq) (Z5 freq) (D5 freq)
                (Y6 freq) (D6 freq)
                (P0 freq) (Q0 freq) (Z0 freq) (D0 freq) (E0 freq)
                (P0pp freq) (Q0pp freq) (D0pp freq)
                (P1 freq) (Q1 freq) (Dp1 freq) (Ep1 freq)
                (fun i =>
                  x (cleanKAmbientSplitEquivAmbient g rRows v d0Left d0Right
                    delta1 deltaTail omega1 omega2 gamma gammaBar w sigma1
                    sigma2 sigma3 sigma4 phi5 phi6 psi7a psi7b hpsi
                    (Sum.inr i)))) =
      ∑ freq : Freq,
        coeff freq *
          cleanKIndicatorProduct
            (A1 freq) (Y1 freq) (Z1 freq) (D1 freq)
            (A2 freq) (Y2 freq) (D2 freq)
            (A3 freq) (Z3 freq) (D3 freq)
            (A4 freq) (D4 freq)
            (Y5 freq) (Z5 freq) (D5 freq)
            (Y6 freq) (D6 freq)
            (P0 freq) (Q0 freq) (Z0 freq) (D0 freq) (E0 freq)
            (P0pp freq) (Q0pp freq) (D0pp freq)
            (P1 freq) (Q1 freq) (Dp1 freq) (Ep1 freq) := by
  let F :
      (CleanKVariableIndex sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a
          d0Right delta1 → V) → ℝ :=
    fun live =>
      ∑ freq : Freq,
        coeff freq *
          cleanKCharacterProduct B
            (A1 freq) (Y1 freq) (Z1 freq) (D1 freq)
            (A2 freq) (Y2 freq) (D2 freq)
            (A3 freq) (Z3 freq) (D3 freq)
            (A4 freq) (D4 freq)
            (Y5 freq) (Z5 freq) (D5 freq)
            (Y6 freq) (D6 freq)
            (P0 freq) (Q0 freq) (Z0 freq) (D0 freq) (E0 freq)
            (P0pp freq) (Q0pp freq) (D0pp freq)
            (P1 freq) (Q1 freq) (Dp1 freq) (Ep1 freq)
            live
  change Probability.avg
      (fun x :
          AmbientIndex g rRows v d0Left d0Right delta1 deltaTail omega1 omega2
              gamma gammaBar w sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a
              psi7b → V =>
        F
          (fun i =>
            x (cleanKAmbientSplitEquivAmbient g rRows v d0Left d0Right delta1
              deltaTail omega1 omega2 gamma gammaBar w sigma1 sigma2 sigma3
              sigma4 phi5 phi6 psi7a psi7b hpsi (Sum.inr i)))) = _
  refine (avg_ambientIndex_cleanKLiveFunction_eq_avg_live
    g rRows v d0Left d0Right delta1 deltaTail omega1 omega2 gamma gammaBar w
    sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a psi7b hpsi F).trans ?_
  exact avg_cleanKVariableAssignment_sum_cleanKCharacterProduct_eq_sum_indicatorProduct
    B hB coeff A1 Y1 Z1 D1 A2 Y2 D2 A3 Z3 D3 A4 D4 Y5 Z5 D5 Y6 D6
    P0 Q0 Z0 D0 E0 P0pp Q0pp D0pp P1 Q1 Dp1 Ep1

/--
For an orthogonal pairing, the average of the tuple character `hCharacter` at
`cleanKCharacterFrequency` over assignments on `CleanKVariableIndex` is `cleanKIndicatorProduct`.
-/
theorem avg_cleanKVariableAssignment_hCharacter_cleanKCharacterFrequency_eq_indicatorProduct
    {V : Type*} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (B : Pairing V) (hB : PairingOrthogonal B)
    {sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 : ℕ}
    (A1 Y1 Z1 D1 : Fin sigma1 → V) (A2 Y2 D2 : Fin sigma2 → V)
    (A3 Z3 D3 : Fin sigma3 → V) (A4 D4 : Fin sigma4 → V)
    (Y5 Z5 D5 : Fin phi5 → V) (Y6 D6 : Fin phi6 → V)
    (P0 Q0 Z0 D0 E0 : Fin psi7a → V) (P0pp Q0pp D0pp : Fin d0Right → V)
    (P1 Q1 Dp1 Ep1 : Fin delta1 → V) :
    Probability.avg
        (fun live :
            CleanKVariableIndex sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a
                d0Right delta1 → V =>
          hCharacter B
            (cleanKCharacterFrequency A1 Y1 Z1 D1 A2 Y2 D2 A3 Z3 D3
              A4 D4 Y5 Z5 D5 Y6 D6 P0 Q0 Z0 D0 E0 P0pp Q0pp D0pp
              P1 Q1 Dp1 Ep1)
            live) =
      cleanKIndicatorProduct A1 Y1 Z1 D1 A2 Y2 D2 A3 Z3 D3 A4 D4 Y5 Z5 D5
        Y6 D6 P0 Q0 Z0 D0 E0 P0pp Q0pp D0pp P1 Q1 Dp1 Ep1 := by
  calc
    Probability.avg
        (fun live :
            CleanKVariableIndex sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a
                d0Right delta1 → V =>
          hCharacter B
            (cleanKCharacterFrequency A1 Y1 Z1 D1 A2 Y2 D2 A3 Z3 D3
              A4 D4 Y5 Z5 D5 Y6 D6 P0 Q0 Z0 D0 E0 P0pp Q0pp D0pp
              P1 Q1 Dp1 Ep1)
            live) =
        Probability.avg
          (fun live :
              CleanKVariableIndex sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a
                  d0Right delta1 → V =>
            cleanKCharacterProduct B A1 Y1 Z1 D1 A2 Y2 D2 A3 Z3 D3 A4 D4
              Y5 Z5 D5 Y6 D6 P0 Q0 Z0 D0 E0 P0pp Q0pp D0pp P1 Q1 Dp1 Ep1
              live) := by
      unfold Probability.avg
      apply congrArg
        (fun s : ℝ =>
          s / ↑(Fintype.card
            (CleanKVariableIndex sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a
              d0Right delta1 → V)))
      apply Finset.sum_congr rfl
      intro live _
      rw [← cleanKCharacterProduct_eq_hCharacter_cleanKCharacterFrequency
        B A1 Y1 Z1 D1 A2 Y2 D2 A3 Z3 D3 A4 D4 Y5 Z5 D5 Y6 D6 P0 Q0 Z0
        D0 E0 P0pp Q0pp D0pp P1 Q1 Dp1 Ep1 live]
    _ = cleanKIndicatorProduct A1 Y1 Z1 D1 A2 Y2 D2 A3 Z3 D3 A4 D4
        Y5 Z5 D5 Y6 D6 P0 Q0 Z0 D0 E0 P0pp Q0pp D0pp P1 Q1 Dp1 Ep1 := by
      unfold cleanKCharacterProduct cleanKIndicatorProduct
      rw [avg_cleanKVariableAssignment_section7CleanKCharacterBlocks_eq_indicators
        B hB sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1
        A1 Y1 Z1 D1 A2 Y2 D2 A3 Z3 D3 A4 D4 Y5 Z5 D5 Y6 D6 P0 Q0 Z0
        D0 E0 P0pp Q0pp D0pp P1 Q1 Dp1 Ep1]

/--
For an orthogonal pairing, `cleanKIndicatorProduct` is `1` if `cleanKCharacterFrequency` is zero
and `0` otherwise.
-/
theorem cleanKIndicatorProduct_eq_if_cleanKCharacterFrequency_eq_zero
    {V : Type*} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (B : Pairing V) (hB : PairingOrthogonal B)
    {sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 : ℕ}
    (A1 Y1 Z1 D1 : Fin sigma1 → V) (A2 Y2 D2 : Fin sigma2 → V)
    (A3 Z3 D3 : Fin sigma3 → V) (A4 D4 : Fin sigma4 → V)
    (Y5 Z5 D5 : Fin phi5 → V) (Y6 D6 : Fin phi6 → V)
    (P0 Q0 Z0 D0 E0 : Fin psi7a → V) (P0pp Q0pp D0pp : Fin d0Right → V)
    (P1 Q1 Dp1 Ep1 : Fin delta1 → V) :
    cleanKIndicatorProduct A1 Y1 Z1 D1 A2 Y2 D2 A3 Z3 D3 A4 D4 Y5 Z5 D5
        Y6 D6 P0 Q0 Z0 D0 E0 P0pp Q0pp D0pp P1 Q1 Dp1 Ep1 =
      if ∀ i,
          cleanKCharacterFrequency A1 Y1 Z1 D1 A2 Y2 D2 A3 Z3 D3 A4 D4
              Y5 Z5 D5 Y6 D6 P0 Q0 Z0 D0 E0 P0pp Q0pp D0pp P1 Q1 Dp1 Ep1 i =
            0 then
        1
      else
        0 := by
  have h :=
    avg_cleanKVariableAssignment_hCharacter_cleanKCharacterFrequency_eq_indicatorProduct
      B hB A1 Y1 Z1 D1 A2 Y2 D2 A3 Z3 D3 A4 D4 Y5 Z5 D5 Y6 D6 P0 Q0 Z0
      D0 E0 P0pp Q0pp D0pp P1 Q1 Dp1 Ep1
  rw [avg_hCharacter_eq_if_forall_eq_zero B hB
    (cleanKCharacterFrequency A1 Y1 Z1 D1 A2 Y2 D2 A3 Z3 D3 A4 D4
      Y5 Z5 D5 Y6 D6 P0 Q0 Z0 D0 E0 P0pp Q0pp D0pp P1 Q1 Dp1 Ep1)] at h
  exact h.symm

/--
`avg_cleanKVariableAssignment_hCharacter_cleanKCharacterFrequency_eq_indicatorProduct` on the
ambient index type `AmbientIndex`.
-/
theorem avg_ambientIndex_hCharacter_cleanKCharacterFrequency_eq_indicatorProduct
    {V : Type*} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (B : Pairing V) (hB : PairingOrthogonal B)
    (g rRows v d0Left d0Right delta1 deltaTail omega1 omega2 gamma gammaBar w
      sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a psi7b : ℕ)
    (hpsi : psi7a = d0Left)
    (A1 Y1 Z1 D1 : Fin sigma1 → V) (A2 Y2 D2 : Fin sigma2 → V)
    (A3 Z3 D3 : Fin sigma3 → V) (A4 D4 : Fin sigma4 → V)
    (Y5 Z5 D5 : Fin phi5 → V) (Y6 D6 : Fin phi6 → V)
    (P0 Q0 Z0 D0 E0 : Fin psi7a → V) (P0pp Q0pp D0pp : Fin d0Right → V)
    (P1 Q1 Dp1 Ep1 : Fin delta1 → V) :
    Probability.avg
        (fun x :
            AmbientIndex g rRows v d0Left d0Right delta1 deltaTail omega1 omega2
                gamma gammaBar w sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a
                psi7b → V =>
          hCharacter B
            (cleanKCharacterFrequency A1 Y1 Z1 D1 A2 Y2 D2 A3 Z3 D3
              A4 D4 Y5 Z5 D5 Y6 D6 P0 Q0 Z0 D0 E0 P0pp Q0pp D0pp
              P1 Q1 Dp1 Ep1)
            (fun i =>
              x (cleanKAmbientSplitEquivAmbient g rRows v d0Left d0Right
                delta1 deltaTail omega1 omega2 gamma gammaBar w sigma1 sigma2
                sigma3 sigma4 phi5 phi6 psi7a psi7b hpsi (Sum.inr i)))) =
      cleanKIndicatorProduct A1 Y1 Z1 D1 A2 Y2 D2 A3 Z3 D3 A4 D4 Y5 Z5 D5
        Y6 D6 P0 Q0 Z0 D0 E0 P0pp Q0pp D0pp P1 Q1 Dp1 Ep1 := by
  let F :
      (CleanKVariableIndex sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a
          d0Right delta1 → V) → ℝ :=
    fun live =>
      hCharacter B
        (cleanKCharacterFrequency A1 Y1 Z1 D1 A2 Y2 D2 A3 Z3 D3 A4 D4
          Y5 Z5 D5 Y6 D6 P0 Q0 Z0 D0 E0 P0pp Q0pp D0pp P1 Q1 Dp1 Ep1)
        live
  change Probability.avg
      (fun x :
          AmbientIndex g rRows v d0Left d0Right delta1 deltaTail omega1 omega2
              gamma gammaBar w sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a
              psi7b → V =>
        F
          (fun i =>
            x (cleanKAmbientSplitEquivAmbient g rRows v d0Left d0Right delta1
              deltaTail omega1 omega2 gamma gammaBar w sigma1 sigma2 sigma3
              sigma4 phi5 phi6 psi7a psi7b hpsi (Sum.inr i)))) = _
  refine (avg_ambientIndex_cleanKLiveFunction_eq_avg_live
    g rRows v d0Left d0Right delta1 deltaTail omega1 omega2 gamma gammaBar w
    sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a psi7b hpsi F).trans ?_
  exact avg_cleanKVariableAssignment_hCharacter_cleanKCharacterFrequency_eq_indicatorProduct
    B hB A1 Y1 Z1 D1 A2 Y2 D2 A3 Z3 D3 A4 D4 Y5 Z5 D5 Y6 D6
    P0 Q0 Z0 D0 E0 P0pp Q0pp D0pp P1 Q1 Dp1 Ep1

/--
Weighted-sum form of
`avg_cleanKVariableAssignment_hCharacter_cleanKCharacterFrequency_eq_indicatorProduct`: the
average of `∑_freq coeff freq · hCharacter (cleanKCharacterFrequency …)` is the same sum with
each character replaced by `cleanKIndicatorProduct`.
-/
theorem avg_cleanKVariableAssignment_sum_hCharacter_cleanKCharacterFrequency_eq_sum_indicatorProduct
    {Freq V : Type*} [Fintype Freq]
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (B : Pairing V) (hB : PairingOrthogonal B)
    {sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 : ℕ}
    (coeff : Freq → ℝ)
    (A1 Y1 Z1 D1 : Freq → Fin sigma1 → V)
    (A2 Y2 D2 : Freq → Fin sigma2 → V)
    (A3 Z3 D3 : Freq → Fin sigma3 → V)
    (A4 D4 : Freq → Fin sigma4 → V)
    (Y5 Z5 D5 : Freq → Fin phi5 → V)
    (Y6 D6 : Freq → Fin phi6 → V)
    (P0 Q0 Z0 D0 E0 : Freq → Fin psi7a → V)
    (P0pp Q0pp D0pp : Freq → Fin d0Right → V)
    (P1 Q1 Dp1 Ep1 : Freq → Fin delta1 → V) :
    Probability.avg
        (fun live :
            CleanKVariableIndex sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a
                d0Right delta1 → V =>
          ∑ freq : Freq,
            coeff freq *
              hCharacter B
                (cleanKCharacterFrequency
                  (A1 freq) (Y1 freq) (Z1 freq) (D1 freq)
                  (A2 freq) (Y2 freq) (D2 freq)
                  (A3 freq) (Z3 freq) (D3 freq)
                  (A4 freq) (D4 freq)
                  (Y5 freq) (Z5 freq) (D5 freq)
                  (Y6 freq) (D6 freq)
                  (P0 freq) (Q0 freq) (Z0 freq) (D0 freq) (E0 freq)
                  (P0pp freq) (Q0pp freq) (D0pp freq)
                  (P1 freq) (Q1 freq) (Dp1 freq) (Ep1 freq))
                live) =
      ∑ freq : Freq,
        coeff freq *
          cleanKIndicatorProduct
            (A1 freq) (Y1 freq) (Z1 freq) (D1 freq)
            (A2 freq) (Y2 freq) (D2 freq)
            (A3 freq) (Z3 freq) (D3 freq)
            (A4 freq) (D4 freq)
            (Y5 freq) (Z5 freq) (D5 freq)
            (Y6 freq) (D6 freq)
            (P0 freq) (Q0 freq) (Z0 freq) (D0 freq) (E0 freq)
            (P0pp freq) (Q0pp freq) (D0pp freq)
            (P1 freq) (Q1 freq) (Dp1 freq) (Ep1 freq) := by
  rw [Probability.avg_sum_comm]
  apply Finset.sum_congr rfl
  intro freq _
  rw [Probability.avg_mul_left]
  rw [avg_cleanKVariableAssignment_hCharacter_cleanKCharacterFrequency_eq_indicatorProduct
    B hB (A1 freq) (Y1 freq) (Z1 freq) (D1 freq)
    (A2 freq) (Y2 freq) (D2 freq)
    (A3 freq) (Z3 freq) (D3 freq)
    (A4 freq) (D4 freq)
    (Y5 freq) (Z5 freq) (D5 freq)
    (Y6 freq) (D6 freq)
    (P0 freq) (Q0 freq) (Z0 freq) (D0 freq) (E0 freq)
    (P0pp freq) (Q0pp freq) (D0pp freq)
    (P1 freq) (Q1 freq) (Dp1 freq) (Ep1 freq)]

/--
Four expanded Fourier combinations collapse to the Section 7 indicator product, provided the
pointwise sum of the four frequencies is `cleanKCharacterFrequency` (hypothesis `hfreq`). This
combines `hCharacterCombination_mul_four` with the paper's orthogonality constraints on the
cleaned `K` variables.
-/
theorem avg_cleanKVariableAssignment_four_hCharacterCombination_eq_sum_indicatorProduct_of_frequency_eq
    {S1 S2 S3 S4 V : Type*}
    [Fintype S1] [Fintype S2] [Fintype S3] [Fintype S4]
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (B : Pairing V) (hB : PairingOrthogonal B)
    {sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 : ℕ}
    (c1 : S1 → ℝ) (c2 : S2 → ℝ) (c3 : S3 → ℝ) (c4 : S4 → ℝ)
    (T1 : S1 →
      CleanKVariableIndex sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a
        d0Right delta1 → V)
    (T2 : S2 →
      CleanKVariableIndex sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a
        d0Right delta1 → V)
    (T3 : S3 →
      CleanKVariableIndex sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a
        d0Right delta1 → V)
    (T4 : S4 →
      CleanKVariableIndex sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a
        d0Right delta1 → V)
    (A1 Y1 Z1 D1 : S1 → S2 → S3 → S4 → Fin sigma1 → V)
    (A2 Y2 D2 : S1 → S2 → S3 → S4 → Fin sigma2 → V)
    (A3 Z3 D3 : S1 → S2 → S3 → S4 → Fin sigma3 → V)
    (A4 D4 : S1 → S2 → S3 → S4 → Fin sigma4 → V)
    (Y5 Z5 D5 : S1 → S2 → S3 → S4 → Fin phi5 → V)
    (Y6 D6 : S1 → S2 → S3 → S4 → Fin phi6 → V)
    (P0 Q0 Z0 D0 E0 : S1 → S2 → S3 → S4 → Fin psi7a → V)
    (P0pp Q0pp D0pp : S1 → S2 → S3 → S4 → Fin d0Right → V)
    (P1 Q1 Dp1 Ep1 : S1 → S2 → S3 → S4 → Fin delta1 → V)
    (hfreq : ∀ s1 s2 s3 s4,
      (fun i =>
        T1 s1 i + T2 s2 i + T3 s3 i + T4 s4 i) =
        cleanKCharacterFrequency
          (A1 s1 s2 s3 s4) (Y1 s1 s2 s3 s4) (Z1 s1 s2 s3 s4)
          (D1 s1 s2 s3 s4)
          (A2 s1 s2 s3 s4) (Y2 s1 s2 s3 s4) (D2 s1 s2 s3 s4)
          (A3 s1 s2 s3 s4) (Z3 s1 s2 s3 s4) (D3 s1 s2 s3 s4)
          (A4 s1 s2 s3 s4) (D4 s1 s2 s3 s4)
          (Y5 s1 s2 s3 s4) (Z5 s1 s2 s3 s4) (D5 s1 s2 s3 s4)
          (Y6 s1 s2 s3 s4) (D6 s1 s2 s3 s4)
          (P0 s1 s2 s3 s4) (Q0 s1 s2 s3 s4) (Z0 s1 s2 s3 s4)
          (D0 s1 s2 s3 s4) (E0 s1 s2 s3 s4)
          (P0pp s1 s2 s3 s4) (Q0pp s1 s2 s3 s4) (D0pp s1 s2 s3 s4)
          (P1 s1 s2 s3 s4) (Q1 s1 s2 s3 s4)
          (Dp1 s1 s2 s3 s4) (Ep1 s1 s2 s3 s4)) :
    Probability.avg
        (fun live :
            CleanKVariableIndex sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a
                d0Right delta1 → V =>
          hCharacterCombination B c1 T1 live *
              hCharacterCombination B c2 T2 live *
            hCharacterCombination B c3 T3 live *
              hCharacterCombination B c4 T4 live) =
      ∑ s4 : S4, ∑ s3 : S3, ∑ s2 : S2, ∑ s1 : S1,
        c1 s1 * c2 s2 * c3 s3 * c4 s4 *
          cleanKIndicatorProduct
            (A1 s1 s2 s3 s4) (Y1 s1 s2 s3 s4) (Z1 s1 s2 s3 s4)
            (D1 s1 s2 s3 s4)
            (A2 s1 s2 s3 s4) (Y2 s1 s2 s3 s4) (D2 s1 s2 s3 s4)
            (A3 s1 s2 s3 s4) (Z3 s1 s2 s3 s4) (D3 s1 s2 s3 s4)
            (A4 s1 s2 s3 s4) (D4 s1 s2 s3 s4)
            (Y5 s1 s2 s3 s4) (Z5 s1 s2 s3 s4) (D5 s1 s2 s3 s4)
            (Y6 s1 s2 s3 s4) (D6 s1 s2 s3 s4)
            (P0 s1 s2 s3 s4) (Q0 s1 s2 s3 s4) (Z0 s1 s2 s3 s4)
            (D0 s1 s2 s3 s4) (E0 s1 s2 s3 s4)
            (P0pp s1 s2 s3 s4) (Q0pp s1 s2 s3 s4) (D0pp s1 s2 s3 s4)
            (P1 s1 s2 s3 s4) (Q1 s1 s2 s3 s4)
            (Dp1 s1 s2 s3 s4) (Ep1 s1 s2 s3 s4) := by
  rw [show
      (fun live :
          CleanKVariableIndex sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a
              d0Right delta1 → V =>
        hCharacterCombination B c1 T1 live *
            hCharacterCombination B c2 T2 live *
          hCharacterCombination B c3 T3 live *
            hCharacterCombination B c4 T4 live) =
        fun live :
            CleanKVariableIndex sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a
                d0Right delta1 → V =>
          ∑ s4 : S4, ∑ s3 : S3, ∑ s2 : S2, ∑ s1 : S1,
            c1 s1 * c2 s2 * c3 s3 * c4 s4 *
              hCharacter B (fun i => T1 s1 i + T2 s2 i + T3 s3 i + T4 s4 i)
                live from by
    funext live
    rw [hCharacterCombination_mul_four B c1 c2 c3 c4 T1 T2 T3 T4 live]]
  rw [Probability.avg_sum_comm]
  apply Finset.sum_congr rfl
  intro s4 _
  rw [Probability.avg_sum_comm]
  apply Finset.sum_congr rfl
  intro s3 _
  rw [Probability.avg_sum_comm]
  apply Finset.sum_congr rfl
  intro s2 _
  rw [Probability.avg_sum_comm]
  apply Finset.sum_congr rfl
  intro s1 _
  rw [Probability.avg_mul_left]
  rw [hfreq s1 s2 s3 s4]
  rw [avg_cleanKVariableAssignment_hCharacter_cleanKCharacterFrequency_eq_indicatorProduct
    B hB
    (A1 s1 s2 s3 s4) (Y1 s1 s2 s3 s4) (Z1 s1 s2 s3 s4)
    (D1 s1 s2 s3 s4)
    (A2 s1 s2 s3 s4) (Y2 s1 s2 s3 s4) (D2 s1 s2 s3 s4)
    (A3 s1 s2 s3 s4) (Z3 s1 s2 s3 s4) (D3 s1 s2 s3 s4)
    (A4 s1 s2 s3 s4) (D4 s1 s2 s3 s4)
    (Y5 s1 s2 s3 s4) (Z5 s1 s2 s3 s4) (D5 s1 s2 s3 s4)
    (Y6 s1 s2 s3 s4) (D6 s1 s2 s3 s4)
    (P0 s1 s2 s3 s4) (Q0 s1 s2 s3 s4) (Z0 s1 s2 s3 s4)
    (D0 s1 s2 s3 s4) (E0 s1 s2 s3 s4)
    (P0pp s1 s2 s3 s4) (Q0pp s1 s2 s3 s4) (D0pp s1 s2 s3 s4)
    (P1 s1 s2 s3 s4) (Q1 s1 s2 s3 s4)
    (Dp1 s1 s2 s3 s4) (Ep1 s1 s2 s3 s4)]

/--
`avg_cleanKVariableAssignment_four_hCharacterCombination_eq_sum_indicatorProduct_of_frequency_eq`
on `AmbientIndex`, for character combinations that depend only on the live coordinates.
-/
theorem avg_ambientIndex_four_hCharacterCombination_eq_sum_indicatorProduct_of_frequency_eq
    {S1 S2 S3 S4 V : Type*}
    [Fintype S1] [Fintype S2] [Fintype S3] [Fintype S4]
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (B : Pairing V) (hB : PairingOrthogonal B)
    (g rRows v d0Left d0Right delta1 deltaTail omega1 omega2 gamma gammaBar w
      sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a psi7b : ℕ)
    (hpsi : psi7a = d0Left)
    (c1 : S1 → ℝ) (c2 : S2 → ℝ) (c3 : S3 → ℝ) (c4 : S4 → ℝ)
    (T1 : S1 →
      CleanKVariableIndex sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a
        d0Right delta1 → V)
    (T2 : S2 →
      CleanKVariableIndex sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a
        d0Right delta1 → V)
    (T3 : S3 →
      CleanKVariableIndex sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a
        d0Right delta1 → V)
    (T4 : S4 →
      CleanKVariableIndex sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a
        d0Right delta1 → V)
    (A1 Y1 Z1 D1 : S1 → S2 → S3 → S4 → Fin sigma1 → V)
    (A2 Y2 D2 : S1 → S2 → S3 → S4 → Fin sigma2 → V)
    (A3 Z3 D3 : S1 → S2 → S3 → S4 → Fin sigma3 → V)
    (A4 D4 : S1 → S2 → S3 → S4 → Fin sigma4 → V)
    (Y5 Z5 D5 : S1 → S2 → S3 → S4 → Fin phi5 → V)
    (Y6 D6 : S1 → S2 → S3 → S4 → Fin phi6 → V)
    (P0 Q0 Z0 D0 E0 : S1 → S2 → S3 → S4 → Fin psi7a → V)
    (P0pp Q0pp D0pp : S1 → S2 → S3 → S4 → Fin d0Right → V)
    (P1 Q1 Dp1 Ep1 : S1 → S2 → S3 → S4 → Fin delta1 → V)
    (hfreq : ∀ s1 s2 s3 s4,
      (fun i =>
        T1 s1 i + T2 s2 i + T3 s3 i + T4 s4 i) =
        cleanKCharacterFrequency
          (A1 s1 s2 s3 s4) (Y1 s1 s2 s3 s4) (Z1 s1 s2 s3 s4)
          (D1 s1 s2 s3 s4)
          (A2 s1 s2 s3 s4) (Y2 s1 s2 s3 s4) (D2 s1 s2 s3 s4)
          (A3 s1 s2 s3 s4) (Z3 s1 s2 s3 s4) (D3 s1 s2 s3 s4)
          (A4 s1 s2 s3 s4) (D4 s1 s2 s3 s4)
          (Y5 s1 s2 s3 s4) (Z5 s1 s2 s3 s4) (D5 s1 s2 s3 s4)
          (Y6 s1 s2 s3 s4) (D6 s1 s2 s3 s4)
          (P0 s1 s2 s3 s4) (Q0 s1 s2 s3 s4) (Z0 s1 s2 s3 s4)
          (D0 s1 s2 s3 s4) (E0 s1 s2 s3 s4)
          (P0pp s1 s2 s3 s4) (Q0pp s1 s2 s3 s4) (D0pp s1 s2 s3 s4)
          (P1 s1 s2 s3 s4) (Q1 s1 s2 s3 s4)
          (Dp1 s1 s2 s3 s4) (Ep1 s1 s2 s3 s4)) :
    Probability.avg
        (fun x :
            AmbientIndex g rRows v d0Left d0Right delta1 deltaTail omega1 omega2
                gamma gammaBar w sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a
                psi7b → V =>
          let live :
              CleanKVariableIndex sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a
                d0Right delta1 → V :=
            fun i =>
              x (cleanKAmbientSplitEquivAmbient g rRows v d0Left d0Right
                delta1 deltaTail omega1 omega2 gamma gammaBar w sigma1 sigma2
                sigma3 sigma4 phi5 phi6 psi7a psi7b hpsi (Sum.inr i))
          hCharacterCombination B c1 T1 live *
              hCharacterCombination B c2 T2 live *
            hCharacterCombination B c3 T3 live *
              hCharacterCombination B c4 T4 live) =
      ∑ s4 : S4, ∑ s3 : S3, ∑ s2 : S2, ∑ s1 : S1,
        c1 s1 * c2 s2 * c3 s3 * c4 s4 *
          cleanKIndicatorProduct
            (A1 s1 s2 s3 s4) (Y1 s1 s2 s3 s4) (Z1 s1 s2 s3 s4)
            (D1 s1 s2 s3 s4)
            (A2 s1 s2 s3 s4) (Y2 s1 s2 s3 s4) (D2 s1 s2 s3 s4)
            (A3 s1 s2 s3 s4) (Z3 s1 s2 s3 s4) (D3 s1 s2 s3 s4)
            (A4 s1 s2 s3 s4) (D4 s1 s2 s3 s4)
            (Y5 s1 s2 s3 s4) (Z5 s1 s2 s3 s4) (D5 s1 s2 s3 s4)
            (Y6 s1 s2 s3 s4) (D6 s1 s2 s3 s4)
            (P0 s1 s2 s3 s4) (Q0 s1 s2 s3 s4) (Z0 s1 s2 s3 s4)
            (D0 s1 s2 s3 s4) (E0 s1 s2 s3 s4)
            (P0pp s1 s2 s3 s4) (Q0pp s1 s2 s3 s4) (D0pp s1 s2 s3 s4)
            (P1 s1 s2 s3 s4) (Q1 s1 s2 s3 s4)
            (Dp1 s1 s2 s3 s4) (Ep1 s1 s2 s3 s4) := by
  let F :
      (CleanKVariableIndex sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a
          d0Right delta1 → V) → ℝ :=
    fun live =>
      hCharacterCombination B c1 T1 live *
          hCharacterCombination B c2 T2 live *
        hCharacterCombination B c3 T3 live *
          hCharacterCombination B c4 T4 live
  change Probability.avg
      (fun x :
          AmbientIndex g rRows v d0Left d0Right delta1 deltaTail omega1 omega2
              gamma gammaBar w sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a
              psi7b → V =>
        F
          (fun i =>
            x (cleanKAmbientSplitEquivAmbient g rRows v d0Left d0Right delta1
              deltaTail omega1 omega2 gamma gammaBar w sigma1 sigma2 sigma3
              sigma4 phi5 phi6 psi7a psi7b hpsi (Sum.inr i)))) = _
  refine (avg_ambientIndex_cleanKLiveFunction_eq_avg_live
    g rRows v d0Left d0Right delta1 deltaTail omega1 omega2 gamma gammaBar w
    sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a psi7b hpsi F).trans ?_
  exact avg_cleanKVariableAssignment_four_hCharacterCombination_eq_sum_indicatorProduct_of_frequency_eq
    B hB c1 c2 c3 c4 T1 T2 T3 T4 A1 Y1 Z1 D1 A2 Y2 D2 A3 Z3 D3 A4 D4
    Y5 Z5 D5 Y6 D6 P0 Q0 Z0 D0 E0 P0pp Q0pp D0pp P1 Q1 Dp1 Ep1 hfreq

/--
Fourier-expansion form on `CleanKVariableIndex`: the average of a product of four functions,
each expanded in its tuple Fourier series, is the sum of products of Fourier coefficients weighted
by `cleanKIndicatorProduct`, provided the sum of the four frequencies is identified with
`cleanKCharacterFrequency` (hypothesis `hfreq`).
-/
theorem avg_cleanKVariableAssignment_fourierExpansion_product_eq_sum_indicatorProduct_of_frequency_eq
    {V : Type*} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (B : Pairing V) (hB : PairingOrthogonal B)
    {sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 : ℕ}
    (F1 F2 F3 F4 :
      HVertex
        (CleanKVariableIndex sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a
          d0Right delta1) V → ℝ)
    (A1 Y1 Z1 D1 :
      (CleanKVariableIndex sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a
          d0Right delta1 → V) →
      (CleanKVariableIndex sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a
          d0Right delta1 → V) →
      (CleanKVariableIndex sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a
          d0Right delta1 → V) →
      (CleanKVariableIndex sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a
          d0Right delta1 → V) → Fin sigma1 → V)
    (A2 Y2 D2 :
      (CleanKVariableIndex sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a
          d0Right delta1 → V) →
      (CleanKVariableIndex sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a
          d0Right delta1 → V) →
      (CleanKVariableIndex sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a
          d0Right delta1 → V) →
      (CleanKVariableIndex sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a
          d0Right delta1 → V) → Fin sigma2 → V)
    (A3 Z3 D3 :
      (CleanKVariableIndex sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a
          d0Right delta1 → V) →
      (CleanKVariableIndex sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a
          d0Right delta1 → V) →
      (CleanKVariableIndex sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a
          d0Right delta1 → V) →
      (CleanKVariableIndex sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a
          d0Right delta1 → V) → Fin sigma3 → V)
    (A4 D4 :
      (CleanKVariableIndex sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a
          d0Right delta1 → V) →
      (CleanKVariableIndex sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a
          d0Right delta1 → V) →
      (CleanKVariableIndex sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a
          d0Right delta1 → V) →
      (CleanKVariableIndex sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a
          d0Right delta1 → V) → Fin sigma4 → V)
    (Y5 Z5 D5 :
      (CleanKVariableIndex sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a
          d0Right delta1 → V) →
      (CleanKVariableIndex sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a
          d0Right delta1 → V) →
      (CleanKVariableIndex sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a
          d0Right delta1 → V) →
      (CleanKVariableIndex sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a
          d0Right delta1 → V) → Fin phi5 → V)
    (Y6 D6 :
      (CleanKVariableIndex sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a
          d0Right delta1 → V) →
      (CleanKVariableIndex sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a
          d0Right delta1 → V) →
      (CleanKVariableIndex sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a
          d0Right delta1 → V) →
      (CleanKVariableIndex sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a
          d0Right delta1 → V) → Fin phi6 → V)
    (P0 Q0 Z0 D0 E0 :
      (CleanKVariableIndex sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a
          d0Right delta1 → V) →
      (CleanKVariableIndex sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a
          d0Right delta1 → V) →
      (CleanKVariableIndex sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a
          d0Right delta1 → V) →
      (CleanKVariableIndex sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a
          d0Right delta1 → V) → Fin psi7a → V)
    (P0pp Q0pp D0pp :
      (CleanKVariableIndex sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a
          d0Right delta1 → V) →
      (CleanKVariableIndex sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a
          d0Right delta1 → V) →
      (CleanKVariableIndex sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a
          d0Right delta1 → V) →
      (CleanKVariableIndex sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a
          d0Right delta1 → V) → Fin d0Right → V)
    (P1 Q1 Dp1 Ep1 :
      (CleanKVariableIndex sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a
          d0Right delta1 → V) →
      (CleanKVariableIndex sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a
          d0Right delta1 → V) →
      (CleanKVariableIndex sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a
          d0Right delta1 → V) →
      (CleanKVariableIndex sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a
          d0Right delta1 → V) → Fin delta1 → V)
    (hfreq : ∀ T1 T2 T3 T4,
      (fun i => T1 i + T2 i + T3 i + T4 i) =
        cleanKCharacterFrequency
          (A1 T1 T2 T3 T4) (Y1 T1 T2 T3 T4) (Z1 T1 T2 T3 T4)
          (D1 T1 T2 T3 T4)
          (A2 T1 T2 T3 T4) (Y2 T1 T2 T3 T4) (D2 T1 T2 T3 T4)
          (A3 T1 T2 T3 T4) (Z3 T1 T2 T3 T4) (D3 T1 T2 T3 T4)
          (A4 T1 T2 T3 T4) (D4 T1 T2 T3 T4)
          (Y5 T1 T2 T3 T4) (Z5 T1 T2 T3 T4) (D5 T1 T2 T3 T4)
          (Y6 T1 T2 T3 T4) (D6 T1 T2 T3 T4)
          (P0 T1 T2 T3 T4) (Q0 T1 T2 T3 T4) (Z0 T1 T2 T3 T4)
          (D0 T1 T2 T3 T4) (E0 T1 T2 T3 T4)
          (P0pp T1 T2 T3 T4) (Q0pp T1 T2 T3 T4) (D0pp T1 T2 T3 T4)
          (P1 T1 T2 T3 T4) (Q1 T1 T2 T3 T4)
          (Dp1 T1 T2 T3 T4) (Ep1 T1 T2 T3 T4)) :
    Probability.avg
        (fun live :
            CleanKVariableIndex sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a
                d0Right delta1 → V =>
          F1 live * F2 live * F3 live * F4 live) =
      ∑ T4 :
          CleanKVariableIndex sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a
              d0Right delta1 → V,
        ∑ T3 :
            CleanKVariableIndex sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a
                d0Right delta1 → V,
          ∑ T2 :
              CleanKVariableIndex sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a
                  d0Right delta1 → V,
            ∑ T1 :
                CleanKVariableIndex sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a
                    d0Right delta1 → V,
              fourierCoeff B F1 T1 * fourierCoeff B F2 T2 *
                  fourierCoeff B F3 T3 * fourierCoeff B F4 T4 *
                cleanKIndicatorProduct
                  (A1 T1 T2 T3 T4) (Y1 T1 T2 T3 T4) (Z1 T1 T2 T3 T4)
                  (D1 T1 T2 T3 T4)
                  (A2 T1 T2 T3 T4) (Y2 T1 T2 T3 T4) (D2 T1 T2 T3 T4)
                  (A3 T1 T2 T3 T4) (Z3 T1 T2 T3 T4) (D3 T1 T2 T3 T4)
                  (A4 T1 T2 T3 T4) (D4 T1 T2 T3 T4)
                  (Y5 T1 T2 T3 T4) (Z5 T1 T2 T3 T4) (D5 T1 T2 T3 T4)
                  (Y6 T1 T2 T3 T4) (D6 T1 T2 T3 T4)
                  (P0 T1 T2 T3 T4) (Q0 T1 T2 T3 T4) (Z0 T1 T2 T3 T4)
                  (D0 T1 T2 T3 T4) (E0 T1 T2 T3 T4)
                  (P0pp T1 T2 T3 T4) (Q0pp T1 T2 T3 T4) (D0pp T1 T2 T3 T4)
                  (P1 T1 T2 T3 T4) (Q1 T1 T2 T3 T4)
                  (Dp1 T1 T2 T3 T4) (Ep1 T1 T2 T3 T4) := by
  calc
    Probability.avg
        (fun live :
            CleanKVariableIndex sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a
                d0Right delta1 → V =>
          F1 live * F2 live * F3 live * F4 live) =
        Probability.avg
          (fun live :
              CleanKVariableIndex sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a
                  d0Right delta1 → V =>
            hCharacterCombination B
                (fun T =>
                  fourierCoeff B F1 T)
                (fun T => T) live *
                hCharacterCombination B
                  (fun T =>
                    fourierCoeff B F2 T)
                  (fun T => T) live *
              hCharacterCombination B
                  (fun T =>
                    fourierCoeff B F3 T)
                  (fun T => T) live *
                hCharacterCombination B
                  (fun T =>
                    fourierCoeff B F4 T)
                  (fun T => T) live) := by
      apply Probability.avg_eq_of_const
      intro live
      rw [hCharacterCombination_fourierCoeff_eq B hB F1]
      rw [hCharacterCombination_fourierCoeff_eq B hB F2]
      rw [hCharacterCombination_fourierCoeff_eq B hB F3]
      rw [hCharacterCombination_fourierCoeff_eq B hB F4]
    _ = _ := by
      exact
        avg_cleanKVariableAssignment_four_hCharacterCombination_eq_sum_indicatorProduct_of_frequency_eq
          B hB
          (fun T => fourierCoeff B F1 T)
          (fun T => fourierCoeff B F2 T)
          (fun T => fourierCoeff B F3 T)
          (fun T => fourierCoeff B F4 T)
          (fun T => T) (fun T => T) (fun T => T) (fun T => T)
          A1 Y1 Z1 D1 A2 Y2 D2 A3 Z3 D3 A4 D4 Y5 Z5 D5 Y6 D6
          P0 Q0 Z0 D0 E0 P0pp Q0pp D0pp P1 Q1 Dp1 Ep1 hfreq

/--
`avg_cleanKVariableAssignment_fourierExpansion_product_eq_sum_indicatorProduct_of_frequency_eq` on
`AmbientIndex`, for four factors that depend only on the live coordinates: the static coordinates
average out first.
-/
theorem avg_ambientIndex_fourierExpansion_liveProduct_eq_sum_indicatorProduct_of_frequency_eq
    {V : Type*} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (B : Pairing V) (hB : PairingOrthogonal B)
    (g rRows v d0Left d0Right delta1 deltaTail omega1 omega2 gamma gammaBar w
      sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a psi7b : ℕ)
    (hpsi : psi7a = d0Left)
    (F1 F2 F3 F4 :
      HVertex
        (CleanKVariableIndex sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a
          d0Right delta1) V → ℝ)
    (A1 Y1 Z1 D1 :
      (CleanKVariableIndex sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a
          d0Right delta1 → V) →
      (CleanKVariableIndex sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a
          d0Right delta1 → V) →
      (CleanKVariableIndex sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a
          d0Right delta1 → V) →
      (CleanKVariableIndex sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a
          d0Right delta1 → V) → Fin sigma1 → V)
    (A2 Y2 D2 :
      (CleanKVariableIndex sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a
          d0Right delta1 → V) →
      (CleanKVariableIndex sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a
          d0Right delta1 → V) →
      (CleanKVariableIndex sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a
          d0Right delta1 → V) →
      (CleanKVariableIndex sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a
          d0Right delta1 → V) → Fin sigma2 → V)
    (A3 Z3 D3 :
      (CleanKVariableIndex sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a
          d0Right delta1 → V) →
      (CleanKVariableIndex sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a
          d0Right delta1 → V) →
      (CleanKVariableIndex sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a
          d0Right delta1 → V) →
      (CleanKVariableIndex sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a
          d0Right delta1 → V) → Fin sigma3 → V)
    (A4 D4 :
      (CleanKVariableIndex sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a
          d0Right delta1 → V) →
      (CleanKVariableIndex sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a
          d0Right delta1 → V) →
      (CleanKVariableIndex sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a
          d0Right delta1 → V) →
      (CleanKVariableIndex sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a
          d0Right delta1 → V) → Fin sigma4 → V)
    (Y5 Z5 D5 :
      (CleanKVariableIndex sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a
          d0Right delta1 → V) →
      (CleanKVariableIndex sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a
          d0Right delta1 → V) →
      (CleanKVariableIndex sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a
          d0Right delta1 → V) →
      (CleanKVariableIndex sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a
          d0Right delta1 → V) → Fin phi5 → V)
    (Y6 D6 :
      (CleanKVariableIndex sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a
          d0Right delta1 → V) →
      (CleanKVariableIndex sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a
          d0Right delta1 → V) →
      (CleanKVariableIndex sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a
          d0Right delta1 → V) →
      (CleanKVariableIndex sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a
          d0Right delta1 → V) → Fin phi6 → V)
    (P0 Q0 Z0 D0 E0 :
      (CleanKVariableIndex sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a
          d0Right delta1 → V) →
      (CleanKVariableIndex sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a
          d0Right delta1 → V) →
      (CleanKVariableIndex sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a
          d0Right delta1 → V) →
      (CleanKVariableIndex sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a
          d0Right delta1 → V) → Fin psi7a → V)
    (P0pp Q0pp D0pp :
      (CleanKVariableIndex sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a
          d0Right delta1 → V) →
      (CleanKVariableIndex sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a
          d0Right delta1 → V) →
      (CleanKVariableIndex sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a
          d0Right delta1 → V) →
      (CleanKVariableIndex sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a
          d0Right delta1 → V) → Fin d0Right → V)
    (P1 Q1 Dp1 Ep1 :
      (CleanKVariableIndex sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a
          d0Right delta1 → V) →
      (CleanKVariableIndex sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a
          d0Right delta1 → V) →
      (CleanKVariableIndex sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a
          d0Right delta1 → V) →
      (CleanKVariableIndex sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a
          d0Right delta1 → V) → Fin delta1 → V)
    (hfreq : ∀ T1 T2 T3 T4,
      (fun i => T1 i + T2 i + T3 i + T4 i) =
        cleanKCharacterFrequency
          (A1 T1 T2 T3 T4) (Y1 T1 T2 T3 T4) (Z1 T1 T2 T3 T4)
          (D1 T1 T2 T3 T4)
          (A2 T1 T2 T3 T4) (Y2 T1 T2 T3 T4) (D2 T1 T2 T3 T4)
          (A3 T1 T2 T3 T4) (Z3 T1 T2 T3 T4) (D3 T1 T2 T3 T4)
          (A4 T1 T2 T3 T4) (D4 T1 T2 T3 T4)
          (Y5 T1 T2 T3 T4) (Z5 T1 T2 T3 T4) (D5 T1 T2 T3 T4)
          (Y6 T1 T2 T3 T4) (D6 T1 T2 T3 T4)
          (P0 T1 T2 T3 T4) (Q0 T1 T2 T3 T4) (Z0 T1 T2 T3 T4)
          (D0 T1 T2 T3 T4) (E0 T1 T2 T3 T4)
          (P0pp T1 T2 T3 T4) (Q0pp T1 T2 T3 T4) (D0pp T1 T2 T3 T4)
          (P1 T1 T2 T3 T4) (Q1 T1 T2 T3 T4)
          (Dp1 T1 T2 T3 T4) (Ep1 T1 T2 T3 T4)) :
    Probability.avg
        (fun x :
            AmbientIndex g rRows v d0Left d0Right delta1 deltaTail omega1 omega2
                gamma gammaBar w sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a
                psi7b → V =>
          let live :
              CleanKVariableIndex sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a
                d0Right delta1 → V :=
            fun i =>
              x (cleanKAmbientSplitEquivAmbient g rRows v d0Left d0Right
                delta1 deltaTail omega1 omega2 gamma gammaBar w sigma1 sigma2
                sigma3 sigma4 phi5 phi6 psi7a psi7b hpsi (Sum.inr i))
          F1 live * F2 live * F3 live * F4 live) =
      ∑ T4 :
          CleanKVariableIndex sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a
              d0Right delta1 → V,
        ∑ T3 :
            CleanKVariableIndex sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a
                d0Right delta1 → V,
          ∑ T2 :
              CleanKVariableIndex sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a
                  d0Right delta1 → V,
            ∑ T1 :
                CleanKVariableIndex sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a
                    d0Right delta1 → V,
              fourierCoeff B F1 T1 * fourierCoeff B F2 T2 *
                  fourierCoeff B F3 T3 * fourierCoeff B F4 T4 *
                cleanKIndicatorProduct
                  (A1 T1 T2 T3 T4) (Y1 T1 T2 T3 T4) (Z1 T1 T2 T3 T4)
                  (D1 T1 T2 T3 T4)
                  (A2 T1 T2 T3 T4) (Y2 T1 T2 T3 T4) (D2 T1 T2 T3 T4)
                  (A3 T1 T2 T3 T4) (Z3 T1 T2 T3 T4) (D3 T1 T2 T3 T4)
                  (A4 T1 T2 T3 T4) (D4 T1 T2 T3 T4)
                  (Y5 T1 T2 T3 T4) (Z5 T1 T2 T3 T4) (D5 T1 T2 T3 T4)
                  (Y6 T1 T2 T3 T4) (D6 T1 T2 T3 T4)
                  (P0 T1 T2 T3 T4) (Q0 T1 T2 T3 T4) (Z0 T1 T2 T3 T4)
                  (D0 T1 T2 T3 T4) (E0 T1 T2 T3 T4)
                  (P0pp T1 T2 T3 T4) (Q0pp T1 T2 T3 T4) (D0pp T1 T2 T3 T4)
                  (P1 T1 T2 T3 T4) (Q1 T1 T2 T3 T4)
                  (Dp1 T1 T2 T3 T4) (Ep1 T1 T2 T3 T4) := by
  let F :
      (CleanKVariableIndex sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a
          d0Right delta1 → V) → ℝ :=
    fun live => F1 live * F2 live * F3 live * F4 live
  change Probability.avg
      (fun x :
          AmbientIndex g rRows v d0Left d0Right delta1 deltaTail omega1 omega2
              gamma gammaBar w sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a
              psi7b → V =>
        F
          (fun i =>
            x (cleanKAmbientSplitEquivAmbient g rRows v d0Left d0Right delta1
              deltaTail omega1 omega2 gamma gammaBar w sigma1 sigma2 sigma3
              sigma4 phi5 phi6 psi7a psi7b hpsi (Sum.inr i)))) = _
  refine (avg_ambientIndex_cleanKLiveFunction_eq_avg_live
    g rRows v d0Left d0Right delta1 deltaTail omega1 omega2 gamma gammaBar w
    sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a psi7b hpsi F).trans ?_
  exact avg_cleanKVariableAssignment_fourierExpansion_product_eq_sum_indicatorProduct_of_frequency_eq
    B hB F1 F2 F3 F4 A1 Y1 Z1 D1 A2 Y2 D2 A3 Z3 D3 A4 D4 Y5 Z5 D5 Y6 D6
    P0 Q0 Z0 D0 E0 P0pp Q0pp D0pp P1 Q1 Dp1 Ep1 hfreq

/--
`avg_cleanKVariableAssignment_sum_hCharacter_cleanKCharacterFrequency_eq_sum_indicatorProduct` on
the ambient index type `AmbientIndex`, for characters evaluated on the live coordinates.
-/
theorem avg_ambientIndex_sum_hCharacter_cleanKCharacterFrequency_eq_sum_indicatorProduct
    {Freq V : Type*} [Fintype Freq]
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (B : Pairing V) (hB : PairingOrthogonal B)
    (g rRows v d0Left d0Right delta1 deltaTail omega1 omega2 gamma gammaBar w
      sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a psi7b : ℕ)
    (hpsi : psi7a = d0Left)
    (coeff : Freq → ℝ)
    (A1 Y1 Z1 D1 : Freq → Fin sigma1 → V)
    (A2 Y2 D2 : Freq → Fin sigma2 → V)
    (A3 Z3 D3 : Freq → Fin sigma3 → V)
    (A4 D4 : Freq → Fin sigma4 → V)
    (Y5 Z5 D5 : Freq → Fin phi5 → V)
    (Y6 D6 : Freq → Fin phi6 → V)
    (P0 Q0 Z0 D0 E0 : Freq → Fin psi7a → V)
    (P0pp Q0pp D0pp : Freq → Fin d0Right → V)
    (P1 Q1 Dp1 Ep1 : Freq → Fin delta1 → V) :
    Probability.avg
        (fun x :
            AmbientIndex g rRows v d0Left d0Right delta1 deltaTail omega1 omega2
                gamma gammaBar w sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a
                psi7b → V =>
          ∑ freq : Freq,
            coeff freq *
              hCharacter B
                (cleanKCharacterFrequency
                  (A1 freq) (Y1 freq) (Z1 freq) (D1 freq)
                  (A2 freq) (Y2 freq) (D2 freq)
                  (A3 freq) (Z3 freq) (D3 freq)
                  (A4 freq) (D4 freq)
                  (Y5 freq) (Z5 freq) (D5 freq)
                  (Y6 freq) (D6 freq)
                  (P0 freq) (Q0 freq) (Z0 freq) (D0 freq) (E0 freq)
                  (P0pp freq) (Q0pp freq) (D0pp freq)
                  (P1 freq) (Q1 freq) (Dp1 freq) (Ep1 freq))
                (fun i =>
                  x (cleanKAmbientSplitEquivAmbient g rRows v d0Left d0Right
                    delta1 deltaTail omega1 omega2 gamma gammaBar w sigma1
                    sigma2 sigma3 sigma4 phi5 phi6 psi7a psi7b hpsi
                    (Sum.inr i)))) =
      ∑ freq : Freq,
        coeff freq *
          cleanKIndicatorProduct
            (A1 freq) (Y1 freq) (Z1 freq) (D1 freq)
            (A2 freq) (Y2 freq) (D2 freq)
            (A3 freq) (Z3 freq) (D3 freq)
            (A4 freq) (D4 freq)
            (Y5 freq) (Z5 freq) (D5 freq)
            (Y6 freq) (D6 freq)
            (P0 freq) (Q0 freq) (Z0 freq) (D0 freq) (E0 freq)
            (P0pp freq) (Q0pp freq) (D0pp freq)
            (P1 freq) (Q1 freq) (Dp1 freq) (Ep1 freq) := by
  rw [Probability.avg_sum_comm]
  apply Finset.sum_congr rfl
  intro freq _
  rw [Probability.avg_mul_left]
  rw [avg_ambientIndex_hCharacter_cleanKCharacterFrequency_eq_indicatorProduct
    B hB g rRows v d0Left d0Right delta1 deltaTail omega1 omega2 gamma
    gammaBar w sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a psi7b hpsi
    (A1 freq) (Y1 freq) (Z1 freq) (D1 freq)
    (A2 freq) (Y2 freq) (D2 freq)
    (A3 freq) (Z3 freq) (D3 freq)
    (A4 freq) (D4 freq)
    (Y5 freq) (Z5 freq) (D5 freq)
    (Y6 freq) (D6 freq)
    (P0 freq) (Q0 freq) (Z0 freq) (D0 freq) (E0 freq)
    (P0pp freq) (Q0pp freq) (D0pp freq)
    (P1 freq) (Q1 freq) (Dp1 freq) (Ep1 freq)]

end Fourier.NormalForm
end Grassmann.Pseudorandom
