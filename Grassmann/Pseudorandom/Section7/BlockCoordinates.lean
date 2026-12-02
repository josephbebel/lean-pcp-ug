import Grassmann.Pseudorandom.FourWise.Bookkeeping

/-!
# Section 7 block-coordinate index types

Section 7 of Khot–Minzer–Safra, *Pseudorandom sets in Grassmann graph have near-perfect
expansion* (ECCC TR18-006), works with coordinates split into named blocks (`Σ₁, …, Φ₆, Δ₀', Δ₀'',
Δ₁, Ψ₇a, …`): the index sets of the Lemma A.2 and A.3 partitions (§§5.3–5.4) and of the §5.5
splits `Δ₀ = Δ₀' ∪ Δ₀''`, `Ψ₇ = Ψ₇a ∪ Ψ₇b`. This file defines finite index types built from these
blocks as sums of `Fin`s, so that coefficient identifications and the fibers of Lemma 3.20 are
indexed by the block sums themselves rather than by natural-number arithmetic. It contains:

* the index types of the variables of the cleaned `K` expansion (`CleanKAYZIndex`,
  `CleanKPQIndex`, `CleanKVariableIndex`), called the *live* coordinates, with their block
  assignment structures. Here each input of (26) is split as `(J_s, K_s)`, `λ_s` is
  Fourier-expanded in `K_s`, and *cleaned* means with the `σ(·)` terms of (26) removed. The
  blocks are named by variable and index set: `A1 = a_{Σ₁}`, `Y1 = y_{Φ₁}`, `Z1 = z_{Ψ₁}`,
  `A2`, `Y2`, `A3`, `Z3`, `A4`, `Y5`, `Z5`, `Y6` likewise, and `P0 = p_{Δ₀'}`, `Q0 = q_{Δ₀'}`,
  `Z0 = z_{Ψ₇a}`, `P0'' = p_{Δ₀''}`, `Q0'' = q_{Δ₀''}`, `P1 = p_{Δ₁}`, `Q1 = q_{Δ₁}`;
* the `t`-, `p`- and `q`-blocks of Lemma 3.20 as used in Lemmas 7.2 and 7.3, the rank blocks
  `pref + (t + (p + q))` and the denominator blocks `t + 2p + q` (of size `d₁`, `d₂`), with
  their identifications with `Fin` intervals;
* the Section 7 ambient index type `AmbientIndex` (the `d` coordinates of Lemma 7.1), its split
  into the remaining (*static*) coordinates and the live ones (`CleanKAmbientSplitIndex`), and an
  equivalence `cleanKAmbientSplitEquivAmbient` between the two when `|Ψ₇a| = |Δ₀'|` (an arbitrary
  one, obtained from the equality of cardinalities);
* the row-block index types of the four input matrices of Lemma 7.4.
-/

noncomputable section

namespace Grassmann.Pseudorandom
namespace Fourier.NormalForm

/-- Two copies of a finite block. -/
abbrev TwiceIndex (n : ℕ) := Fin n ⊕ Fin n

/-- Three copies of a finite block. -/
abbrev ThriceIndex (n : ℕ) := (Fin n ⊕ Fin n) ⊕ Fin n

@[simp] theorem card_twiceIndex (n : ℕ) :
    Fintype.card (TwiceIndex n) = 2 * n := by
  simp [TwiceIndex]
  omega

@[simp] theorem card_thriceIndex (n : ℕ) :
    Fintype.card (ThriceIndex n) = 3 * n := by
  simp [ThriceIndex]
  omega

/-- The number of live `a, y, z` coordinates, `3|Σ₁| + 2|Σ₂| + 2|Σ₃| + |Σ₄| + 2|Φ₅| + |Φ₆|`. -/
def cleanKAYZDim (sigma1 sigma2 sigma3 sigma4 phi5 phi6 : ℕ) : ℕ :=
  3 * sigma1 + 2 * sigma2 + 2 * sigma3 + sigma4 + 2 * phi5 + phi6

/-- The number of live `p, q, z` coordinates, `3|Ψ₇a| + 2|Δ₀''| + 2|Δ₁|`: the three
`Ψ₇a`-sized blocks are `p_{Δ₀'}`, `q_{Δ₀'}` and `z_{Ψ₇a}`, using `|Ψ₇a| = |Δ₀'|`. -/
def cleanKPQDim (psi7a d0Right delta1 : ℕ) : ℕ :=
  3 * psi7a + 2 * d0Right + 2 * delta1

/-- The number of live coordinates, `cleanKAYZDim + cleanKPQDim`. -/
def cleanKLiveDim
    (sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 : ℕ) : ℕ :=
  cleanKAYZDim sigma1 sigma2 sigma3 sigma4 phi5 phi6 +
    cleanKPQDim psi7a d0Right delta1

/--
The index type of the live `a, y, z` variables: three `Σ₁` blocks (`a`, `y`, `z`), two `Σ₂`
blocks (`a`, `y`), two `Σ₃` blocks (`a`, `z`), one `Σ₄` block (`a`), two `Φ₅` blocks (`y`, `z`),
and one `Φ₆` block (`y`).
-/
abbrev CleanKAYZIndex (sigma1 sigma2 sigma3 sigma4 phi5 phi6 : ℕ) :=
  (((((ThriceIndex sigma1 ⊕ TwiceIndex sigma2) ⊕ TwiceIndex sigma3) ⊕
        Fin sigma4) ⊕
      TwiceIndex phi5) ⊕
    Fin phi6)

instance instDecidableEqCleanKAYZIndex
    (sigma1 sigma2 sigma3 sigma4 phi5 phi6 : ℕ) :
    DecidableEq (CleanKAYZIndex sigma1 sigma2 sigma3 sigma4 phi5 phi6) := by
  exact Classical.decEq _

@[simp] theorem card_cleanKAYZIndex
    (sigma1 sigma2 sigma3 sigma4 phi5 phi6 : ℕ) :
    Fintype.card (CleanKAYZIndex sigma1 sigma2 sigma3 sigma4 phi5 phi6) =
      cleanKAYZDim sigma1 sigma2 sigma3 sigma4 phi5 phi6 := by
  simp [CleanKAYZIndex, cleanKAYZDim]
  omega

/-- The live coordinate `a_i`, `i ∈ Σ₁` (block `A1`). -/
def cleanKAYZ_A1Index {sigma1 sigma2 sigma3 sigma4 phi5 phi6 : ℕ}
    (i : Fin sigma1) :
    CleanKAYZIndex sigma1 sigma2 sigma3 sigma4 phi5 phi6 :=
  Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl i))))))

/-- The live coordinate `y_i`, `i ∈ Φ₁`
(block `Y1`, indexed by `Fin sigma1` since `|Φ₁| = |Σ₁|`). -/
def cleanKAYZ_Y1Index {sigma1 sigma2 sigma3 sigma4 phi5 phi6 : ℕ}
    (i : Fin sigma1) :
    CleanKAYZIndex sigma1 sigma2 sigma3 sigma4 phi5 phi6 :=
  Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr i))))))

/-- The live coordinate `z_i`, `i ∈ Ψ₁`
(block `Z1`, indexed by `Fin sigma1` since `|Ψ₁| = |Σ₁|`). -/
def cleanKAYZ_Z1Index {sigma1 sigma2 sigma3 sigma4 phi5 phi6 : ℕ}
    (i : Fin sigma1) :
    CleanKAYZIndex sigma1 sigma2 sigma3 sigma4 phi5 phi6 :=
  Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr i)))))

/-- The live coordinate `a_i`, `i ∈ Σ₂` (block `A2`). -/
def cleanKAYZ_A2Index {sigma1 sigma2 sigma3 sigma4 phi5 phi6 : ℕ}
    (i : Fin sigma2) :
    CleanKAYZIndex sigma1 sigma2 sigma3 sigma4 phi5 phi6 :=
  Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl i)))))

/-- The live coordinate `y_i`, `i ∈ Φ₂`
(block `Y2`, indexed by `Fin sigma2` since `|Φ₂| = |Σ₂|`). -/
def cleanKAYZ_Y2Index {sigma1 sigma2 sigma3 sigma4 phi5 phi6 : ℕ}
    (i : Fin sigma2) :
    CleanKAYZIndex sigma1 sigma2 sigma3 sigma4 phi5 phi6 :=
  Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr i)))))

/-- The live coordinate `a_i`, `i ∈ Σ₃` (block `A3`). -/
def cleanKAYZ_A3Index {sigma1 sigma2 sigma3 sigma4 phi5 phi6 : ℕ}
    (i : Fin sigma3) :
    CleanKAYZIndex sigma1 sigma2 sigma3 sigma4 phi5 phi6 :=
  Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl i))))

/-- The live coordinate `z_i`, `i ∈ Ψ₃`
(block `Z3`, indexed by `Fin sigma3` since `|Ψ₃| = |Σ₃|`). -/
def cleanKAYZ_Z3Index {sigma1 sigma2 sigma3 sigma4 phi5 phi6 : ℕ}
    (i : Fin sigma3) :
    CleanKAYZIndex sigma1 sigma2 sigma3 sigma4 phi5 phi6 :=
  Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr i))))

/-- The live coordinate `a_i`, `i ∈ Σ₄` (block `A4`). -/
def cleanKAYZ_A4Index {sigma1 sigma2 sigma3 sigma4 phi5 phi6 : ℕ}
    (i : Fin sigma4) :
    CleanKAYZIndex sigma1 sigma2 sigma3 sigma4 phi5 phi6 :=
  Sum.inl (Sum.inl (Sum.inr i))

/-- The live coordinate `y_i`, `i ∈ Φ₅` (block `Y5`). -/
def cleanKAYZ_Y5Index {sigma1 sigma2 sigma3 sigma4 phi5 phi6 : ℕ}
    (i : Fin phi5) :
    CleanKAYZIndex sigma1 sigma2 sigma3 sigma4 phi5 phi6 :=
  Sum.inl (Sum.inr (Sum.inl i))

/-- The live coordinate `z_i`, `i ∈ Ψ₅`
(block `Z5`, indexed by `Fin phi5` since `|Ψ₅| = |Φ₅|`). -/
def cleanKAYZ_Z5Index {sigma1 sigma2 sigma3 sigma4 phi5 phi6 : ℕ}
    (i : Fin phi5) :
    CleanKAYZIndex sigma1 sigma2 sigma3 sigma4 phi5 phi6 :=
  Sum.inl (Sum.inr (Sum.inr i))

/-- The live coordinate `y_i`, `i ∈ Φ₆` (block `Y6`). -/
def cleanKAYZ_Y6Index {sigma1 sigma2 sigma3 sigma4 phi5 phi6 : ℕ}
    (i : Fin phi6) :
    CleanKAYZIndex sigma1 sigma2 sigma3 sigma4 phi5 phi6 :=
  Sum.inr i

/--
Extensionality for functions on `CleanKAYZIndex`, split according to the paper's
`A1,Y1,Z1,A2,Y2,A3,Z3,A4,Y5,Z5,Y6` blocks.
-/
theorem cleanKAYZ_function_ext {V : Type*}
    {sigma1 sigma2 sigma3 sigma4 phi5 phi6 : ℕ}
    {X Y : CleanKAYZIndex sigma1 sigma2 sigma3 sigma4 phi5 phi6 → V}
    (hA1 : ∀ i, X (cleanKAYZ_A1Index i) = Y (cleanKAYZ_A1Index i))
    (hY1 : ∀ i, X (cleanKAYZ_Y1Index i) = Y (cleanKAYZ_Y1Index i))
    (hZ1 : ∀ i, X (cleanKAYZ_Z1Index i) = Y (cleanKAYZ_Z1Index i))
    (hA2 : ∀ i, X (cleanKAYZ_A2Index i) = Y (cleanKAYZ_A2Index i))
    (hY2 : ∀ i, X (cleanKAYZ_Y2Index i) = Y (cleanKAYZ_Y2Index i))
    (hA3 : ∀ i, X (cleanKAYZ_A3Index i) = Y (cleanKAYZ_A3Index i))
    (hZ3 : ∀ i, X (cleanKAYZ_Z3Index i) = Y (cleanKAYZ_Z3Index i))
    (hA4 : ∀ i, X (cleanKAYZ_A4Index i) = Y (cleanKAYZ_A4Index i))
    (hY5 : ∀ i, X (cleanKAYZ_Y5Index i) = Y (cleanKAYZ_Y5Index i))
    (hZ5 : ∀ i, X (cleanKAYZ_Z5Index i) = Y (cleanKAYZ_Z5Index i))
    (hY6 : ∀ i, X (cleanKAYZ_Y6Index i) = Y (cleanKAYZ_Y6Index i)) :
    X = Y := by
  funext x
  rcases x with x | i
  · rcases x with x | x
    · rcases x with x | i
      · rcases x with x | x
        · rcases x with x | x
          · rcases x with x | i
            · rcases x with i | i
              · exact hA1 i
              · exact hY1 i
            · exact hZ1 i
          · rcases x with i | i
            · exact hA2 i
            · exact hY2 i
        · rcases x with i | i
          · exact hA3 i
          · exact hZ3 i
      · exact hA4 i
    · rcases x with i | i
      · exact hY5 i
      · exact hZ5 i
  · exact hY6 i

/--
Block assignment data for the cleaned Section 7 `A,Y,Z` live coordinates.
This is the product-coordinate view of a single function on `CleanKAYZIndex`.
-/
structure CleanKAYZAssignment (V : Type*) (sigma1 sigma2 sigma3 sigma4 phi5 phi6 : ℕ)
    where
  a1 : Fin sigma1 → V
  y1 : Fin sigma1 → V
  z1 : Fin sigma1 → V
  a2 : Fin sigma2 → V
  y2 : Fin sigma2 → V
  a3 : Fin sigma3 → V
  z3 : Fin sigma3 → V
  a4 : Fin sigma4 → V
  y5 : Fin phi5 → V
  z5 : Fin phi5 → V
  y6 : Fin phi6 → V

instance instNonemptyCleanKAYZAssignment
    (V : Type*) [Nonempty V] (sigma1 sigma2 sigma3 sigma4 phi5 phi6 : ℕ) :
    Nonempty (CleanKAYZAssignment V sigma1 sigma2 sigma3 sigma4 phi5 phi6) := by
  let v : V := Classical.choice ‹Nonempty V›
  exact ⟨{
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

/--
A single assignment on `CleanKAYZIndex` is equivalently the paper's
`A1,Y1,Z1,A2,Y2,A3,Z3,A4,Y5,Z5,Y6` block assignment.
-/
def cleanKAYZAssignmentEquiv
    (V : Type*) (sigma1 sigma2 sigma3 sigma4 phi5 phi6 : ℕ) :
    (CleanKAYZIndex sigma1 sigma2 sigma3 sigma4 phi5 phi6 → V) ≃
      CleanKAYZAssignment V sigma1 sigma2 sigma3 sigma4 phi5 phi6 where
  toFun X := {
    a1 := fun i => X (cleanKAYZ_A1Index i)
    y1 := fun i => X (cleanKAYZ_Y1Index i)
    z1 := fun i => X (cleanKAYZ_Z1Index i)
    a2 := fun i => X (cleanKAYZ_A2Index i)
    y2 := fun i => X (cleanKAYZ_Y2Index i)
    a3 := fun i => X (cleanKAYZ_A3Index i)
    z3 := fun i => X (cleanKAYZ_Z3Index i)
    a4 := fun i => X (cleanKAYZ_A4Index i)
    y5 := fun i => X (cleanKAYZ_Y5Index i)
    z5 := fun i => X (cleanKAYZ_Z5Index i)
    y6 := fun i => X (cleanKAYZ_Y6Index i) }
  invFun S := fun x =>
    match x with
    | Sum.inl x =>
        match x with
        | Sum.inl x =>
            match x with
            | Sum.inl x =>
                match x with
                | Sum.inl x =>
                    match x with
                    | Sum.inl x =>
                        match x with
                        | Sum.inl x =>
                            match x with
                            | Sum.inl i => S.a1 i
                            | Sum.inr i => S.y1 i
                        | Sum.inr i => S.z1 i
                    | Sum.inr x =>
                        match x with
                        | Sum.inl i => S.a2 i
                        | Sum.inr i => S.y2 i
                | Sum.inr x =>
                    match x with
                    | Sum.inl i => S.a3 i
                    | Sum.inr i => S.z3 i
            | Sum.inr i => S.a4 i
        | Sum.inr x =>
            match x with
            | Sum.inl i => S.y5 i
            | Sum.inr i => S.z5 i
    | Sum.inr i => S.y6 i
  left_inv X := by
    apply cleanKAYZ_function_ext <;> intro i <;> rfl
  right_inv S := by
    cases S
    rfl

instance instFintypeCleanKAYZAssignment
    (V : Type*) [Fintype V] (sigma1 sigma2 sigma3 sigma4 phi5 phi6 : ℕ) :
    Fintype (CleanKAYZAssignment V sigma1 sigma2 sigma3 sigma4 phi5 phi6) :=
  Fintype.ofEquiv
    (CleanKAYZIndex sigma1 sigma2 sigma3 sigma4 phi5 phi6 → V)
    (cleanKAYZAssignmentEquiv V sigma1 sigma2 sigma3 sigma4 phi5 phi6)

@[simp] theorem card_cleanKAYZAssignment
    (V : Type*) [Fintype V] (sigma1 sigma2 sigma3 sigma4 phi5 phi6 : ℕ) :
    Fintype.card (CleanKAYZAssignment V sigma1 sigma2 sigma3 sigma4 phi5 phi6) =
      Fintype.card V ^ cleanKAYZDim sigma1 sigma2 sigma3 sigma4 phi5 phi6 := by
  rw [Fintype.card_congr
    (cleanKAYZAssignmentEquiv V sigma1 sigma2 sigma3 sigma4 phi5 phi6).symm]
  rw [Fintype.card_fun, card_cleanKAYZIndex]

/--
The index type of the live `p, q, z` variables: three blocks of size `|Ψ₇a| = |Δ₀'|`
(`p_{Δ₀'}`, `q_{Δ₀'}`, `z_{Ψ₇a}`), two `Δ₀''` blocks (`p`, `q`) and two `Δ₁` blocks (`p`, `q`).
-/
abbrev CleanKPQIndex (psi7a d0Right delta1 : ℕ) :=
  (ThriceIndex psi7a ⊕ TwiceIndex d0Right) ⊕ TwiceIndex delta1

instance instDecidableEqCleanKPQIndex (psi7a d0Right delta1 : ℕ) :
    DecidableEq (CleanKPQIndex psi7a d0Right delta1) := by
  exact Classical.decEq _

@[simp] theorem card_cleanKPQIndex (psi7a d0Right delta1 : ℕ) :
    Fintype.card (CleanKPQIndex psi7a d0Right delta1) =
      cleanKPQDim psi7a d0Right delta1 := by
  simp [CleanKPQIndex, cleanKPQDim]
  omega

/-- The live coordinate `p_i`, `i ∈ Δ₀'`
(block `P0`, indexed by `Fin psi7a` since `|Ψ₇a| = |Δ₀'|`). -/
def cleanKPQ_P0Index {psi7a d0Right delta1 : ℕ} (i : Fin psi7a) :
    CleanKPQIndex psi7a d0Right delta1 :=
  Sum.inl (Sum.inl (Sum.inl (Sum.inl i)))

/-- The live coordinate `q_i`, `i ∈ Δ₀'`
(block `Q0`, indexed by `Fin psi7a` since `|Ψ₇a| = |Δ₀'|`). -/
def cleanKPQ_Q0Index {psi7a d0Right delta1 : ℕ} (i : Fin psi7a) :
    CleanKPQIndex psi7a d0Right delta1 :=
  Sum.inl (Sum.inl (Sum.inl (Sum.inr i)))

/-- The live coordinate `z_i`, `i ∈ Ψ₇a` (block `Z0`: the `z` pivots of `A₇a`). -/
def cleanKPQ_Z0Index {psi7a d0Right delta1 : ℕ} (i : Fin psi7a) :
    CleanKPQIndex psi7a d0Right delta1 :=
  Sum.inl (Sum.inl (Sum.inr i))

/-- The live coordinate `p_i`, `i ∈ Δ₀''` (block `P0''`). -/
def cleanKPQ_P0ppIndex {psi7a d0Right delta1 : ℕ} (i : Fin d0Right) :
    CleanKPQIndex psi7a d0Right delta1 :=
  Sum.inl (Sum.inr (Sum.inl i))

/-- The live coordinate `q_i`, `i ∈ Δ₀''` (block `Q0''`). -/
def cleanKPQ_Q0ppIndex {psi7a d0Right delta1 : ℕ} (i : Fin d0Right) :
    CleanKPQIndex psi7a d0Right delta1 :=
  Sum.inl (Sum.inr (Sum.inr i))

/-- The live coordinate `p_i`, `i ∈ Δ₁` (block `P1`). -/
def cleanKPQ_P1Index {psi7a d0Right delta1 : ℕ} (i : Fin delta1) :
    CleanKPQIndex psi7a d0Right delta1 :=
  Sum.inr (Sum.inl i)

/-- The live coordinate `q_i`, `i ∈ Δ₁` (block `Q1`). -/
def cleanKPQ_Q1Index {psi7a d0Right delta1 : ℕ} (i : Fin delta1) :
    CleanKPQIndex psi7a d0Right delta1 :=
  Sum.inr (Sum.inr i)

/--
Extensionality for functions on `CleanKPQIndex`, split according to the paper's
`P0,Q0,Z0,P0'',Q0'',P1,Q1` blocks.
-/
theorem cleanKPQ_function_ext {V : Type*} {psi7a d0Right delta1 : ℕ}
    {X Y : CleanKPQIndex psi7a d0Right delta1 → V}
    (hP0 : ∀ i, X (cleanKPQ_P0Index i) = Y (cleanKPQ_P0Index i))
    (hQ0 : ∀ i, X (cleanKPQ_Q0Index i) = Y (cleanKPQ_Q0Index i))
    (hZ0 : ∀ i, X (cleanKPQ_Z0Index i) = Y (cleanKPQ_Z0Index i))
    (hP0pp : ∀ i, X (cleanKPQ_P0ppIndex i) = Y (cleanKPQ_P0ppIndex i))
    (hQ0pp : ∀ i, X (cleanKPQ_Q0ppIndex i) = Y (cleanKPQ_Q0ppIndex i))
    (hP1 : ∀ i, X (cleanKPQ_P1Index i) = Y (cleanKPQ_P1Index i))
    (hQ1 : ∀ i, X (cleanKPQ_Q1Index i) = Y (cleanKPQ_Q1Index i)) :
    X = Y := by
  funext x
  rcases x with x | x
  · rcases x with x | x
    · rcases x with x | i
      · rcases x with i | i
        · exact hP0 i
        · exact hQ0 i
      · exact hZ0 i
    · rcases x with i | i
      · exact hP0pp i
      · exact hQ0pp i
  · rcases x with i | i
    · exact hP1 i
    · exact hQ1 i

/--
Block assignment data for the cleaned Section 7 `P,Q` live coordinates.  This
is the product-coordinate view of a single function on `CleanKPQIndex`.
-/
structure CleanKPQAssignment (V : Type*) (psi7a d0Right delta1 : ℕ) where
  p0 : Fin psi7a → V
  q0 : Fin psi7a → V
  z0 : Fin psi7a → V
  p0pp : Fin d0Right → V
  q0pp : Fin d0Right → V
  p1 : Fin delta1 → V
  q1 : Fin delta1 → V

instance instNonemptyCleanKPQAssignment
    (V : Type*) [Nonempty V] (psi7a d0Right delta1 : ℕ) :
    Nonempty (CleanKPQAssignment V psi7a d0Right delta1) := by
  let v : V := Classical.choice ‹Nonempty V›
  exact ⟨{
    p0 := fun _ => v
    q0 := fun _ => v
    z0 := fun _ => v
    p0pp := fun _ => v
    q0pp := fun _ => v
    p1 := fun _ => v
    q1 := fun _ => v }⟩

/--
A single assignment on `CleanKPQIndex` is equivalently the paper's
`P0,Q0,Z0,P0'',Q0'',P1,Q1` block assignment.
-/
def cleanKPQAssignmentEquiv (V : Type*) (psi7a d0Right delta1 : ℕ) :
    (CleanKPQIndex psi7a d0Right delta1 → V) ≃
      CleanKPQAssignment V psi7a d0Right delta1 where
  toFun X := {
    p0 := fun i => X (cleanKPQ_P0Index i)
    q0 := fun i => X (cleanKPQ_Q0Index i)
    z0 := fun i => X (cleanKPQ_Z0Index i)
    p0pp := fun i => X (cleanKPQ_P0ppIndex i)
    q0pp := fun i => X (cleanKPQ_Q0ppIndex i)
    p1 := fun i => X (cleanKPQ_P1Index i)
    q1 := fun i => X (cleanKPQ_Q1Index i) }
  invFun S := fun x =>
    match x with
    | Sum.inl x =>
        match x with
        | Sum.inl x =>
            match x with
            | Sum.inl x =>
                match x with
                | Sum.inl i => S.p0 i
                | Sum.inr i => S.q0 i
            | Sum.inr i => S.z0 i
        | Sum.inr x =>
            match x with
            | Sum.inl i => S.p0pp i
            | Sum.inr i => S.q0pp i
    | Sum.inr x =>
        match x with
        | Sum.inl i => S.p1 i
        | Sum.inr i => S.q1 i
  left_inv X := by
    apply cleanKPQ_function_ext <;> intro i <;> rfl
  right_inv S := by
    cases S
    rfl

instance instFintypeCleanKPQAssignment
    (V : Type*) [Fintype V] (psi7a d0Right delta1 : ℕ) :
    Fintype (CleanKPQAssignment V psi7a d0Right delta1) :=
  Fintype.ofEquiv
    (CleanKPQIndex psi7a d0Right delta1 → V)
    (cleanKPQAssignmentEquiv V psi7a d0Right delta1)

@[simp] theorem card_cleanKPQAssignment
    (V : Type*) [Fintype V] (psi7a d0Right delta1 : ℕ) :
    Fintype.card (CleanKPQAssignment V psi7a d0Right delta1) =
      Fintype.card V ^ cleanKPQDim psi7a d0Right delta1 := by
  rw [Fintype.card_congr (cleanKPQAssignmentEquiv V psi7a d0Right delta1).symm]
  rw [Fintype.card_fun, card_cleanKPQIndex]

/-- The index type of all variables of the cleaned Section 7 `K` expansion: the `A,Y,Z` and the
`P,Q` variables. -/
abbrev CleanKVariableIndex
    (sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 : ℕ) :=
  CleanKAYZIndex sigma1 sigma2 sigma3 sigma4 phi5 phi6 ⊕
    CleanKPQIndex psi7a d0Right delta1

instance instDecidableEqCleanKVariableIndex
    (sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 : ℕ) :
    DecidableEq
      (CleanKVariableIndex sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a
        d0Right delta1) := by
  exact Classical.decEq _

/--
An assignment on `CleanKVariableIndex` is equivalently the pair of its `A,Y,Z` and `P,Q` block
assignments.
-/
def cleanKVariableAssignmentEquiv
    (V : Type*) (sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 : ℕ) :
    (CleanKVariableIndex sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right
        delta1 → V) ≃
      CleanKAYZAssignment V sigma1 sigma2 sigma3 sigma4 phi5 phi6 ×
        CleanKPQAssignment V psi7a d0Right delta1 :=
  (Equiv.sumArrowEquivProdArrow
      (CleanKAYZIndex sigma1 sigma2 sigma3 sigma4 phi5 phi6)
      (CleanKPQIndex psi7a d0Right delta1) V).trans
    (Equiv.prodCongr
      (cleanKAYZAssignmentEquiv V sigma1 sigma2 sigma3 sigma4 phi5 phi6)
      (cleanKPQAssignmentEquiv V psi7a d0Right delta1))

@[simp] theorem card_cleanKVariableAssignments
    (V : Type*) [Fintype V]
    (sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 : ℕ) :
    Fintype.card
        (CleanKAYZAssignment V sigma1 sigma2 sigma3 sigma4 phi5 phi6 ×
          CleanKPQAssignment V psi7a d0Right delta1) =
      Fintype.card V ^
        cleanKLiveDim sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right
          delta1 := by
  rw [Fintype.card_prod, card_cleanKAYZAssignment, card_cleanKPQAssignment]
  dsimp [cleanKLiveDim]
  rw [Nat.pow_add]

@[simp] theorem card_cleanKVariableIndex
    (sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 : ℕ) :
    Fintype.card
        (CleanKVariableIndex sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a
          d0Right delta1) =
      cleanKLiveDim sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right
        delta1 := by
  simp [CleanKVariableIndex, cleanKLiveDim, cleanKAYZDim, cleanKPQDim]
  omega

@[simp] theorem card_cleanKVariableFunctions
    (V : Type*) [Fintype V]
    (sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 : ℕ) :
    Fintype.card
        (CleanKVariableIndex sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a
          d0Right delta1 → V) =
      Fintype.card V ^
        cleanKLiveDim sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right
          delta1 := by
  rw [Fintype.card_fun, card_cleanKVariableIndex]

/--
With `|Ψ₇a| = |Δ₀'|`, the number of live `p, q, z` coordinates is `2|Δ₀'| + 2|Δ₀''| + 2|Δ₁| +
|Ψ₇a|`, the contribution of these blocks to the dimension `d` of Lemma 7.1.
-/
theorem cleanKPQDim_eq_delta0Pieces_of_hpsi
    {d0Left psi7a d0Right delta1 : ℕ} (hpsi : psi7a = d0Left) :
    cleanKPQDim psi7a d0Right delta1 =
      2 * d0Left + 2 * d0Right + 2 * delta1 + psi7a := by
  dsimp [cleanKPQDim]
  omega

/--
With `|Ψ₇a| = |Δ₀'|`, the number of live coordinates is the part
`2|Δ₀'| + 2|Δ₀''| + 2|Δ₁| + (3|Σ₁| + 2|Σ₂| + 2|Σ₃| + |Σ₄| + 2|Φ₅| + |Φ₆| + |Ψ₇a|)` of the
dimension `d` of Lemma 7.1.
-/
theorem cleanKLiveDim_eq_ambientLivePieces_of_hpsi
    {d0Left sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 : ℕ}
    (hpsi : psi7a = d0Left) :
    cleanKLiveDim sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 =
      2 * d0Left + 2 * d0Right + 2 * delta1 +
        (3 * sigma1 + 2 * sigma2 + 2 * sigma3 + sigma4 + 2 * phi5 +
          phi6 + psi7a) := by
  dsimp [cleanKLiveDim, cleanKAYZDim, cleanKPQDim]
  omega

/--
With `|Ψ₇a| = |Δ₀'|`, the dimension `d` of Lemma 7.1 (`FourWiseGeneral.ambientDim`) is the
number `|g| + |r| + |v| + 2(|Δ_{[2:m]}| + |Ω₁| + |Ω₂|) + |Γ| + |Γ̄| + |w| + |Ψ₇b|` of static
coordinates plus the number of live coordinates.
-/
theorem ambientDim_eq_static_add_cleanKLiveDim_of_hpsi
    {g rRows v d0Left d0Right delta1 deltaTail omega1 omega2 gamma gammaBar w
      sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a psi7b : ℕ}
    (hpsi : psi7a = d0Left) :
    FourWiseGeneral.ambientDim g rRows v d0Left d0Right delta1 deltaTail
        omega1 omega2 gamma gammaBar w sigma1 sigma2 sigma3 sigma4 phi5 phi6
        psi7a psi7b =
      g + rRows + v + (2 * deltaTail + 2 * omega1 + 2 * omega2) +
        (gamma + gammaBar) + w + psi7b +
          cleanKLiveDim sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right
            delta1 := by
  dsimp [FourWiseGeneral.ambientDim, cleanKLiveDim, cleanKAYZDim, cleanKPQDim]
  omega

/-- Lemma 7.2 `t`-block: `r(1) ∖ r(3)`, `Δ_{[2:m]}`, `Ω₁`, `Ω₂`, `v` and `Γ̄`. -/
abbrev TermOneTIndex
    (r13 deltaTail omega1 omega2 vBlock gammaBar : ℕ) :=
  (((((Fin r13 ⊕ Fin deltaTail) ⊕ Fin omega1) ⊕ Fin omega2) ⊕
    Fin vBlock) ⊕ Fin gammaBar)

@[simp] theorem card_termOneTIndex
    (r13 deltaTail omega1 omega2 vBlock gammaBar : ℕ) :
    Fintype.card
        (TermOneTIndex r13 deltaTail omega1 omega2 vBlock gammaBar) =
      r13 + deltaTail + omega1 + omega2 + vBlock + gammaBar := by
  simp [TermOneTIndex]

/-- The `t`-block as a `Fin` interval of its paper-displayed length. -/
def termOneTIndexEquivFin
    (r13 deltaTail omega1 omega2 vBlock gammaBar : ℕ) :
    TermOneTIndex r13 deltaTail omega1 omega2 vBlock gammaBar ≃
      Fin (r13 + deltaTail + omega1 + omega2 + vBlock + gammaBar) :=
  Fintype.equivFinOfCardEq
    (card_termOneTIndex r13 deltaTail omega1 omega2 vBlock gammaBar)

/-- Lemma 7.2 `p`-block: `Σ₁`, `Σ₂` and `Δ₀''` (counted twice in `d₁ = t + 2p + q`). -/
abbrev TermOnePIndex (sigma1 sigma2 d0Right : ℕ) :=
  (Fin sigma1 ⊕ Fin sigma2) ⊕ Fin d0Right

@[simp] theorem card_termOnePIndex (sigma1 sigma2 d0Right : ℕ) :
    Fintype.card (TermOnePIndex sigma1 sigma2 d0Right) =
      sigma1 + sigma2 + d0Right := by
  simp [TermOnePIndex]

/-- The `p`-block as a `Fin` interval of its paper-displayed length. -/
def termOnePIndexEquivFin (sigma1 sigma2 d0Right : ℕ) :
    TermOnePIndex sigma1 sigma2 d0Right ≃ Fin (sigma1 + sigma2 + d0Right) :=
  Fintype.equivFinOfCardEq (card_termOnePIndex sigma1 sigma2 d0Right)

/-- Lemma 7.2 `q`-block: `Ψ₇a`, `Δ₁`, `Φ₅`, and `Φ₆`. -/
abbrev TermOneQIndex (psi7a delta1 phi5 phi6 : ℕ) :=
  (((Fin psi7a ⊕ Fin delta1) ⊕ Fin phi5) ⊕ Fin phi6)

@[simp] theorem card_termOneQIndex (psi7a delta1 phi5 phi6 : ℕ) :
    Fintype.card (TermOneQIndex psi7a delta1 phi5 phi6) =
      psi7a + delta1 + phi5 + phi6 := by
  simp [TermOneQIndex]

/-- The `q`-block as a `Fin` interval of its paper-displayed length. -/
def termOneQIndexEquivFin (psi7a delta1 phi5 phi6 : ℕ) :
    TermOneQIndex psi7a delta1 phi5 phi6 ≃ Fin (psi7a + delta1 + phi5 + phi6) :=
  Fintype.equivFinOfCardEq (card_termOneQIndex psi7a delta1 phi5 phi6)

/-- The Lemma 7.2 rank tail block `t + p + q`. -/
abbrev TermOneRankTailIndex
    (r13 deltaTail omega1 omega2 vBlock gammaBar sigma1 sigma2 d0Right psi7a
      delta1 phi5 phi6 : ℕ) :=
  (TermOneTIndex r13 deltaTail omega1 omega2 vBlock gammaBar ⊕
    TermOnePIndex sigma1 sigma2 d0Right) ⊕
      TermOneQIndex psi7a delta1 phi5 phi6

@[simp] theorem card_termOneRankTailIndex
    (r13 deltaTail omega1 omega2 vBlock gammaBar sigma1 sigma2 d0Right psi7a
      delta1 phi5 phi6 : ℕ) :
    Fintype.card
        (TermOneRankTailIndex r13 deltaTail omega1 omega2 vBlock gammaBar
          sigma1 sigma2 d0Right psi7a delta1 phi5 phi6) =
      (r13 + deltaTail + omega1 + omega2 + vBlock + gammaBar) +
        ((sigma1 + sigma2 + d0Right) + (psi7a + delta1 + phi5 + phi6)) := by
  simp [TermOneRankTailIndex]
  omega

/-- The Lemma 7.2 rank coordinate block `pref + (t + (p + q))`. -/
abbrev TermOneRankIndex
    (pref r13 deltaTail omega1 omega2 vBlock gammaBar sigma1 sigma2 d0Right
      psi7a delta1 phi5 phi6 : ℕ) :=
  Fin pref ⊕
    TermOneRankTailIndex r13 deltaTail omega1 omega2 vBlock gammaBar sigma1
      sigma2 d0Right psi7a delta1 phi5 phi6

instance instDecidableEqTermOneRankIndex
    (pref r13 deltaTail omega1 omega2 vBlock gammaBar sigma1 sigma2 d0Right
      psi7a delta1 phi5 phi6 : ℕ) :
    DecidableEq
      (TermOneRankIndex pref r13 deltaTail omega1 omega2 vBlock gammaBar sigma1
        sigma2 d0Right psi7a delta1 phi5 phi6) := by
  exact Classical.decEq _

@[simp] theorem card_termOneRankIndex
    (pref r13 deltaTail omega1 omega2 vBlock gammaBar sigma1 sigma2 d0Right
      psi7a delta1 phi5 phi6 : ℕ) :
    Fintype.card
        (TermOneRankIndex pref r13 deltaTail omega1 omega2 vBlock gammaBar
          sigma1 sigma2 d0Right psi7a delta1 phi5 phi6) =
      pref +
        ((r13 + deltaTail + omega1 + omega2 + vBlock + gammaBar) +
          ((sigma1 + sigma2 + d0Right) + (psi7a + delta1 + phi5 + phi6))) := by
  simp [TermOneRankIndex]
  omega

/-- The Lemma 7.2 rank coordinate block as a `Fin` interval. -/
def termOneRankIndexEquivFin
    (pref r13 deltaTail omega1 omega2 vBlock gammaBar sigma1 sigma2 d0Right
      psi7a delta1 phi5 phi6 : ℕ) :
    TermOneRankIndex pref r13 deltaTail omega1 omega2 vBlock gammaBar sigma1
        sigma2 d0Right psi7a delta1 phi5 phi6 ≃
      Fin
        (pref +
          ((r13 + deltaTail + omega1 + omega2 + vBlock + gammaBar) +
            ((sigma1 + sigma2 + d0Right) + (psi7a + delta1 + phi5 + phi6)))) :=
  Fintype.equivFinOfCardEq
    (card_termOneRankIndex pref r13 deltaTail omega1 omega2 vBlock gammaBar
      sigma1 sigma2 d0Right psi7a delta1 phi5 phi6)

/--
Frequency tuples over the Lemma 7.2 rank block are equivalent to the
`Fin (pref + (t + (p + q)))` tuples of the prefix form of Lemma 3.20.
-/
def termOneRankTupleEquiv
    (V : Type*) (pref r13 deltaTail omega1 omega2 vBlock gammaBar sigma1
      sigma2 d0Right psi7a delta1 phi5 phi6 : ℕ) :
    (TermOneRankIndex pref r13 deltaTail omega1 omega2 vBlock gammaBar sigma1
        sigma2 d0Right psi7a delta1 phi5 phi6 → V) ≃
      (Fin
          (pref +
            ((r13 + deltaTail + omega1 + omega2 + vBlock + gammaBar) +
              ((sigma1 + sigma2 + d0Right) +
                (psi7a + delta1 + phi5 + phi6)))) → V) :=
  Equiv.arrowCongr
    (termOneRankIndexEquivFin pref r13 deltaTail omega1 omega2 vBlock gammaBar
      sigma1 sigma2 d0Right psi7a delta1 phi5 phi6)
    (Equiv.refl V)

/-- Cardinality of Lemma 7.2 rank-frequency tuples over a finite value alphabet. -/
@[simp] theorem card_termOneRankFrequencyTuples
    (V : Type*) [Fintype V] [DecidableEq V]
    (pref r13 deltaTail omega1 omega2 vBlock gammaBar sigma1 sigma2 d0Right
      psi7a delta1 phi5 phi6 : ℕ) :
    Fintype.card
        (TermOneRankIndex pref r13 deltaTail omega1 omega2 vBlock gammaBar
          sigma1 sigma2 d0Right psi7a delta1 phi5 phi6 → V) =
      Fintype.card V ^
        (pref +
          ((r13 + deltaTail + omega1 + omega2 + vBlock + gammaBar) +
            ((sigma1 + sigma2 + d0Right) + (psi7a + delta1 + phi5 + phi6)))) := by
  classical
  rw [Fintype.card_fun, card_termOneRankIndex]

/-- The Lemma 7.2 denominator block `t + 2p + q`. -/
abbrev TermOneDenomIndex
    (r13 deltaTail omega1 omega2 vBlock gammaBar sigma1 sigma2 d0Right psi7a
      delta1 phi5 phi6 : ℕ) :=
  ((TermOneTIndex r13 deltaTail omega1 omega2 vBlock gammaBar ⊕
      TermOnePIndex sigma1 sigma2 d0Right) ⊕
    TermOnePIndex sigma1 sigma2 d0Right) ⊕
      TermOneQIndex psi7a delta1 phi5 phi6

instance instDecidableEqTermOneDenomIndex
    (r13 deltaTail omega1 omega2 vBlock gammaBar sigma1 sigma2 d0Right psi7a
      delta1 phi5 phi6 : ℕ) :
    DecidableEq
      (TermOneDenomIndex r13 deltaTail omega1 omega2 vBlock gammaBar sigma1
        sigma2 d0Right psi7a delta1 phi5 phi6) := by
  exact Classical.decEq _

@[simp] theorem card_termOneDenomIndex
    (r13 deltaTail omega1 omega2 vBlock gammaBar sigma1 sigma2 d0Right psi7a
      delta1 phi5 phi6 : ℕ) :
    Fintype.card
        (TermOneDenomIndex r13 deltaTail omega1 omega2 vBlock gammaBar sigma1
          sigma2 d0Right psi7a delta1 phi5 phi6) =
      FourWiseGeneral.termOneDim r13 deltaTail omega1 omega2 vBlock gammaBar
        sigma1 sigma2 d0Right psi7a delta1 phi5 phi6 := by
  simp [TermOneDenomIndex, FourWiseGeneral.termOneDim]
  omega

/-- The full Lemma 7.2 denominator block as a `Fin` interval of length `d₁`. -/
def termOneDenomIndexEquivFin
    (r13 deltaTail omega1 omega2 vBlock gammaBar sigma1 sigma2 d0Right psi7a
      delta1 phi5 phi6 : ℕ) :
    TermOneDenomIndex r13 deltaTail omega1 omega2 vBlock gammaBar sigma1 sigma2
        d0Right psi7a delta1 phi5 phi6 ≃
      Fin
        (FourWiseGeneral.termOneDim r13 deltaTail omega1 omega2 vBlock gammaBar
          sigma1 sigma2 d0Right psi7a delta1 phi5 phi6) :=
  Fintype.equivFinOfCardEq
    (card_termOneDenomIndex r13 deltaTail omega1 omega2 vBlock gammaBar sigma1
      sigma2 d0Right psi7a delta1 phi5 phi6)

/--
Frequency tuples over the Lemma 7.2 denominator block are equivalent to the
`Fin d₁` tuples of the `Fin`-indexed statements of Lemma 3.20.
-/
def termOneDenomTupleEquiv
    (V : Type*) (r13 deltaTail omega1 omega2 vBlock gammaBar sigma1 sigma2
      d0Right psi7a delta1 phi5 phi6 : ℕ) :
    (TermOneDenomIndex r13 deltaTail omega1 omega2 vBlock gammaBar sigma1
        sigma2 d0Right psi7a delta1 phi5 phi6 → V) ≃
      (Fin
          (FourWiseGeneral.termOneDim r13 deltaTail omega1 omega2 vBlock
            gammaBar sigma1 sigma2 d0Right psi7a delta1 phi5 phi6) → V) :=
  Equiv.arrowCongr
    (termOneDenomIndexEquivFin r13 deltaTail omega1 omega2 vBlock gammaBar
      sigma1 sigma2 d0Right psi7a delta1 phi5 phi6)
    (Equiv.refl V)

/-- Cardinality of Lemma 7.2 denominator-frequency tuples over a finite value alphabet. -/
@[simp] theorem card_termOneDenomFrequencyTuples
    (V : Type*) [Fintype V] [DecidableEq V]
    (r13 deltaTail omega1 omega2 vBlock gammaBar sigma1 sigma2 d0Right psi7a
      delta1 phi5 phi6 : ℕ) :
    Fintype.card
        (TermOneDenomIndex r13 deltaTail omega1 omega2 vBlock gammaBar sigma1
          sigma2 d0Right psi7a delta1 phi5 phi6 → V) =
      Fintype.card V ^
        FourWiseGeneral.termOneDim r13 deltaTail omega1 omega2 vBlock gammaBar
          sigma1 sigma2 d0Right psi7a delta1 phi5 phi6 := by
  classical
  rw [Fintype.card_fun, card_termOneDenomIndex]

/-- Lemma 7.3 `t`-block: `r(4) ∖ r(2)`, `Δ_{[2:m]}`, `Ω₁`, `Ω₂`, `Γ` and `Ψ₇b`. -/
abbrev TermTwoTIndex
    (r24 deltaTail omega1 omega2 gamma psi7b : ℕ) :=
  (((((Fin r24 ⊕ Fin deltaTail) ⊕ Fin omega1) ⊕ Fin omega2) ⊕
    Fin gamma) ⊕ Fin psi7b)

@[simp] theorem card_termTwoTIndex
    (r24 deltaTail omega1 omega2 gamma psi7b : ℕ) :
    Fintype.card (TermTwoTIndex r24 deltaTail omega1 omega2 gamma psi7b) =
      r24 + deltaTail + omega1 + omega2 + gamma + psi7b := by
  simp [TermTwoTIndex]

/-- The `t`-block in Lemma 7.3 as a `Fin` interval of its displayed length. -/
def termTwoTIndexEquivFin
    (r24 deltaTail omega1 omega2 gamma psi7b : ℕ) :
    TermTwoTIndex r24 deltaTail omega1 omega2 gamma psi7b ≃
      Fin (r24 + deltaTail + omega1 + omega2 + gamma + psi7b) :=
  Fintype.equivFinOfCardEq
    (card_termTwoTIndex r24 deltaTail omega1 omega2 gamma psi7b)

/-- Lemma 7.3 `p`-block: `Σ₁`, `Σ₃`, `Φ₅`, and `Ψ₇a`. -/
abbrev TermTwoPIndex (sigma1 sigma3 phi5 psi7a : ℕ) :=
  (((Fin sigma1 ⊕ Fin sigma3) ⊕ Fin phi5) ⊕ Fin psi7a)

@[simp] theorem card_termTwoPIndex (sigma1 sigma3 phi5 psi7a : ℕ) :
    Fintype.card (TermTwoPIndex sigma1 sigma3 phi5 psi7a) =
      sigma1 + sigma3 + phi5 + psi7a := by
  simp [TermTwoPIndex]

/-- The `p`-block in Lemma 7.3 as a `Fin` interval of its displayed length. -/
def termTwoPIndexEquivFin (sigma1 sigma3 phi5 psi7a : ℕ) :
    TermTwoPIndex sigma1 sigma3 phi5 psi7a ≃
      Fin (sigma1 + sigma3 + phi5 + psi7a) :=
  Fintype.equivFinOfCardEq (card_termTwoPIndex sigma1 sigma3 phi5 psi7a)

/-- Lemma 7.3 `q`-block: `Σ₂`, `Σ₄`, `Φ₆`, and `Δ₁`. -/
abbrev TermTwoQIndex (sigma2 sigma4 phi6 delta1 : ℕ) :=
  (((Fin sigma2 ⊕ Fin sigma4) ⊕ Fin phi6) ⊕ Fin delta1)

@[simp] theorem card_termTwoQIndex (sigma2 sigma4 phi6 delta1 : ℕ) :
    Fintype.card (TermTwoQIndex sigma2 sigma4 phi6 delta1) =
      sigma2 + sigma4 + phi6 + delta1 := by
  simp [TermTwoQIndex]

/-- The `q`-block in Lemma 7.3 as a `Fin` interval of its displayed length. -/
def termTwoQIndexEquivFin (sigma2 sigma4 phi6 delta1 : ℕ) :
    TermTwoQIndex sigma2 sigma4 phi6 delta1 ≃
      Fin (sigma2 + sigma4 + phi6 + delta1) :=
  Fintype.equivFinOfCardEq (card_termTwoQIndex sigma2 sigma4 phi6 delta1)

/-- The Lemma 7.3 rank tail block `t + p + q`. -/
abbrev TermTwoRankTailIndex
    (r24 deltaTail omega1 omega2 gamma psi7b sigma1 sigma3 phi5 psi7a sigma2
      sigma4 phi6 delta1 : ℕ) :=
  (TermTwoTIndex r24 deltaTail omega1 omega2 gamma psi7b ⊕
    TermTwoPIndex sigma1 sigma3 phi5 psi7a) ⊕
      TermTwoQIndex sigma2 sigma4 phi6 delta1

@[simp] theorem card_termTwoRankTailIndex
    (r24 deltaTail omega1 omega2 gamma psi7b sigma1 sigma3 phi5 psi7a sigma2
      sigma4 phi6 delta1 : ℕ) :
    Fintype.card
        (TermTwoRankTailIndex r24 deltaTail omega1 omega2 gamma psi7b sigma1
          sigma3 phi5 psi7a sigma2 sigma4 phi6 delta1) =
      (r24 + deltaTail + omega1 + omega2 + gamma + psi7b) +
        ((sigma1 + sigma3 + phi5 + psi7a) +
          (sigma2 + sigma4 + phi6 + delta1)) := by
  simp [TermTwoRankTailIndex]
  omega

/-- The Lemma 7.3 rank coordinate block `pref + (t + (p + q))`. -/
abbrev TermTwoRankIndex
    (pref r24 deltaTail omega1 omega2 gamma psi7b sigma1 sigma3 phi5 psi7a
      sigma2 sigma4 phi6 delta1 : ℕ) :=
  Fin pref ⊕
    TermTwoRankTailIndex r24 deltaTail omega1 omega2 gamma psi7b sigma1 sigma3
      phi5 psi7a sigma2 sigma4 phi6 delta1

instance instDecidableEqTermTwoRankIndex
    (pref r24 deltaTail omega1 omega2 gamma psi7b sigma1 sigma3 phi5 psi7a
      sigma2 sigma4 phi6 delta1 : ℕ) :
    DecidableEq
      (TermTwoRankIndex pref r24 deltaTail omega1 omega2 gamma psi7b sigma1
        sigma3 phi5 psi7a sigma2 sigma4 phi6 delta1) := by
  exact Classical.decEq _

@[simp] theorem card_termTwoRankIndex
    (pref r24 deltaTail omega1 omega2 gamma psi7b sigma1 sigma3 phi5 psi7a
      sigma2 sigma4 phi6 delta1 : ℕ) :
    Fintype.card
        (TermTwoRankIndex pref r24 deltaTail omega1 omega2 gamma psi7b sigma1
          sigma3 phi5 psi7a sigma2 sigma4 phi6 delta1) =
      pref +
        ((r24 + deltaTail + omega1 + omega2 + gamma + psi7b) +
          ((sigma1 + sigma3 + phi5 + psi7a) +
            (sigma2 + sigma4 + phi6 + delta1))) := by
  simp [TermTwoRankIndex]
  omega

/-- The Lemma 7.3 rank coordinate block as a `Fin` interval. -/
def termTwoRankIndexEquivFin
    (pref r24 deltaTail omega1 omega2 gamma psi7b sigma1 sigma3 phi5 psi7a
      sigma2 sigma4 phi6 delta1 : ℕ) :
    TermTwoRankIndex pref r24 deltaTail omega1 omega2 gamma psi7b sigma1 sigma3
        phi5 psi7a sigma2 sigma4 phi6 delta1 ≃
      Fin
        (pref +
          ((r24 + deltaTail + omega1 + omega2 + gamma + psi7b) +
            ((sigma1 + sigma3 + phi5 + psi7a) +
              (sigma2 + sigma4 + phi6 + delta1)))) :=
  Fintype.equivFinOfCardEq
    (card_termTwoRankIndex pref r24 deltaTail omega1 omega2 gamma psi7b sigma1
      sigma3 phi5 psi7a sigma2 sigma4 phi6 delta1)

/--
Frequency tuples over the Lemma 7.3 rank block are equivalent to the
`Fin (pref + (t + (p + q)))` tuples of the prefix form of Lemma 3.20.
-/
def termTwoRankTupleEquiv
    (V : Type*) (pref r24 deltaTail omega1 omega2 gamma psi7b sigma1 sigma3
      phi5 psi7a sigma2 sigma4 phi6 delta1 : ℕ) :
    (TermTwoRankIndex pref r24 deltaTail omega1 omega2 gamma psi7b sigma1
        sigma3 phi5 psi7a sigma2 sigma4 phi6 delta1 → V) ≃
      (Fin
          (pref +
            ((r24 + deltaTail + omega1 + omega2 + gamma + psi7b) +
              ((sigma1 + sigma3 + phi5 + psi7a) +
                (sigma2 + sigma4 + phi6 + delta1)))) → V) :=
  Equiv.arrowCongr
    (termTwoRankIndexEquivFin pref r24 deltaTail omega1 omega2 gamma psi7b
      sigma1 sigma3 phi5 psi7a sigma2 sigma4 phi6 delta1)
    (Equiv.refl V)

/-- Cardinality of Lemma 7.3 rank-frequency tuples over a finite value alphabet. -/
@[simp] theorem card_termTwoRankFrequencyTuples
    (V : Type*) [Fintype V] [DecidableEq V]
    (pref r24 deltaTail omega1 omega2 gamma psi7b sigma1 sigma3 phi5 psi7a
      sigma2 sigma4 phi6 delta1 : ℕ) :
    Fintype.card
        (TermTwoRankIndex pref r24 deltaTail omega1 omega2 gamma psi7b sigma1
          sigma3 phi5 psi7a sigma2 sigma4 phi6 delta1 → V) =
      Fintype.card V ^
        (pref +
          ((r24 + deltaTail + omega1 + omega2 + gamma + psi7b) +
            ((sigma1 + sigma3 + phi5 + psi7a) +
              (sigma2 + sigma4 + phi6 + delta1)))) := by
  classical
  rw [Fintype.card_fun, card_termTwoRankIndex]

/-- The Lemma 7.3 denominator block `t + 2p + q`. -/
abbrev TermTwoDenomIndex
    (r24 deltaTail omega1 omega2 gamma psi7b sigma1 sigma3 phi5 psi7a sigma2
      sigma4 phi6 delta1 : ℕ) :=
  ((TermTwoTIndex r24 deltaTail omega1 omega2 gamma psi7b ⊕
      TermTwoPIndex sigma1 sigma3 phi5 psi7a) ⊕
    TermTwoPIndex sigma1 sigma3 phi5 psi7a) ⊕
      TermTwoQIndex sigma2 sigma4 phi6 delta1

instance instDecidableEqTermTwoDenomIndex
    (r24 deltaTail omega1 omega2 gamma psi7b sigma1 sigma3 phi5 psi7a sigma2
      sigma4 phi6 delta1 : ℕ) :
    DecidableEq
      (TermTwoDenomIndex r24 deltaTail omega1 omega2 gamma psi7b sigma1 sigma3
        phi5 psi7a sigma2 sigma4 phi6 delta1) := by
  exact Classical.decEq _

@[simp] theorem card_termTwoDenomIndex
    (r24 deltaTail omega1 omega2 gamma psi7b sigma1 sigma3 phi5 psi7a sigma2
      sigma4 phi6 delta1 : ℕ) :
    Fintype.card
        (TermTwoDenomIndex r24 deltaTail omega1 omega2 gamma psi7b sigma1
          sigma3 phi5 psi7a sigma2 sigma4 phi6 delta1) =
      FourWiseGeneral.termTwoDim r24 deltaTail omega1 omega2 gamma psi7b sigma1
        sigma3 phi5 psi7a sigma2 sigma4 phi6 delta1 := by
  simp [TermTwoDenomIndex, FourWiseGeneral.termTwoDim]
  omega

/-- The full Lemma 7.3 denominator block as a `Fin` interval of length `d₂`. -/
def termTwoDenomIndexEquivFin
    (r24 deltaTail omega1 omega2 gamma psi7b sigma1 sigma3 phi5 psi7a sigma2
      sigma4 phi6 delta1 : ℕ) :
    TermTwoDenomIndex r24 deltaTail omega1 omega2 gamma psi7b sigma1 sigma3
        phi5 psi7a sigma2 sigma4 phi6 delta1 ≃
      Fin
        (FourWiseGeneral.termTwoDim r24 deltaTail omega1 omega2 gamma psi7b
          sigma1 sigma3 phi5 psi7a sigma2 sigma4 phi6 delta1) :=
  Fintype.equivFinOfCardEq
    (card_termTwoDenomIndex r24 deltaTail omega1 omega2 gamma psi7b sigma1
      sigma3 phi5 psi7a sigma2 sigma4 phi6 delta1)

/--
Frequency tuples over the Lemma 7.3 denominator block are equivalent to the
`Fin d₂` tuples of the `Fin`-indexed statements of Lemma 3.20.
-/
def termTwoDenomTupleEquiv
    (V : Type*) (r24 deltaTail omega1 omega2 gamma psi7b sigma1 sigma3 phi5
      psi7a sigma2 sigma4 phi6 delta1 : ℕ) :
    (TermTwoDenomIndex r24 deltaTail omega1 omega2 gamma psi7b sigma1 sigma3
        phi5 psi7a sigma2 sigma4 phi6 delta1 → V) ≃
      (Fin
          (FourWiseGeneral.termTwoDim r24 deltaTail omega1 omega2 gamma psi7b
            sigma1 sigma3 phi5 psi7a sigma2 sigma4 phi6 delta1) → V) :=
  Equiv.arrowCongr
    (termTwoDenomIndexEquivFin r24 deltaTail omega1 omega2 gamma psi7b sigma1
      sigma3 phi5 psi7a sigma2 sigma4 phi6 delta1)
    (Equiv.refl V)

/-- Cardinality of Lemma 7.3 denominator-frequency tuples over a finite value alphabet. -/
@[simp] theorem card_termTwoDenomFrequencyTuples
    (V : Type*) [Fintype V] [DecidableEq V]
    (r24 deltaTail omega1 omega2 gamma psi7b sigma1 sigma3 phi5 psi7a sigma2
      sigma4 phi6 delta1 : ℕ) :
    Fintype.card
        (TermTwoDenomIndex r24 deltaTail omega1 omega2 gamma psi7b sigma1 sigma3
          phi5 psi7a sigma2 sigma4 phi6 delta1 → V) =
      Fintype.card V ^
        FourWiseGeneral.termTwoDim r24 deltaTail omega1 omega2 gamma psi7b
          sigma1 sigma3 phi5 psi7a sigma2 sigma4 phi6 delta1 := by
  classical
  rw [Fintype.card_fun, card_termTwoDenomIndex]

/-- The Section 7 ambient coordinate blocks, counted as in `FourWiseGeneral.ambientDim`. -/
abbrev AmbientIndex
    (g rRows v d0Left d0Right delta1 deltaTail omega1 omega2 gamma gammaBar w
      sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a psi7b : ℕ) :=
  Fin
    (FourWiseGeneral.ambientDim g rRows v d0Left d0Right delta1 deltaTail omega1
      omega2 gamma gammaBar w sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a
      psi7b)

@[simp] theorem card_ambientIndex
    (g rRows v d0Left d0Right delta1 deltaTail omega1 omega2 gamma gammaBar w
      sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a psi7b : ℕ) :
    Fintype.card
        (AmbientIndex g rRows v d0Left d0Right delta1 deltaTail omega1 omega2
          gamma gammaBar w sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a psi7b) =
      FourWiseGeneral.ambientDim g rRows v d0Left d0Right delta1 deltaTail
        omega1 omega2 gamma gammaBar w sigma1 sigma2 sigma3 sigma4 phi5 phi6
        psi7a psi7b := by
  simp [AmbientIndex]

/--
The number of static Section 7 ambient coordinates, those outside the live `K` variables:
`|g| + |r| + |v|`, both copies of `Δ_{[2:m]}`, `Ω₁`, `Ω₂`, then `|Γ| + |Γ̄| + |w| + |Ψ₇b|`.
-/
def cleanKAmbientStaticDim
    (g rRows v deltaTail omega1 omega2 gamma gammaBar w psi7b : ℕ) : ℕ :=
  g + rRows + v + (2 * deltaTail + 2 * omega1 + 2 * omega2) +
    (gamma + gammaBar) + w + psi7b

/-- The index type of the static ambient coordinates, those outside the cleaned `K` variables. -/
abbrev CleanKAmbientStaticIndex
    (g rRows v deltaTail omega1 omega2 gamma gammaBar w psi7b : ℕ) :=
  ((((((((Fin g ⊕ Fin rRows) ⊕ Fin v) ⊕ TwiceIndex deltaTail) ⊕
          TwiceIndex omega1) ⊕
        TwiceIndex omega2) ⊕
      Fin gamma) ⊕
    Fin gammaBar) ⊕
      Fin w) ⊕
    Fin psi7b

instance instDecidableEqCleanKAmbientStaticIndex
    (g rRows v deltaTail omega1 omega2 gamma gammaBar w psi7b : ℕ) :
    DecidableEq
      (CleanKAmbientStaticIndex g rRows v deltaTail omega1 omega2 gamma gammaBar
        w psi7b) := by
  exact Classical.decEq _

@[simp] theorem card_cleanKAmbientStaticIndex
    (g rRows v deltaTail omega1 omega2 gamma gammaBar w psi7b : ℕ) :
    Fintype.card
        (CleanKAmbientStaticIndex g rRows v deltaTail omega1 omega2 gamma
          gammaBar w psi7b) =
      cleanKAmbientStaticDim g rRows v deltaTail omega1 omega2 gamma gammaBar w
        psi7b := by
  simp [CleanKAmbientStaticIndex, cleanKAmbientStaticDim]
  omega

/-- The number of static plus live coordinates, `cleanKAmbientStaticDim + cleanKLiveDim`. -/
def cleanKAmbientSplitDim
    (g rRows v deltaTail omega1 omega2 gamma gammaBar w psi7b sigma1 sigma2
      sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 : ℕ) : ℕ :=
  cleanKAmbientStaticDim g rRows v deltaTail omega1 omega2 gamma gammaBar w
      psi7b +
    cleanKLiveDim sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1

/--
The Section 7 ambient index type split as static coordinates plus the cleaned `K` variables.
-/
abbrev CleanKAmbientSplitIndex
    (g rRows v deltaTail omega1 omega2 gamma gammaBar w psi7b sigma1 sigma2
      sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 : ℕ) :=
  CleanKAmbientStaticIndex g rRows v deltaTail omega1 omega2 gamma gammaBar w
      psi7b ⊕
    CleanKVariableIndex sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right
      delta1

@[simp] theorem card_cleanKAmbientSplitIndex
    (g rRows v deltaTail omega1 omega2 gamma gammaBar w psi7b sigma1 sigma2
      sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 : ℕ) :
    Fintype.card
        (CleanKAmbientSplitIndex g rRows v deltaTail omega1 omega2 gamma
          gammaBar w psi7b sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a
          d0Right delta1) =
      cleanKAmbientSplitDim g rRows v deltaTail omega1 omega2 gamma gammaBar w
        psi7b sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 := by
  rw [Fintype.card_sum, card_cleanKAmbientStaticIndex, card_cleanKVariableIndex]
  rfl

/--
The split ambient index type has the paper's ambient dimension `ambientDim` once
`|Ψ₇a| = |Δ₀'|`.
-/
theorem cleanKAmbientSplitDim_eq_ambientDim_of_hpsi
    {g rRows v d0Left d0Right delta1 deltaTail omega1 omega2 gamma gammaBar w
      sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a psi7b : ℕ}
    (hpsi : psi7a = d0Left) :
    cleanKAmbientSplitDim g rRows v deltaTail omega1 omega2 gamma gammaBar w
        psi7b sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 =
      FourWiseGeneral.ambientDim g rRows v d0Left d0Right delta1 deltaTail
        omega1 omega2 gamma gammaBar w sigma1 sigma2 sigma3 sigma4 phi5 phi6
        psi7a psi7b := by
  dsimp [cleanKAmbientSplitDim, cleanKAmbientStaticDim, cleanKLiveDim,
    cleanKAYZDim, cleanKPQDim, FourWiseGeneral.ambientDim]
  omega

@[simp] theorem card_cleanKAmbientSplitIndex_eq_ambientDim_of_hpsi
    {g rRows v d0Left d0Right delta1 deltaTail omega1 omega2 gamma gammaBar w
      sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a psi7b : ℕ}
    (hpsi : psi7a = d0Left) :
    Fintype.card
        (CleanKAmbientSplitIndex g rRows v deltaTail omega1 omega2 gamma
          gammaBar w psi7b sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a
          d0Right delta1) =
      FourWiseGeneral.ambientDim g rRows v d0Left d0Right delta1 deltaTail
        omega1 omega2 gamma gammaBar w sigma1 sigma2 sigma3 sigma4 phi5 phi6
        psi7a psi7b := by
  rw [card_cleanKAmbientSplitIndex,
    cleanKAmbientSplitDim_eq_ambientDim_of_hpsi hpsi]

/--
An equivalence from the split index type `CleanKAmbientSplitIndex` to the `Fin`-indexed ambient
index type `AmbientIndex` of the Section 7 estimates, for `|Ψ₇a| = |Δ₀'|`. It is an
arbitrary equivalence obtained from the equality of cardinalities.
-/
def cleanKAmbientSplitEquivAmbient
    (g rRows v d0Left d0Right delta1 deltaTail omega1 omega2 gamma gammaBar w
      sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a psi7b : ℕ)
    (hpsi : psi7a = d0Left) :
    CleanKAmbientSplitIndex g rRows v deltaTail omega1 omega2 gamma gammaBar w
        psi7b sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 ≃
      AmbientIndex g rRows v d0Left d0Right delta1 deltaTail omega1 omega2
        gamma gammaBar w sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a psi7b :=
  Fintype.equivFinOfCardEq
    (card_cleanKAmbientSplitIndex_eq_ambientDim_of_hpsi hpsi)

/-- The row blocks of the third input matrix in Lemma 7.4.
The summands follow the paper order
`g, r(3), a_1, a_2, a_3, a_4, (p+q)_{Δ₀'}, (p+q)_{Δ₀''},
(p+q)_{Δ₁}, (p+q)_{Δtail}, (p+q)_{Ω₁},
(p+q)_{Ω₂}, u_Γ, u_Γ̄, w`. Indexing by this sum rather than by
`Fin (thirdInputRows ...)` lets a coordinatization of the basis in §5.5 say where each source row
lands.
-/
abbrev ThirdInputRowsIndex
    (g r3 sigma1 sigma2 sigma3 sigma4 d0Left d0Right delta1 deltaTail omega1
      omega2 gamma gammaBar w : ℕ) :=
  ((((((((((((((Fin g ⊕ Fin r3) ⊕ Fin sigma1) ⊕ Fin sigma2) ⊕ Fin sigma3) ⊕
            Fin sigma4) ⊕
          Fin d0Left) ⊕
        Fin d0Right) ⊕
      Fin delta1) ⊕
    Fin deltaTail) ⊕
      Fin omega1) ⊕
        Fin omega2) ⊕
          Fin gamma) ⊕
            Fin gammaBar) ⊕
              Fin w)

instance instDecidableEqThirdInputRowsIndex
    (g r3 sigma1 sigma2 sigma3 sigma4 d0Left d0Right delta1 deltaTail omega1
      omega2 gamma gammaBar w : ℕ) :
    DecidableEq
      (ThirdInputRowsIndex g r3 sigma1 sigma2 sigma3 sigma4 d0Left d0Right
        delta1 deltaTail omega1 omega2 gamma gammaBar w) := by
  exact Classical.decEq _

@[simp] theorem card_thirdInputRowsIndex
    (g r3 sigma1 sigma2 sigma3 sigma4 d0Left d0Right delta1 deltaTail omega1
      omega2 gamma gammaBar w : ℕ) :
    Fintype.card
        (ThirdInputRowsIndex g r3 sigma1 sigma2 sigma3 sigma4 d0Left d0Right
          delta1 deltaTail omega1 omega2 gamma gammaBar w) =
      FourWiseGeneral.thirdInputRows g r3 sigma1 sigma2 sigma3 sigma4 d0Left
        d0Right delta1 deltaTail omega1 omega2 gamma gammaBar w := by
  simp [ThirdInputRowsIndex, FourWiseGeneral.thirdInputRows]

/-- The row blocks of the second input matrix in Lemma 7.4.

The summands follow the paper order
`g, r(2), v, q_{Δ₀'}, q_{Δ₀''}, q_{Δ₁}, q_{Δtail},
q_{Ω₁}, q_{Ω₂}, w, z_{Ψ₁}, z_{Ψ₃}, z_{Ψ₅}, z_{Ψ₇a},
z_{Ψ₇b}`.
-/
abbrev SecondInputRowsIndex
    (g r2 v d0Left d0Right delta1 deltaTail omega1 omega2 w sigma1 sigma3 phi5
      psi7a psi7b : ℕ) :=
  ((((((((((((((Fin g ⊕ Fin r2) ⊕ Fin v) ⊕ Fin d0Left) ⊕ Fin d0Right) ⊕
            Fin delta1) ⊕
          Fin deltaTail) ⊕
        Fin omega1) ⊕
      Fin omega2) ⊕
    Fin w) ⊕
      Fin sigma1) ⊕
        Fin sigma3) ⊕
          Fin phi5) ⊕
            Fin psi7a) ⊕
              Fin psi7b)

instance instDecidableEqSecondInputRowsIndex
    (g r2 v d0Left d0Right delta1 deltaTail omega1 omega2 w sigma1 sigma3 phi5
      psi7a psi7b : ℕ) :
    DecidableEq
      (SecondInputRowsIndex g r2 v d0Left d0Right delta1 deltaTail omega1
        omega2 w sigma1 sigma3 phi5 psi7a psi7b) := by
  exact Classical.decEq _

@[simp] theorem card_secondInputRowsIndex
    (g r2 v d0Left d0Right delta1 deltaTail omega1 omega2 w sigma1 sigma3 phi5
      psi7a psi7b : ℕ) :
    Fintype.card
        (SecondInputRowsIndex g r2 v d0Left d0Right delta1 deltaTail omega1
          omega2 w sigma1 sigma3 phi5 psi7a psi7b) =
      FourWiseGeneral.secondInputRows g r2 v d0Left d0Right delta1 deltaTail
        omega1 omega2 w sigma1 sigma3 phi5 psi7a psi7b := by
  simp [SecondInputRowsIndex, FourWiseGeneral.secondInputRows]

/-- The row blocks of the first input matrix `M₁` in Lemma 7.4.

The summands follow the paper order
`g, r(1), v, p_{Δ₀'}, p_{Δ₀''}, p_{Δ₁}, p_{Δtail}, p_{Ω₁}, p_{Ω₂},
u_Γ, u_Γ̄, y_{Φ₁=Σ₁}, y_{Φ₂=Σ₂}, y_{Φ₅}, y_{Φ₆}`. -/
abbrev FirstInputRowsIndex
    (g r1 v d0Left d0Right delta1 deltaTail omega1 omega2 gamma gammaBar sigma1
      sigma2 phi5 phi6 : ℕ) :=
  ((((((((((((((Fin g ⊕ Fin r1) ⊕ Fin v) ⊕ Fin d0Left) ⊕ Fin d0Right) ⊕
            Fin delta1) ⊕
          Fin deltaTail) ⊕
        Fin omega1) ⊕
      Fin omega2) ⊕
    Fin gamma) ⊕
      Fin gammaBar) ⊕
        Fin sigma1) ⊕
          Fin sigma2) ⊕
            Fin phi5) ⊕
              Fin phi6)

instance instDecidableEqFirstInputRowsIndex
    (g r1 v d0Left d0Right delta1 deltaTail omega1 omega2 gamma gammaBar sigma1
      sigma2 phi5 phi6 : ℕ) :
    DecidableEq
      (FirstInputRowsIndex g r1 v d0Left d0Right delta1 deltaTail omega1 omega2
        gamma gammaBar sigma1 sigma2 phi5 phi6) := by
  exact Classical.decEq _

@[simp] theorem card_firstInputRowsIndex
    (g r1 v d0Left d0Right delta1 deltaTail omega1 omega2 gamma gammaBar sigma1
      sigma2 phi5 phi6 : ℕ) :
    Fintype.card
        (FirstInputRowsIndex g r1 v d0Left d0Right delta1 deltaTail omega1
          omega2 gamma gammaBar sigma1 sigma2 phi5 phi6) =
      FourWiseGeneral.firstInputRows g r1 v d0Left d0Right delta1 deltaTail
        omega1 omega2 gamma gammaBar sigma1 sigma2 phi5 phi6 := by
  simp [FirstInputRowsIndex, FourWiseGeneral.firstInputRows]

/-- The row blocks of the fourth input matrix `M₄` in Lemma 7.4.
The summands follow the row count of eq. (26) used by
`FourWiseGeneral.fourthInputRows`:
`g, r(4), v, p_{Δ₀'}, p_{Δ₀''}, p_{Δ₁}, q_{Δtail},
p_{Ω₁}, p_{Ω₂}, u_Γ, u_Γ̄, w, y_{Σ₁}, y_{Σ₂},
y_{Σ₃}, y_{Σ₄}, y_{Φ₅}, y_{Φ₆}, z_{Ψ₇a}, z_{Ψ₇b}`.

The `Δtail` summand is the `q` copy, not `p`. In eq. (26) the
row-4 `Δ_{[2:m]}` block is `A₉ = B₂ ∪ … ∪ B_m` with
`B_s = { q_j + σ(p_{Δ_[s+1:m]}) + σ(v,u) | j ∈ Δ_s }`, so its new coordinate is `q`, with `p`
occurring only inside the correction `σ(·)`. For `Ω₁, Ω₂` the new coordinate is `p`
(`A₁₀ = { p_i + σ(q_{Ω₁}) + σ(v,w) | i ∈ Ω₁ ∪ Ω₂ }`), matching Lemma 7.3's sum over
`r(4)∖r(2), u_Γ, p_{Ω₁∪Ω₂}, z_{Ψ₇b}, q_{Δ_{2..m}}`. This index type only records the block sizes,
and `|Δtail|` is the same for either copy; `Basis26.fourthSelectedPrivateStaticIndex` records
which copy is selected. -/
abbrev FourthInputRowsIndex
    (g r4 v d0Left d0Right delta1 deltaTail omega1 omega2 gamma gammaBar w
      sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a psi7b : ℕ) :=
  (((((((((((((((((((Fin g ⊕ Fin r4) ⊕ Fin v) ⊕ Fin d0Left) ⊕ Fin d0Right) ⊕
                    Fin delta1) ⊕
                  Fin deltaTail) ⊕
                Fin omega1) ⊕
              Fin omega2) ⊕
            Fin gamma) ⊕
          Fin gammaBar) ⊕
        Fin w) ⊕
      Fin sigma1) ⊕
    Fin sigma2) ⊕
      Fin sigma3) ⊕
        Fin sigma4) ⊕
          Fin phi5) ⊕
            Fin phi6) ⊕
              Fin psi7a) ⊕
                Fin psi7b)

instance instDecidableEqFourthInputRowsIndex
    (g r4 v d0Left d0Right delta1 deltaTail omega1 omega2 gamma gammaBar w
      sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a psi7b : ℕ) :
    DecidableEq
      (FourthInputRowsIndex g r4 v d0Left d0Right delta1 deltaTail omega1 omega2
        gamma gammaBar w sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a psi7b) := by
  exact Classical.decEq _

@[simp] theorem card_fourthInputRowsIndex
    (g r4 v d0Left d0Right delta1 deltaTail omega1 omega2 gamma gammaBar w
      sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a psi7b : ℕ) :
    Fintype.card
        (FourthInputRowsIndex g r4 v d0Left d0Right delta1 deltaTail omega1 omega2
          gamma gammaBar w sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a psi7b) =
      FourWiseGeneral.fourthInputRows g r4 v d0Left d0Right delta1 deltaTail
        omega1 omega2 gamma gammaBar w sigma1 sigma2 sigma3 sigma4 phi5 phi6
        psi7a psi7b := by
  simp only [FourthInputRowsIndex, Fintype.card_sum, Fintype.card_fin,
    FourWiseGeneral.fourthInputRows]

end Fourier.NormalForm
end Grassmann.Pseudorandom
