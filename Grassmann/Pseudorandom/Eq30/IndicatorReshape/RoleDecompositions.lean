import Grassmann.Pseudorandom.Eq30.IndicatorReshape.ForcedProductProjection

/-!
# Equation-(30) role decompositions on the forced support

Part of §7 of Khot–Minzer–Safra, *Pseudorandom sets in Grassmann graph have near-perfect
expansion* (ECCC TR18-006). The nine free blocks left on the forced equation-(29) support are
regrouped into the `(shared, left, freq)` roles of Lemma 7.2 (`Term₁`) and Lemma 7.3 (`Term₂`).
Each role block is identified with an assignment on the corresponding `p`- or `q`-block of
Lemma 3.20 (the restriction lemma with parameters `s, t, p, q`), so that the averages of
equation (30) can be evaluated on the domains of Lemma 3.20.
-/

noncomputable section

namespace Grassmann.Pseudorandom
namespace Fourier.NormalForm



namespace Eq29.ClearedFrequency

/-! ### Equation (30) role decompositions on the forced support -/

/-- Lemma 7.2 shared frequency blocks: `W`, `Y`, and `D`. -/
structure TermOneShared
    (V : Type*) (sigma1 sigma2 d0Right : ℕ) where
  W : Fin sigma1 → V
  Y : Fin sigma2 → V
  D : Fin d0Right → V

/-- Product representation of the Lemma 7.2 shared frequency blocks. -/
abbrev TermOneSharedTuple
    (V : Type*) (sigma1 sigma2 d0Right : ℕ) :=
  (Fin sigma1 → V) × (Fin sigma2 → V) × (Fin d0Right → V)

/-- The Lemma 7.2 shared record is the evident finite product. -/
def termOneSharedEquivTuple
    (V : Type*) (sigma1 sigma2 d0Right : ℕ) :
    TermOneShared V sigma1 sigma2 d0Right ≃
      TermOneSharedTuple V sigma1 sigma2 d0Right where
  toFun shared := (shared.W, shared.Y, shared.D)
  invFun
    | (W, Y, D) => { W := W, Y := Y, D := D }
  left_inv := by
    intro shared
    cases shared
    rfl
  right_inv := by
    rintro ⟨W, Y, D⟩
    rfl

instance instFintypeTermOneShared
    (V : Type*) [Fintype V] (sigma1 sigma2 d0Right : ℕ) :
    Fintype (TermOneShared V sigma1 sigma2 d0Right) :=
  Fintype.ofEquiv (TermOneSharedTuple V sigma1 sigma2 d0Right)
    (termOneSharedEquivTuple V sigma1 sigma2 d0Right).symm

instance instNonemptyTermOneShared
    (V : Type*) [Zero V] (sigma1 sigma2 d0Right : ℕ) :
    Nonempty (TermOneShared V sigma1 sigma2 d0Right) :=
  ⟨{ W := 0, Y := 0, D := 0 }⟩

/-- Cardinality of the Lemma 7.2 shared role block `(W,Y,D)`. -/
@[simp] theorem card_termOneShared
    (V : Type*) [Fintype V] (sigma1 sigma2 d0Right : ℕ) :
    Fintype.card (TermOneShared V sigma1 sigma2 d0Right) =
      Fintype.card V ^ (sigma1 + sigma2 + d0Right) := by
  classical
  rw [Fintype.card_congr
    (termOneSharedEquivTuple V sigma1 sigma2 d0Right)]
  simp [TermOneSharedTuple, Fintype.card_prod, Nat.pow_add, Nat.add_assoc]

/-- Lemma 7.2 private left frequency blocks: `Q`, `N`, `P`, and `T`. -/
structure TermOneLeft
    (V : Type*) (psi7a delta1 phi5 phi6 : ℕ) where
  Q : Fin psi7a → V
  N : Fin delta1 → V
  P : Fin phi5 → V
  T : Fin phi6 → V

/-- Product representation of the Lemma 7.2 private left frequency blocks. -/
abbrev TermOneLeftTuple
    (V : Type*) (psi7a delta1 phi5 phi6 : ℕ) :=
  (Fin psi7a → V) × (Fin delta1 → V) × (Fin phi5 → V) × (Fin phi6 → V)

/-- The Lemma 7.2 private-left record is the evident finite product. -/
def termOneLeftEquivTuple
    (V : Type*) (psi7a delta1 phi5 phi6 : ℕ) :
    TermOneLeft V psi7a delta1 phi5 phi6 ≃
      TermOneLeftTuple V psi7a delta1 phi5 phi6 where
  toFun left := (left.Q, left.N, left.P, left.T)
  invFun
    | (Q, N, P, T) => { Q := Q, N := N, P := P, T := T }
  left_inv := by
    intro left
    cases left
    rfl
  right_inv := by
    rintro ⟨Q, N, P, T⟩
    rfl

instance instFintypeTermOneLeft
    (V : Type*) [Fintype V] (psi7a delta1 phi5 phi6 : ℕ) :
    Fintype (TermOneLeft V psi7a delta1 phi5 phi6) :=
  Fintype.ofEquiv (TermOneLeftTuple V psi7a delta1 phi5 phi6)
    (termOneLeftEquivTuple V psi7a delta1 phi5 phi6).symm

instance instNonemptyTermOneLeft
    (V : Type*) [Zero V] (psi7a delta1 phi5 phi6 : ℕ) :
    Nonempty (TermOneLeft V psi7a delta1 phi5 phi6) :=
  ⟨{ Q := 0, N := 0, P := 0, T := 0 }⟩

/-- Cardinality of the Lemma 7.2 private-left role block `(Q,N,P,T)`. -/
@[simp] theorem card_termOneLeft
    (V : Type*) [Fintype V] (psi7a delta1 phi5 phi6 : ℕ) :
    Fintype.card (TermOneLeft V psi7a delta1 phi5 phi6) =
      Fintype.card V ^ (psi7a + delta1 + phi5 + phi6) := by
  classical
  rw [Fintype.card_congr
    (termOneLeftEquivTuple V psi7a delta1 phi5 phi6)]
  simp [TermOneLeftTuple, Fintype.card_prod, Nat.pow_add, Nat.add_assoc]

/-- Lemma 7.2 residual frequency blocks from the third factor: `Z` and `B`. -/
structure TermOneFreq
    (V : Type*) (sigma3 sigma4 : ℕ) where
  Z : Fin sigma3 → V
  B : Fin sigma4 → V

/-- Product representation of the Lemma 7.2 residual frequency blocks. -/
abbrev TermOneFreqTuple
    (V : Type*) (sigma3 sigma4 : ℕ) :=
  (Fin sigma3 → V) × (Fin sigma4 → V)

/-- The Lemma 7.2 residual-frequency record is the evident finite product. -/
def termOneFreqEquivTuple
    (V : Type*) (sigma3 sigma4 : ℕ) :
    TermOneFreq V sigma3 sigma4 ≃ TermOneFreqTuple V sigma3 sigma4 where
  toFun freq := (freq.Z, freq.B)
  invFun
    | (Z, B) => { Z := Z, B := B }
  left_inv := by
    intro freq
    cases freq
    rfl
  right_inv := by
    rintro ⟨Z, B⟩
    rfl

instance instFintypeTermOneFreq
    (V : Type*) [Fintype V] (sigma3 sigma4 : ℕ) :
    Fintype (TermOneFreq V sigma3 sigma4) :=
  Fintype.ofEquiv (TermOneFreqTuple V sigma3 sigma4)
    (termOneFreqEquivTuple V sigma3 sigma4).symm

instance instNonemptyTermOneFreq
    (V : Type*) [Zero V] (sigma3 sigma4 : ℕ) :
    Nonempty (TermOneFreq V sigma3 sigma4) :=
  ⟨{ Z := 0, B := 0 }⟩

/-- Cardinality of the Lemma 7.2 residual-frequency role block `(Z,B)`. -/
@[simp] theorem card_termOneFreq
    (V : Type*) [Fintype V] (sigma3 sigma4 : ℕ) :
    Fintype.card (TermOneFreq V sigma3 sigma4) =
      Fintype.card V ^ (sigma3 + sigma4) := by
  classical
  rw [Fintype.card_congr (termOneFreqEquivTuple V sigma3 sigma4)]
  simp [TermOneFreqTuple, Fintype.card_prod, Nat.pow_add]

/-- Lemma 7.3 shared frequency blocks: `W`, `Z`, `P`, and `Q`. -/
structure TermTwoShared
    (V : Type*) (sigma1 sigma3 phi5 psi7a : ℕ) where
  W : Fin sigma1 → V
  Z : Fin sigma3 → V
  P : Fin phi5 → V
  Q : Fin psi7a → V

/-- Product representation of the Lemma 7.3 shared frequency blocks. -/
abbrev TermTwoSharedTuple
    (V : Type*) (sigma1 sigma3 phi5 psi7a : ℕ) :=
  (Fin sigma1 → V) × (Fin sigma3 → V) × (Fin phi5 → V) × (Fin psi7a → V)

/-- The Lemma 7.3 shared record is the evident finite product. -/
def termTwoSharedEquivTuple
    (V : Type*) (sigma1 sigma3 phi5 psi7a : ℕ) :
    TermTwoShared V sigma1 sigma3 phi5 psi7a ≃
      TermTwoSharedTuple V sigma1 sigma3 phi5 psi7a where
  toFun shared := (shared.W, shared.Z, shared.P, shared.Q)
  invFun
    | (W, Z, P, Q) => { W := W, Z := Z, P := P, Q := Q }
  left_inv := by
    intro shared
    cases shared
    rfl
  right_inv := by
    rintro ⟨W, Z, P, Q⟩
    rfl

instance instFintypeTermTwoShared
    (V : Type*) [Fintype V] (sigma1 sigma3 phi5 psi7a : ℕ) :
    Fintype (TermTwoShared V sigma1 sigma3 phi5 psi7a) :=
  Fintype.ofEquiv (TermTwoSharedTuple V sigma1 sigma3 phi5 psi7a)
    (termTwoSharedEquivTuple V sigma1 sigma3 phi5 psi7a).symm

instance instNonemptyTermTwoShared
    (V : Type*) [Zero V] (sigma1 sigma3 phi5 psi7a : ℕ) :
    Nonempty (TermTwoShared V sigma1 sigma3 phi5 psi7a) :=
  ⟨{ W := 0, Z := 0, P := 0, Q := 0 }⟩

/-- Cardinality of the Lemma 7.3 shared role block `(W,Z,P,Q)`. -/
@[simp] theorem card_termTwoShared
    (V : Type*) [Fintype V] (sigma1 sigma3 phi5 psi7a : ℕ) :
    Fintype.card (TermTwoShared V sigma1 sigma3 phi5 psi7a) =
      Fintype.card V ^ (sigma1 + sigma3 + phi5 + psi7a) := by
  classical
  rw [Fintype.card_congr
    (termTwoSharedEquivTuple V sigma1 sigma3 phi5 psi7a)]
  simp [TermTwoSharedTuple, Fintype.card_prod, Nat.pow_add, Nat.add_assoc]

/-- Lemma 7.3 private left frequency blocks: `Y`, `B`, `T`, and `N`. -/
structure TermTwoLeft
    (V : Type*) (sigma2 sigma4 phi6 delta1 : ℕ) where
  Y : Fin sigma2 → V
  B : Fin sigma4 → V
  T : Fin phi6 → V
  N : Fin delta1 → V

/-- Product representation of the Lemma 7.3 private left frequency blocks. -/
abbrev TermTwoLeftTuple
    (V : Type*) (sigma2 sigma4 phi6 delta1 : ℕ) :=
  (Fin sigma2 → V) × (Fin sigma4 → V) × (Fin phi6 → V) × (Fin delta1 → V)

/-- The Lemma 7.3 private-left record is the evident finite product. -/
def termTwoLeftEquivTuple
    (V : Type*) (sigma2 sigma4 phi6 delta1 : ℕ) :
    TermTwoLeft V sigma2 sigma4 phi6 delta1 ≃
      TermTwoLeftTuple V sigma2 sigma4 phi6 delta1 where
  toFun left := (left.Y, left.B, left.T, left.N)
  invFun
    | (Y, B, T, N) => { Y := Y, B := B, T := T, N := N }
  left_inv := by
    intro left
    cases left
    rfl
  right_inv := by
    rintro ⟨Y, B, T, N⟩
    rfl

instance instFintypeTermTwoLeft
    (V : Type*) [Fintype V] (sigma2 sigma4 phi6 delta1 : ℕ) :
    Fintype (TermTwoLeft V sigma2 sigma4 phi6 delta1) :=
  Fintype.ofEquiv (TermTwoLeftTuple V sigma2 sigma4 phi6 delta1)
    (termTwoLeftEquivTuple V sigma2 sigma4 phi6 delta1).symm

instance instNonemptyTermTwoLeft
    (V : Type*) [Zero V] (sigma2 sigma4 phi6 delta1 : ℕ) :
    Nonempty (TermTwoLeft V sigma2 sigma4 phi6 delta1) :=
  ⟨{ Y := 0, B := 0, T := 0, N := 0 }⟩

/-- Cardinality of the Lemma 7.3 private-left role block `(Y,B,T,N)`. -/
@[simp] theorem card_termTwoLeft
    (V : Type*) [Fintype V] (sigma2 sigma4 phi6 delta1 : ℕ) :
    Fintype.card (TermTwoLeft V sigma2 sigma4 phi6 delta1) =
      Fintype.card V ^ (sigma2 + sigma4 + phi6 + delta1) := by
  classical
  rw [Fintype.card_congr
    (termTwoLeftEquivTuple V sigma2 sigma4 phi6 delta1)]
  simp [TermTwoLeftTuple, Fintype.card_prod, Nat.pow_add, Nat.add_assoc]

/--
Lemma 7.3 residual frequency block from the second factor.  The `S` and `X`
frequencies have already been forced to zero, leaving only `D`.
-/
structure TermTwoFreq
    (V : Type*) (d0Right : ℕ) where
  D : Fin d0Right → V

/-- Product representation of the Lemma 7.3 residual frequency block. -/
abbrev TermTwoFreqTuple
    (V : Type*) (d0Right : ℕ) :=
  Fin d0Right → V

/-- The Lemma 7.3 residual-frequency record is the evident finite product. -/
def termTwoFreqEquivTuple
    (V : Type*) (d0Right : ℕ) :
    TermTwoFreq V d0Right ≃ TermTwoFreqTuple V d0Right where
  toFun freq := freq.D
  invFun D := { D := D }
  left_inv := by
    intro freq
    cases freq
    rfl
  right_inv := by
    intro D
    rfl

instance instFintypeTermTwoFreq
    (V : Type*) [Fintype V] (d0Right : ℕ) :
    Fintype (TermTwoFreq V d0Right) :=
  Fintype.ofEquiv (TermTwoFreqTuple V d0Right)
    (termTwoFreqEquivTuple V d0Right).symm

instance instNonemptyTermTwoFreq
    (V : Type*) [Zero V] (d0Right : ℕ) :
    Nonempty (TermTwoFreq V d0Right) :=
  ⟨{ D := 0 }⟩

/-- Cardinality of the Lemma 7.3 residual-frequency role block `D`. -/
@[simp] theorem card_termTwoFreq
    (V : Type*) [Fintype V] (d0Right : ℕ) :
    Fintype.card (TermTwoFreq V d0Right) = Fintype.card V ^ d0Right := by
  classical
  rw [Fintype.card_congr (termTwoFreqEquivTuple V d0Right)]
  simp [TermTwoFreqTuple]

/--
The Lemma 7.2 shared role block `(W,Y,D)` is exactly an assignment on the
Lemma 3.20 `p`-block `TermOnePIndex = Sigma1 ⊕ Sigma2 ⊕ Delta0''`.
-/
def termOneSharedAssignmentEquiv
    (V : Type*) (sigma1 sigma2 d0Right : ℕ) :
    TermOneShared V sigma1 sigma2 d0Right ≃
      (TermOnePIndex sigma1 sigma2 d0Right → V) where
  toFun shared
    | Sum.inl (Sum.inl i) => shared.W i
    | Sum.inl (Sum.inr i) => shared.Y i
    | Sum.inr i => shared.D i
  invFun f :=
    {
      W := fun i => f (Sum.inl (Sum.inl i))
      Y := fun i => f (Sum.inl (Sum.inr i))
      D := fun i => f (Sum.inr i) }
  left_inv := by
    intro shared
    cases shared
    rfl
  right_inv := by
    intro f
    funext x
    rcases x with (⟨i | i⟩ | i) <;> rfl

/--
The Lemma 7.2 private-left role block `(Q,N,P,T)` is exactly an assignment on
the Lemma 3.20 `q`-block
`TermOneQIndex = Psi7a ⊕ Delta1 ⊕ Phi5 ⊕ Phi6`.
-/
def termOneLeftAssignmentEquiv
    (V : Type*) (psi7a delta1 phi5 phi6 : ℕ) :
    TermOneLeft V psi7a delta1 phi5 phi6 ≃
      (TermOneQIndex psi7a delta1 phi5 phi6 → V) where
  toFun left
    | Sum.inl (Sum.inl (Sum.inl i)) => left.Q i
    | Sum.inl (Sum.inl (Sum.inr i)) => left.N i
    | Sum.inl (Sum.inr i) => left.P i
    | Sum.inr i => left.T i
  invFun f :=
    {
      Q := fun i => f (Sum.inl (Sum.inl (Sum.inl i)))
      N := fun i => f (Sum.inl (Sum.inl (Sum.inr i)))
      P := fun i => f (Sum.inl (Sum.inr i))
      T := fun i => f (Sum.inr i) }
  left_inv := by
    intro left
    cases left
    rfl
  right_inv := by
    intro f
    funext x
    rcases x with (((i | i) | i) | i) <;> rfl

/--
The Lemma 7.3 shared role block `(W,Z,P,Q)` is exactly an assignment on the
Lemma 3.20 `p`-block
`TermTwoPIndex = Sigma1 ⊕ Sigma3 ⊕ Phi5 ⊕ Psi7a`.
-/
def termTwoSharedAssignmentEquiv
    (V : Type*) (sigma1 sigma3 phi5 psi7a : ℕ) :
    TermTwoShared V sigma1 sigma3 phi5 psi7a ≃
      (TermTwoPIndex sigma1 sigma3 phi5 psi7a → V) where
  toFun shared
    | Sum.inl (Sum.inl (Sum.inl i)) => shared.W i
    | Sum.inl (Sum.inl (Sum.inr i)) => shared.Z i
    | Sum.inl (Sum.inr i) => shared.P i
    | Sum.inr i => shared.Q i
  invFun f :=
    {
      W := fun i => f (Sum.inl (Sum.inl (Sum.inl i)))
      Z := fun i => f (Sum.inl (Sum.inl (Sum.inr i)))
      P := fun i => f (Sum.inl (Sum.inr i))
      Q := fun i => f (Sum.inr i) }
  left_inv := by
    intro shared
    cases shared
    rfl
  right_inv := by
    intro f
    funext x
    rcases x with (((i | i) | i) | i) <;> rfl

/--
The Lemma 7.3 private-left role block `(Y,B,T,N)` is exactly an assignment on
the Lemma 3.20 `q`-block
`TermTwoQIndex = Sigma2 ⊕ Sigma4 ⊕ Phi6 ⊕ Delta1`.
-/
def termTwoLeftAssignmentEquiv
    (V : Type*) (sigma2 sigma4 phi6 delta1 : ℕ) :
    TermTwoLeft V sigma2 sigma4 phi6 delta1 ≃
      (TermTwoQIndex sigma2 sigma4 phi6 delta1 → V) where
  toFun left
    | Sum.inl (Sum.inl (Sum.inl i)) => left.Y i
    | Sum.inl (Sum.inl (Sum.inr i)) => left.B i
    | Sum.inl (Sum.inr i) => left.T i
    | Sum.inr i => left.N i
  invFun f :=
    {
      Y := fun i => f (Sum.inl (Sum.inl (Sum.inl i)))
      B := fun i => f (Sum.inl (Sum.inl (Sum.inr i)))
      T := fun i => f (Sum.inl (Sum.inr i))
      N := fun i => f (Sum.inr i) }
  left_inv := by
    intro left
    cases left
    rfl
  right_inv := by
    intro f
    funext x
    rcases x with (((i | i) | i) | i) <;> rfl

/--
The Lemma 7.2 denominator variables are `t + 2p + q`: the `t` block, two
copies of the shared `(W,Y,D)` block, and one private-left `(Q,N,P,T)` block.
-/
def termOneDenomAssignmentEquiv
    (V : Type*) (r13 deltaTail omega1 omega2 vBlock gammaBar sigma1 sigma2
      d0Right psi7a delta1 phi5 phi6 : ℕ) :
    ((TermOneTIndex r13 deltaTail omega1 omega2 vBlock gammaBar → V) ×
      TermOneShared V sigma1 sigma2 d0Right ×
        TermOneShared V sigma1 sigma2 d0Right ×
          TermOneLeft V psi7a delta1 phi5 phi6) ≃
      (TermOneDenomIndex r13 deltaTail omega1 omega2 vBlock gammaBar sigma1
        sigma2 d0Right psi7a delta1 phi5 phi6 → V) where
  toFun
    | (tVals, shared0, shared1, left), Sum.inl (Sum.inl (Sum.inl t)) => tVals t
    | (tVals, shared0, shared1, left), Sum.inl (Sum.inl (Sum.inr p)) =>
        (termOneSharedAssignmentEquiv V sigma1 sigma2 d0Right shared0) p
    | (tVals, shared0, shared1, left), Sum.inl (Sum.inr p) =>
        (termOneSharedAssignmentEquiv V sigma1 sigma2 d0Right shared1) p
    | (tVals, shared0, shared1, left), Sum.inr q =>
        (termOneLeftAssignmentEquiv V psi7a delta1 phi5 phi6 left) q
  invFun f :=
    (fun t => f (Sum.inl (Sum.inl (Sum.inl t))),
      (termOneSharedAssignmentEquiv V sigma1 sigma2 d0Right).symm
        (fun p => f (Sum.inl (Sum.inl (Sum.inr p)))),
      (termOneSharedAssignmentEquiv V sigma1 sigma2 d0Right).symm
        (fun p => f (Sum.inl (Sum.inr p))),
      (termOneLeftAssignmentEquiv V psi7a delta1 phi5 phi6).symm
        (fun q => f (Sum.inr q)))
  left_inv := by
    rintro ⟨tVals, shared0, shared1, left⟩
    cases shared0
    cases shared1
    cases left
    rfl
  right_inv := by
    intro f
    funext x
    rcases x with (((t | p0) | p1) | q)
    · rfl
    · exact congrFun
        ((termOneSharedAssignmentEquiv V sigma1 sigma2 d0Right).right_inv
          (fun p => f (Sum.inl (Sum.inl (Sum.inr p))))) p0
    · exact congrFun
        ((termOneSharedAssignmentEquiv V sigma1 sigma2 d0Right).right_inv
          (fun p => f (Sum.inl (Sum.inr p)))) p1
    · exact congrFun
        ((termOneLeftAssignmentEquiv V psi7a delta1 phi5 phi6).right_inv
          (fun q => f (Sum.inr q))) q

/--
The Lemma 7.3 denominator variables are `t + 2p + q`: the `t` block, two
copies of the shared `(W,Z,P,Q)` block, and one private-left `(Y,B,T,N)` block.
-/
def termTwoDenomAssignmentEquiv
    (V : Type*) (r24 deltaTail omega1 omega2 gamma psi7b sigma1 sigma3 phi5
      psi7a sigma2 sigma4 phi6 delta1 : ℕ) :
    ((TermTwoTIndex r24 deltaTail omega1 omega2 gamma psi7b → V) ×
      TermTwoShared V sigma1 sigma3 phi5 psi7a ×
        TermTwoShared V sigma1 sigma3 phi5 psi7a ×
          TermTwoLeft V sigma2 sigma4 phi6 delta1) ≃
      (TermTwoDenomIndex r24 deltaTail omega1 omega2 gamma psi7b sigma1 sigma3
        phi5 psi7a sigma2 sigma4 phi6 delta1 → V) where
  toFun
    | (tVals, shared0, shared1, left), Sum.inl (Sum.inl (Sum.inl t)) => tVals t
    | (tVals, shared0, shared1, left), Sum.inl (Sum.inl (Sum.inr p)) =>
        (termTwoSharedAssignmentEquiv V sigma1 sigma3 phi5 psi7a shared0) p
    | (tVals, shared0, shared1, left), Sum.inl (Sum.inr p) =>
        (termTwoSharedAssignmentEquiv V sigma1 sigma3 phi5 psi7a shared1) p
    | (tVals, shared0, shared1, left), Sum.inr q =>
        (termTwoLeftAssignmentEquiv V sigma2 sigma4 phi6 delta1 left) q
  invFun f :=
    (fun t => f (Sum.inl (Sum.inl (Sum.inl t))),
      (termTwoSharedAssignmentEquiv V sigma1 sigma3 phi5 psi7a).symm
        (fun p => f (Sum.inl (Sum.inl (Sum.inr p)))),
      (termTwoSharedAssignmentEquiv V sigma1 sigma3 phi5 psi7a).symm
        (fun p => f (Sum.inl (Sum.inr p))),
      (termTwoLeftAssignmentEquiv V sigma2 sigma4 phi6 delta1).symm
        (fun q => f (Sum.inr q)))
  left_inv := by
    rintro ⟨tVals, shared0, shared1, left⟩
    cases shared0
    cases shared1
    cases left
    rfl
  right_inv := by
    intro f
    funext x
    rcases x with (((t | p0) | p1) | q)
    · rfl
    · exact congrFun
        ((termTwoSharedAssignmentEquiv V sigma1 sigma3 phi5 psi7a).right_inv
          (fun p => f (Sum.inl (Sum.inl (Sum.inr p))))) p0
    · exact congrFun
        ((termTwoSharedAssignmentEquiv V sigma1 sigma3 phi5 psi7a).right_inv
          (fun p => f (Sum.inl (Sum.inr p)))) p1
    · exact congrFun
        ((termTwoLeftAssignmentEquiv V sigma2 sigma4 phi6 delta1).right_inv
          (fun q => f (Sum.inr q))) q

/--
The Lemma 7.2 rank-tail variables are `t + p + q`: the `t` block, one shared
`(W,Y,D)` block, and one private-left `(Q,N,P,T)` block.
-/
def termOneRankTailAssignmentEquiv
    (V : Type*) (r13 deltaTail omega1 omega2 vBlock gammaBar sigma1 sigma2
      d0Right psi7a delta1 phi5 phi6 : ℕ) :
    ((TermOneTIndex r13 deltaTail omega1 omega2 vBlock gammaBar → V) ×
      TermOneShared V sigma1 sigma2 d0Right ×
        TermOneLeft V psi7a delta1 phi5 phi6) ≃
      (TermOneRankTailIndex r13 deltaTail omega1 omega2 vBlock gammaBar sigma1
        sigma2 d0Right psi7a delta1 phi5 phi6 → V) where
  toFun
    | (tVals, shared, left), Sum.inl (Sum.inl t) => tVals t
    | (tVals, shared, left), Sum.inl (Sum.inr p) =>
        (termOneSharedAssignmentEquiv V sigma1 sigma2 d0Right shared) p
    | (tVals, shared, left), Sum.inr q =>
        (termOneLeftAssignmentEquiv V psi7a delta1 phi5 phi6 left) q
  invFun f :=
    (fun t => f (Sum.inl (Sum.inl t)),
      (termOneSharedAssignmentEquiv V sigma1 sigma2 d0Right).symm
        (fun p => f (Sum.inl (Sum.inr p))),
      (termOneLeftAssignmentEquiv V psi7a delta1 phi5 phi6).symm
        (fun q => f (Sum.inr q)))
  left_inv := by
    rintro ⟨tVals, shared, left⟩
    cases shared
    cases left
    rfl
  right_inv := by
    intro f
    funext x
    rcases x with ((t | p) | q)
    · rfl
    · exact congrFun
        ((termOneSharedAssignmentEquiv V sigma1 sigma2 d0Right).right_inv
          (fun p => f (Sum.inl (Sum.inr p)))) p
    · exact congrFun
        ((termOneLeftAssignmentEquiv V psi7a delta1 phi5 phi6).right_inv
          (fun q => f (Sum.inr q))) q

/--
The full Lemma 7.2 prefix-rank variables are `s + (t + (p + q))`: prefix
coordinates, `t`, one shared `(W,Y,D)` block, and one private-left block.
-/
def termOneRankAssignmentEquiv
    (V : Type*) (pref r13 deltaTail omega1 omega2 vBlock gammaBar sigma1
      sigma2 d0Right psi7a delta1 phi5 phi6 : ℕ) :
    ((Fin pref → V) ×
      (TermOneTIndex r13 deltaTail omega1 omega2 vBlock gammaBar → V) ×
        TermOneShared V sigma1 sigma2 d0Right ×
          TermOneLeft V psi7a delta1 phi5 phi6) ≃
      (TermOneRankIndex pref r13 deltaTail omega1 omega2 vBlock gammaBar
        sigma1 sigma2 d0Right psi7a delta1 phi5 phi6 → V) where
  toFun
    | (prefVals, tVals, shared, left), Sum.inl s => prefVals s
    | (prefVals, tVals, shared, left), Sum.inr (Sum.inl (Sum.inl t)) => tVals t
    | (prefVals, tVals, shared, left), Sum.inr (Sum.inl (Sum.inr p)) =>
        (termOneSharedAssignmentEquiv V sigma1 sigma2 d0Right shared) p
    | (prefVals, tVals, shared, left), Sum.inr (Sum.inr q) =>
        (termOneLeftAssignmentEquiv V psi7a delta1 phi5 phi6 left) q
  invFun f :=
    (fun s => f (Sum.inl s),
      fun t => f (Sum.inr (Sum.inl (Sum.inl t))),
      (termOneSharedAssignmentEquiv V sigma1 sigma2 d0Right).symm
        (fun p => f (Sum.inr (Sum.inl (Sum.inr p)))),
      (termOneLeftAssignmentEquiv V psi7a delta1 phi5 phi6).symm
        (fun q => f (Sum.inr (Sum.inr q))))
  left_inv := by
    rintro ⟨prefVals, tVals, shared, left⟩
    cases shared
    cases left
    rfl
  right_inv := by
    intro f
    funext x
    rcases x with (s | ((t | p) | q))
    · rfl
    · rfl
    · exact congrFun
        ((termOneSharedAssignmentEquiv V sigma1 sigma2 d0Right).right_inv
          (fun p => f (Sum.inr (Sum.inl (Sum.inr p))))) p
    · exact congrFun
        ((termOneLeftAssignmentEquiv V psi7a delta1 phi5 phi6).right_inv
          (fun q => f (Sum.inr (Sum.inr q)))) q

/--
The Lemma 7.3 rank-tail variables are `t + p + q`: the `t` block, one shared
`(W,Z,P,Q)` block, and one private-left `(Y,B,T,N)` block.
-/
def termTwoRankTailAssignmentEquiv
    (V : Type*) (r24 deltaTail omega1 omega2 gamma psi7b sigma1 sigma3 phi5
      psi7a sigma2 sigma4 phi6 delta1 : ℕ) :
    ((TermTwoTIndex r24 deltaTail omega1 omega2 gamma psi7b → V) ×
      TermTwoShared V sigma1 sigma3 phi5 psi7a ×
        TermTwoLeft V sigma2 sigma4 phi6 delta1) ≃
      (TermTwoRankTailIndex r24 deltaTail omega1 omega2 gamma psi7b sigma1
        sigma3 phi5 psi7a sigma2 sigma4 phi6 delta1 → V) where
  toFun
    | (tVals, shared, left), Sum.inl (Sum.inl t) => tVals t
    | (tVals, shared, left), Sum.inl (Sum.inr p) =>
        (termTwoSharedAssignmentEquiv V sigma1 sigma3 phi5 psi7a shared) p
    | (tVals, shared, left), Sum.inr q =>
        (termTwoLeftAssignmentEquiv V sigma2 sigma4 phi6 delta1 left) q
  invFun f :=
    (fun t => f (Sum.inl (Sum.inl t)),
      (termTwoSharedAssignmentEquiv V sigma1 sigma3 phi5 psi7a).symm
        (fun p => f (Sum.inl (Sum.inr p))),
      (termTwoLeftAssignmentEquiv V sigma2 sigma4 phi6 delta1).symm
        (fun q => f (Sum.inr q)))
  left_inv := by
    rintro ⟨tVals, shared, left⟩
    cases shared
    cases left
    rfl
  right_inv := by
    intro f
    funext x
    rcases x with ((t | p) | q)
    · rfl
    · exact congrFun
        ((termTwoSharedAssignmentEquiv V sigma1 sigma3 phi5 psi7a).right_inv
          (fun p => f (Sum.inl (Sum.inr p)))) p
    · exact congrFun
        ((termTwoLeftAssignmentEquiv V sigma2 sigma4 phi6 delta1).right_inv
          (fun q => f (Sum.inr q))) q

/--
The full Lemma 7.3 prefix-rank variables are `s + (t + (p + q))`: prefix
coordinates, `t`, one shared `(W,Z,P,Q)` block, and one private-left block.
-/
def termTwoRankAssignmentEquiv
    (V : Type*) (pref r24 deltaTail omega1 omega2 gamma psi7b sigma1 sigma3
      phi5 psi7a sigma2 sigma4 phi6 delta1 : ℕ) :
    ((Fin pref → V) ×
      (TermTwoTIndex r24 deltaTail omega1 omega2 gamma psi7b → V) ×
        TermTwoShared V sigma1 sigma3 phi5 psi7a ×
          TermTwoLeft V sigma2 sigma4 phi6 delta1) ≃
      (TermTwoRankIndex pref r24 deltaTail omega1 omega2 gamma psi7b sigma1
        sigma3 phi5 psi7a sigma2 sigma4 phi6 delta1 → V) where
  toFun
    | (prefVals, tVals, shared, left), Sum.inl s => prefVals s
    | (prefVals, tVals, shared, left), Sum.inr (Sum.inl (Sum.inl t)) => tVals t
    | (prefVals, tVals, shared, left), Sum.inr (Sum.inl (Sum.inr p)) =>
        (termTwoSharedAssignmentEquiv V sigma1 sigma3 phi5 psi7a shared) p
    | (prefVals, tVals, shared, left), Sum.inr (Sum.inr q) =>
        (termTwoLeftAssignmentEquiv V sigma2 sigma4 phi6 delta1 left) q
  invFun f :=
    (fun s => f (Sum.inl s),
      fun t => f (Sum.inr (Sum.inl (Sum.inl t))),
      (termTwoSharedAssignmentEquiv V sigma1 sigma3 phi5 psi7a).symm
        (fun p => f (Sum.inr (Sum.inl (Sum.inr p)))),
      (termTwoLeftAssignmentEquiv V sigma2 sigma4 phi6 delta1).symm
        (fun q => f (Sum.inr (Sum.inr q))))
  left_inv := by
    rintro ⟨prefVals, tVals, shared, left⟩
    cases shared
    cases left
    rfl
  right_inv := by
    intro f
    funext x
    rcases x with (s | ((t | p) | q))
    · rfl
    · rfl
    · exact congrFun
        ((termTwoSharedAssignmentEquiv V sigma1 sigma3 phi5 psi7a).right_inv
          (fun p => f (Sum.inr (Sum.inl (Sum.inr p))))) p
    · exact congrFun
        ((termTwoLeftAssignmentEquiv V sigma2 sigma4 phi6 delta1).right_inv
          (fun q => f (Sum.inr (Sum.inr q)))) q

/-- The `Term₁` role assignments `(prefix, t, shared, left)` as functions on
`Fin (s + (t + (p + q)))`, the domain of the prefix form of Lemma 3.20. -/
def termOneRankAssignmentEquivFin
    (V : Type*) (pref r13 deltaTail omega1 omega2 vBlock gammaBar sigma1
      sigma2 d0Right psi7a delta1 phi5 phi6 : ℕ) :
    ((Fin pref → V) ×
      (TermOneTIndex r13 deltaTail omega1 omega2 vBlock gammaBar → V) ×
        TermOneShared V sigma1 sigma2 d0Right ×
          TermOneLeft V psi7a delta1 phi5 phi6) ≃
      (Fin
          (pref +
            ((r13 + deltaTail + omega1 + omega2 + vBlock + gammaBar) +
              ((sigma1 + sigma2 + d0Right) +
                (psi7a + delta1 + phi5 + phi6)))) → V) :=
  (termOneRankAssignmentEquiv V pref r13 deltaTail omega1 omega2 vBlock
    gammaBar sigma1 sigma2 d0Right psi7a delta1 phi5 phi6).trans
    (termOneRankTupleEquiv V pref r13 deltaTail omega1 omega2 vBlock gammaBar
      sigma1 sigma2 d0Right psi7a delta1 phi5 phi6)

/-- The `Term₁` denominator assignments `(t, shared, shared, left)` as functions on `Fin d₁`, with
`d₁ = FourWiseGeneral.termOneDim …`. -/
def termOneDenomAssignmentEquivFin
    (V : Type*) (r13 deltaTail omega1 omega2 vBlock gammaBar sigma1 sigma2
      d0Right psi7a delta1 phi5 phi6 : ℕ) :
    ((TermOneTIndex r13 deltaTail omega1 omega2 vBlock gammaBar → V) ×
      TermOneShared V sigma1 sigma2 d0Right ×
        TermOneShared V sigma1 sigma2 d0Right ×
          TermOneLeft V psi7a delta1 phi5 phi6) ≃
      (Fin
          (FourWiseGeneral.termOneDim r13 deltaTail omega1 omega2 vBlock
            gammaBar sigma1 sigma2 d0Right psi7a delta1 phi5 phi6) → V) :=
  (termOneDenomAssignmentEquiv V r13 deltaTail omega1 omega2 vBlock gammaBar
    sigma1 sigma2 d0Right psi7a delta1 phi5 phi6).trans
    (termOneDenomTupleEquiv V r13 deltaTail omega1 omega2 vBlock gammaBar
      sigma1 sigma2 d0Right psi7a delta1 phi5 phi6)

/-- The `Term₂` role assignments `(prefix, t, shared, left)` as functions on
`Fin (s + (t + (p + q)))`, the domain of the prefix form of Lemma 3.20. -/
def termTwoRankAssignmentEquivFin
    (V : Type*) (pref r24 deltaTail omega1 omega2 gamma psi7b sigma1 sigma3
      phi5 psi7a sigma2 sigma4 phi6 delta1 : ℕ) :
    ((Fin pref → V) ×
      (TermTwoTIndex r24 deltaTail omega1 omega2 gamma psi7b → V) ×
        TermTwoShared V sigma1 sigma3 phi5 psi7a ×
          TermTwoLeft V sigma2 sigma4 phi6 delta1) ≃
      (Fin
          (pref +
            ((r24 + deltaTail + omega1 + omega2 + gamma + psi7b) +
              ((sigma1 + sigma3 + phi5 + psi7a) +
                (sigma2 + sigma4 + phi6 + delta1)))) → V) :=
  (termTwoRankAssignmentEquiv V pref r24 deltaTail omega1 omega2 gamma psi7b
    sigma1 sigma3 phi5 psi7a sigma2 sigma4 phi6 delta1).trans
    (termTwoRankTupleEquiv V pref r24 deltaTail omega1 omega2 gamma psi7b
      sigma1 sigma3 phi5 psi7a sigma2 sigma4 phi6 delta1)

/-- The `Term₂` denominator assignments `(t, shared, shared, left)` as functions on `Fin d₂`, with
`d₂ = FourWiseGeneral.termTwoDim …`. -/
def termTwoDenomAssignmentEquivFin
    (V : Type*) (r24 deltaTail omega1 omega2 gamma psi7b sigma1 sigma3 phi5
      psi7a sigma2 sigma4 phi6 delta1 : ℕ) :
    ((TermTwoTIndex r24 deltaTail omega1 omega2 gamma psi7b → V) ×
      TermTwoShared V sigma1 sigma3 phi5 psi7a ×
        TermTwoShared V sigma1 sigma3 phi5 psi7a ×
          TermTwoLeft V sigma2 sigma4 phi6 delta1) ≃
      (Fin
          (FourWiseGeneral.termTwoDim r24 deltaTail omega1 omega2 gamma psi7b
            sigma1 sigma3 phi5 psi7a sigma2 sigma4 phi6 delta1) → V) :=
  (termTwoDenomAssignmentEquiv V r24 deltaTail omega1 omega2 gamma psi7b sigma1
    sigma3 phi5 psi7a sigma2 sigma4 phi6 delta1).trans
    (termTwoDenomTupleEquiv V r24 deltaTail omega1 omega2 gamma psi7b sigma1
      sigma3 phi5 psi7a sigma2 sigma4 phi6 delta1)

/--
Uniform averages over the Lemma 7.2 shared role block `(W,Y,D)` may be
evaluated over the corresponding Lemma 3.20 `p`-block assignment domain.
-/
theorem avg_termOneSharedAssignmentEquiv
    (V : Type*) [Fintype V] (sigma1 sigma2 d0Right : ℕ)
    (F : (TermOnePIndex sigma1 sigma2 d0Right → V) → ℝ) :
    Probability.avg
        (fun shared : TermOneShared V sigma1 sigma2 d0Right =>
          F ((termOneSharedAssignmentEquiv V sigma1 sigma2 d0Right) shared)) =
      Probability.avg F := by
  exact avg_comp_equiv
    (termOneSharedAssignmentEquiv V sigma1 sigma2 d0Right) F

/--
Uniform averages over the Lemma 7.2 private-left role block `(Q,N,P,T)` may be
evaluated over the corresponding Lemma 3.20 `q`-block assignment domain.
-/
theorem avg_termOneLeftAssignmentEquiv
    (V : Type*) [Fintype V] (psi7a delta1 phi5 phi6 : ℕ)
    (F : (TermOneQIndex psi7a delta1 phi5 phi6 → V) → ℝ) :
    Probability.avg
        (fun left : TermOneLeft V psi7a delta1 phi5 phi6 =>
          F ((termOneLeftAssignmentEquiv V psi7a delta1 phi5 phi6) left)) =
      Probability.avg F := by
  exact avg_comp_equiv
    (termOneLeftAssignmentEquiv V psi7a delta1 phi5 phi6) F

/--
Uniform averages over the Lemma 7.3 shared role block `(W,Z,P,Q)` may be
evaluated over the corresponding Lemma 3.20 `p`-block assignment domain.
-/
theorem avg_termTwoSharedAssignmentEquiv
    (V : Type*) [Fintype V] (sigma1 sigma3 phi5 psi7a : ℕ)
    (F : (TermTwoPIndex sigma1 sigma3 phi5 psi7a → V) → ℝ) :
    Probability.avg
        (fun shared : TermTwoShared V sigma1 sigma3 phi5 psi7a =>
          F ((termTwoSharedAssignmentEquiv V sigma1 sigma3 phi5 psi7a) shared)) =
      Probability.avg F := by
  exact avg_comp_equiv
    (termTwoSharedAssignmentEquiv V sigma1 sigma3 phi5 psi7a) F

/--
Uniform averages over the Lemma 7.3 private-left role block `(Y,B,T,N)` may be
evaluated over the corresponding Lemma 3.20 `q`-block assignment domain.
-/
theorem avg_termTwoLeftAssignmentEquiv
    (V : Type*) [Fintype V] (sigma2 sigma4 phi6 delta1 : ℕ)
    (F : (TermTwoQIndex sigma2 sigma4 phi6 delta1 → V) → ℝ) :
    Probability.avg
        (fun left : TermTwoLeft V sigma2 sigma4 phi6 delta1 =>
          F ((termTwoLeftAssignmentEquiv V sigma2 sigma4 phi6 delta1) left)) =
      Probability.avg F := by
  exact avg_comp_equiv
    (termTwoLeftAssignmentEquiv V sigma2 sigma4 phi6 delta1) F

/--
The forced-support free variables, regrouped as the paper's Lemma 7.2
`(shared, left, freq)` roles: `(W,Y,D)`, `(Q,N,P,T)`, and `(Z,B)`.
-/
def forcedProductEquivTermOneRoles
    (V : Type*) (sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right
      delta1 : ℕ) :
    ForcedProduct V sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right
        delta1 ≃
      (TermOneShared V sigma1 sigma2 d0Right ×
        TermOneLeft V psi7a delta1 phi5 phi6 ×
          TermOneFreq V sigma3 sigma4) where
  toFun freq :=
    ({ W := freq.W1, Y := freq.Y2, D := freq.D0pp },
      { Q := freq.Q0, N := freq.N1, P := freq.Y5, T := freq.T6 },
        { Z := freq.Z3, B := freq.B4 })
  invFun
    | (shared, left, freq) =>
        {
          W1 := shared.W
          Y2 := shared.Y
          Z3 := freq.Z
          B4 := freq.B
          Y5 := left.P
          T6 := left.T
          Q0 := left.Q
          D0pp := shared.D
          N1 := left.N }
  left_inv := by
    intro freq
    cases freq
    rfl
  right_inv := by
    rintro ⟨shared, left, freq⟩
    cases shared
    cases left
    cases freq
    rfl

/--
The forced-support free variables, regrouped as the paper's Lemma 7.3
`(shared, left, freq)` roles: `(W,Z,P,Q)`, `(Y,B,T,N)`, and `D`.
-/
def forcedProductEquivTermTwoRoles
    (V : Type*) (sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right
      delta1 : ℕ) :
    ForcedProduct V sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right
        delta1 ≃
      (TermTwoShared V sigma1 sigma3 phi5 psi7a ×
        TermTwoLeft V sigma2 sigma4 phi6 delta1 ×
          TermTwoFreq V d0Right) where
  toFun freq :=
    ({ W := freq.W1, Z := freq.Z3, P := freq.Y5, Q := freq.Q0 },
      { Y := freq.Y2, B := freq.B4, T := freq.T6, N := freq.N1 },
        { D := freq.D0pp })
  invFun
    | (shared, left, freq) =>
        {
          W1 := shared.W
          Y2 := left.Y
          Z3 := shared.Z
          B4 := left.B
          Y5 := shared.P
          T6 := left.T
          Q0 := shared.Q
          D0pp := freq.D
          N1 := left.N }
  left_inv := by
    intro freq
    cases freq
    rfl
  right_inv := by
    rintro ⟨shared, left, freq⟩
    cases shared
    cases left
    cases freq
    rfl

end Eq29.ClearedFrequency


end Fourier.NormalForm
end Grassmann.Pseudorandom
