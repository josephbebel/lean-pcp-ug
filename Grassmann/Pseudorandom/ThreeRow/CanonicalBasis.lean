import Grassmann.Pseudorandom.ThreeRow.DisplayedBasis

/-!
# Canonical three-row normal-form bases

TR18-006 proves Lemma 4.6 by choosing complements to `A ⊓ B`, then choosing a
mixed complement in the quotient product coordinates, and finally choosing
bases for the resulting pieces.  The imported modules prove all of those steps
for arbitrary chosen data.  This file makes the choices noncomputably, giving a
single construction of the normal-form bases from the four hypotheses
`A ≤ B ⊔ C`, `B ≤ A ⊔ C`, `C ≤ A ⊔ B` and `A ⊓ B ⊓ C = ⊥`.
-/

noncomputable section

namespace Grassmann.Pseudorandom

open Module

universe u v w

variable {K : Type u} {E : Type v}
variable [DivisionRing K] [AddCommGroup E] [Module K E]

/-- A basis of a submodule spans that submodule when its vectors are viewed in the ambient space. -/
theorem span_submodule_basis_coe {α : Type w} (S : Submodule K E) (b : Basis α K S) :
    Submodule.span K (Set.range fun i => ((b i : S) : E)) = S := by
  let f : S →ₗ[K] E := S.subtype
  calc
    Submodule.span K (Set.range fun i => ((b i : S) : E)) =
        (Submodule.span K (Set.range fun i => b i)).map f := by
          rw [Submodule.map_span]
          congr 1
          ext x
          constructor
          · rintro ⟨i, rfl⟩
            exact ⟨b i, ⟨i, rfl⟩, rfl⟩
          · rintro ⟨y, ⟨i, rfl⟩, rfl⟩
            exact ⟨i, rfl⟩
    _ = (⊤ : Submodule K S).map f := by
          rw [b.span_eq]
    _ = S := by
          ext x
          constructor
          · rintro ⟨y, _hy, rfl⟩
            exact y.2
          · intro hx
            exact ⟨⟨x, hx⟩, trivial, rfl⟩

/--
A basis of a submodule remains linearly independent when its vectors are viewed
in the ambient space.
-/
theorem linearIndependent_submodule_basis_coe {α : Type w} (S : Submodule K E)
    (b : Basis α K S) :
    LinearIndependent K (fun i => ((b i : S) : E)) := by
  simpa [Function.comp_def] using
    LinearIndependent.map (R := K) (v := fun i => b i) b.linearIndependent
      (f := S.subtype) (by
        rw [Submodule.ker_subtype]
        exact disjoint_bot_right)

/-- The chosen private complement to `A ⊓ B` inside `A`. -/
def ThreeRowNormalForm.firstPrivateComplement (A B : Submodule K E) : Submodule K E :=
  Classical.choose (exists_pair_inf_complements_inside A B)

/-- The chosen private complement to `A ⊓ B` inside `B`. -/
def ThreeRowNormalForm.secondPrivateComplement (A B : Submodule K E) : Submodule K E :=
  Classical.choose (Classical.choose_spec (exists_pair_inf_complements_inside A B))

/-- The full specification of the chosen first/second private complements. -/
theorem ThreeRowNormalForm.privateComplements_spec (A B : Submodule K E) :
    ThreeRowNormalForm.firstPrivateComplement A B ≤ A ∧ ThreeRowNormalForm.secondPrivateComplement A B ≤ B ∧
      Disjoint (A ⊓ B) (ThreeRowNormalForm.firstPrivateComplement A B) ∧
        Disjoint (A ⊓ B) (ThreeRowNormalForm.secondPrivateComplement A B) ∧
          (A ⊓ B) ⊔ ThreeRowNormalForm.firstPrivateComplement A B = A ∧
            (A ⊓ B) ⊔ ThreeRowNormalForm.secondPrivateComplement A B = B := by
  exact Classical.choose_spec (Classical.choose_spec (exists_pair_inf_complements_inside A B))

theorem ThreeRowNormalForm.firstPrivateComplement_le (A B : Submodule K E) :
    ThreeRowNormalForm.firstPrivateComplement A B ≤ A := by
  exact (ThreeRowNormalForm.privateComplements_spec A B).1

theorem ThreeRowNormalForm.secondPrivateComplement_le (A B : Submodule K E) :
    ThreeRowNormalForm.secondPrivateComplement A B ≤ B := by
  exact (ThreeRowNormalForm.privateComplements_spec A B).2.1

theorem ThreeRowNormalForm.firstPrivateComplement_disjoint (A B : Submodule K E) :
    Disjoint (A ⊓ B) (ThreeRowNormalForm.firstPrivateComplement A B) := by
  exact (ThreeRowNormalForm.privateComplements_spec A B).2.2.1

theorem ThreeRowNormalForm.secondPrivateComplement_disjoint (A B : Submodule K E) :
    Disjoint (A ⊓ B) (ThreeRowNormalForm.secondPrivateComplement A B) := by
  exact (ThreeRowNormalForm.privateComplements_spec A B).2.2.2.1

theorem ThreeRowNormalForm.firstPrivateComplement_sup (A B : Submodule K E) :
    (A ⊓ B) ⊔ ThreeRowNormalForm.firstPrivateComplement A B = A := by
  exact (ThreeRowNormalForm.privateComplements_spec A B).2.2.2.2.1

theorem ThreeRowNormalForm.secondPrivateComplement_sup (A B : Submodule K E) :
    (A ⊓ B) ⊔ ThreeRowNormalForm.secondPrivateComplement A B = B := by
  exact (ThreeRowNormalForm.privateComplements_spec A B).2.2.2.2.2

/--
The chosen mixed complement to the pure part of the quotient third-row product
coordinates.
-/
def ThreeRowNormalForm.mixedComplement (A B C : Submodule K E) :
    Submodule K (quotientByInfPairAmbient A B) :=
  Classical.choose
    (exists_productMixedComplement_disjoint_axes (quotientByInfThirdPairCoordinates A B C))

/-- The full specification of the chosen quotient mixed complement. -/
theorem ThreeRowNormalForm.mixedComplement_spec (A B C : Submodule K E) :
    ThreeRowNormalForm.mixedComplement A B C ≤ quotientByInfThirdPairCoordinates A B C ∧
      Disjoint (productPurePart (quotientByInfThirdPairCoordinates A B C))
        (ThreeRowNormalForm.mixedComplement A B C) ∧
        productPurePart (quotientByInfThirdPairCoordinates A B C) ⊔
            ThreeRowNormalForm.mixedComplement A B C =
          quotientByInfThirdPairCoordinates A B C ∧
          Disjoint (ThreeRowNormalForm.mixedComplement A B C) (quotientByInfPairInlRange A B) ∧
            Disjoint (ThreeRowNormalForm.mixedComplement A B C) (quotientByInfPairInrRange A B) := by
  exact Classical.choose_spec
    (exists_productMixedComplement_disjoint_axes (quotientByInfThirdPairCoordinates A B C))

theorem ThreeRowNormalForm.mixedComplement_le (A B C : Submodule K E) :
    ThreeRowNormalForm.mixedComplement A B C ≤ quotientByInfThirdPairCoordinates A B C := by
  exact (ThreeRowNormalForm.mixedComplement_spec A B C).1

theorem ThreeRowNormalForm.mixedComplement_pure_disjoint (A B C : Submodule K E) :
    Disjoint (productPurePart (quotientByInfThirdPairCoordinates A B C))
      (ThreeRowNormalForm.mixedComplement A B C) := by
  exact (ThreeRowNormalForm.mixedComplement_spec A B C).2.1

theorem ThreeRowNormalForm.mixedComplement_sup (A B C : Submodule K E) :
    productPurePart (quotientByInfThirdPairCoordinates A B C) ⊔
        ThreeRowNormalForm.mixedComplement A B C =
      quotientByInfThirdPairCoordinates A B C := by
  exact (ThreeRowNormalForm.mixedComplement_spec A B C).2.2.1

theorem ThreeRowNormalForm.mixedComplement_disjoint_inl (A B C : Submodule K E) :
    Disjoint (ThreeRowNormalForm.mixedComplement A B C) (quotientByInfPairInlRange A B) := by
  exact (ThreeRowNormalForm.mixedComplement_spec A B C).2.2.2.1

theorem ThreeRowNormalForm.mixedComplement_disjoint_inr (A B C : Submodule K E) :
    Disjoint (ThreeRowNormalForm.mixedComplement A B C) (quotientByInfPairInrRange A B) := by
  exact (ThreeRowNormalForm.mixedComplement_spec A B C).2.2.2.2

/-- The chosen basis of the shared `A ⊓ B` block. -/
def ThreeRowNormalForm.sharedBasis (A B : Submodule K E) :
    Basis (Basis.ofVectorSpaceIndex K ↥(A ⊓ B)) K ↥(A ⊓ B) :=
  Basis.ofVectorSpace K ↥(A ⊓ B)

/-- The chosen basis of the pure-left quotient coordinate block. -/
def ThreeRowNormalForm.pureLeftBasis (A B C : Submodule K E) :
    Basis
      (Basis.ofVectorSpaceIndex K
        (productPureLeftCoord (quotientByInfThirdPairCoordinates A B C)))
      K (productPureLeftCoord (quotientByInfThirdPairCoordinates A B C)) :=
  Basis.ofVectorSpace K (productPureLeftCoord (quotientByInfThirdPairCoordinates A B C))

/-- The chosen basis of the pure-right quotient coordinate block. -/
def ThreeRowNormalForm.pureRightBasis (A B C : Submodule K E) :
    Basis
      (Basis.ofVectorSpaceIndex K
        (productPureRightCoord (quotientByInfThirdPairCoordinates A B C)))
      K (productPureRightCoord (quotientByInfThirdPairCoordinates A B C)) :=
  Basis.ofVectorSpace K (productPureRightCoord (quotientByInfThirdPairCoordinates A B C))

/-- The chosen basis of the first projection of the mixed quotient block. -/
def ThreeRowNormalForm.mixedFirstBasis (A B C : Submodule K E) :
    Basis (Basis.ofVectorSpaceIndex K (productFstRange (ThreeRowNormalForm.mixedComplement A B C)))
      K (productFstRange (ThreeRowNormalForm.mixedComplement A B C)) :=
  Basis.ofVectorSpace K (productFstRange (ThreeRowNormalForm.mixedComplement A B C))

/-- The canonical first-rowspace basis in Lemma 4.6 paper order. -/
def ThreeRowNormalForm.firstRowBasis {A B C : Submodule K E} (hA : A ≤ B ⊔ C) :
    Basis
      (Basis.ofVectorSpaceIndex K ↥(A ⊓ B) ⊕
        (Basis.ofVectorSpaceIndex K (productFstRange (ThreeRowNormalForm.mixedComplement A B C)) ⊕
          Basis.ofVectorSpaceIndex K
            (productPureLeftCoord (quotientByInfThirdPairCoordinates A B C))))
      K ↥A :=
  quotientByInfA1FstFirstRowPaperBasis hA
    (ThreeRowNormalForm.firstPrivateComplement_le A B)
    (ThreeRowNormalForm.firstPrivateComplement_disjoint A B)
    (ThreeRowNormalForm.firstPrivateComplement_sup A B)
    (ThreeRowNormalForm.mixedComplement A B C)
    (ThreeRowNormalForm.mixedComplement_le A B C)
    (ThreeRowNormalForm.mixedComplement_disjoint_inr A B C)
    (ThreeRowNormalForm.mixedComplement_pure_disjoint A B C)
    (ThreeRowNormalForm.mixedComplement_sup A B C)
    (ThreeRowNormalForm.sharedBasis A B)
    (ThreeRowNormalForm.pureLeftBasis A B C)
    (ThreeRowNormalForm.pureRightBasis A B C)
    (ThreeRowNormalForm.mixedFirstBasis A B C)

/-- The canonical second-rowspace basis in Lemma 4.6 paper order. -/
def ThreeRowNormalForm.secondRowBasis {A B C : Submodule K E} (hB : B ≤ A ⊔ C) :
    Basis
      (Basis.ofVectorSpaceIndex K ↥(A ⊓ B) ⊕
        (Basis.ofVectorSpaceIndex K (productFstRange (ThreeRowNormalForm.mixedComplement A B C)) ⊕
          Basis.ofVectorSpaceIndex K
            (productPureRightCoord (quotientByInfThirdPairCoordinates A B C))))
      K ↥B :=
  quotientByInfA1SndSecondRowPaperBasis hB
    (ThreeRowNormalForm.secondPrivateComplement_le A B)
    (ThreeRowNormalForm.secondPrivateComplement_disjoint A B)
    (ThreeRowNormalForm.secondPrivateComplement_sup A B)
    (ThreeRowNormalForm.mixedComplement A B C)
    (ThreeRowNormalForm.mixedComplement_le A B C)
    (ThreeRowNormalForm.mixedComplement_disjoint_inr A B C)
    (ThreeRowNormalForm.mixedComplement_disjoint_inl A B C)
    (ThreeRowNormalForm.mixedComplement_pure_disjoint A B C)
    (ThreeRowNormalForm.mixedComplement_sup A B C)
    (ThreeRowNormalForm.sharedBasis A B)
    (ThreeRowNormalForm.pureLeftBasis A B C)
    (ThreeRowNormalForm.pureRightBasis A B C)
    (ThreeRowNormalForm.mixedFirstBasis A B C)

/-- The canonical third-rowspace basis in Lemma 4.6 paper order. -/
def ThreeRowNormalForm.thirdRowBasis {A B C : Submodule K E}
    (hC : C ≤ A ⊔ B) (hABC : A ⊓ B ⊓ C = ⊥) :
    Basis
      (Basis.ofVectorSpaceIndex K (productFstRange (ThreeRowNormalForm.mixedComplement A B C)) ⊕
        (Basis.ofVectorSpaceIndex K
            (productPureLeftCoord (quotientByInfThirdPairCoordinates A B C)) ⊕
          Basis.ofVectorSpaceIndex K
            (productPureRightCoord (quotientByInfThirdPairCoordinates A B C))))
      K C :=
  quotientByInfA1ThirdRowPaperBasis hC hABC
    (ThreeRowNormalForm.mixedComplement A B C)
    (ThreeRowNormalForm.mixedComplement_le A B C)
    (ThreeRowNormalForm.mixedComplement_disjoint_inr A B C)
    (ThreeRowNormalForm.mixedComplement_pure_disjoint A B C)
    (ThreeRowNormalForm.mixedComplement_sup A B C)
    (ThreeRowNormalForm.pureLeftBasis A B C)
    (ThreeRowNormalForm.pureRightBasis A B C)
    (ThreeRowNormalForm.mixedFirstBasis A B C)

/--
The canonical ambient independent variable basis
`w, y_head, y_tail, z_head, z_tail` in Lemma 4.6.
-/
def ThreeRowNormalForm.variableBasis {A B C : Submodule K E}
    (hA : A ≤ B ⊔ C) (hB : B ≤ A ⊔ C) :
    Basis
      (Basis.ofVectorSpaceIndex K ↥(A ⊓ B) ⊕
        ((Basis.ofVectorSpaceIndex K (productFstRange (ThreeRowNormalForm.mixedComplement A B C)) ⊕
            Basis.ofVectorSpaceIndex K
              (productPureLeftCoord (quotientByInfThirdPairCoordinates A B C))) ⊕
          (Basis.ofVectorSpaceIndex K (productFstRange (ThreeRowNormalForm.mixedComplement A B C)) ⊕
            Basis.ofVectorSpaceIndex K
              (productPureRightCoord (quotientByInfThirdPairCoordinates A B C)))))
      K ↥(A ⊔ B) :=
  quotientByInfA1VariablePaperBasis hA hB
    (ThreeRowNormalForm.firstPrivateComplement_le A B)
    (ThreeRowNormalForm.secondPrivateComplement_le A B)
    (ThreeRowNormalForm.firstPrivateComplement_disjoint A B)
    (ThreeRowNormalForm.secondPrivateComplement_disjoint A B)
    (ThreeRowNormalForm.firstPrivateComplement_sup A B)
    (ThreeRowNormalForm.secondPrivateComplement_sup A B)
    (ThreeRowNormalForm.mixedComplement A B C)
    (ThreeRowNormalForm.mixedComplement_le A B C)
    (ThreeRowNormalForm.mixedComplement_disjoint_inr A B C)
    (ThreeRowNormalForm.mixedComplement_disjoint_inl A B C)
    (ThreeRowNormalForm.mixedComplement_pure_disjoint A B C)
    (ThreeRowNormalForm.mixedComplement_sup A B C)
    (ThreeRowNormalForm.sharedBasis A B)
    (ThreeRowNormalForm.pureLeftBasis A B C)
    (ThreeRowNormalForm.pureRightBasis A B C)
    (ThreeRowNormalForm.mixedFirstBasis A B C)

/--
In the canonical Lemma 4.6 coordinates, the shared first-row vector is the
shared `w` variable in the ambient variable basis.
-/
theorem ThreeRowNormalForm.firstRowBasis_shared_eq_variable {A B C : Submodule K E}
    (hA : A ≤ B ⊔ C) (hB : B ≤ A ⊔ C)
    (i : Basis.ofVectorSpaceIndex K ↥(A ⊓ B)) :
    ((ThreeRowNormalForm.firstRowBasis (A := A) (B := B) (C := C) hA
        (Sum.inl i) : ↥A) : E) =
      ((ThreeRowNormalForm.variableBasis (A := A) (B := B) (C := C) hA hB
        (Sum.inl i) : ↥(A ⊔ B)) : E) := by
  simp [ThreeRowNormalForm.firstRowBasis, ThreeRowNormalForm.variableBasis]

/--
In the canonical Lemma 4.6 coordinates, the shared second-row vector is the
shared `w` variable in the ambient variable basis.
-/
theorem ThreeRowNormalForm.secondRowBasis_shared_eq_variable {A B C : Submodule K E}
    (hA : A ≤ B ⊔ C) (hB : B ≤ A ⊔ C)
    (i : Basis.ofVectorSpaceIndex K ↥(A ⊓ B)) :
    ((ThreeRowNormalForm.secondRowBasis (A := A) (B := B) (C := C) hB
        (Sum.inl i) : ↥B) : E) =
      ((ThreeRowNormalForm.variableBasis (A := A) (B := B) (C := C) hA hB
        (Sum.inl i) : ↥(A ⊔ B)) : E) := by
  simp [ThreeRowNormalForm.secondRowBasis, ThreeRowNormalForm.variableBasis]

/--
In the canonical Lemma 4.6 coordinates, the first-row mixed vector is the
`y_head` variable in the ambient variable basis.
-/
theorem ThreeRowNormalForm.firstRowBasis_mixed_eq_variable_yMixed
    {A B C : Submodule K E} (hA : A ≤ B ⊔ C) (hB : B ≤ A ⊔ C)
    (i : Basis.ofVectorSpaceIndex K (productFstRange (ThreeRowNormalForm.mixedComplement A B C))) :
    ((ThreeRowNormalForm.firstRowBasis (A := A) (B := B) (C := C) hA
        (Sum.inr (Sum.inl i)) : ↥A) : E) =
      ((ThreeRowNormalForm.variableBasis (A := A) (B := B) (C := C) hA hB
        (Sum.inr (Sum.inl (Sum.inl i))) : ↥(A ⊔ B)) : E) := by
  simp [ThreeRowNormalForm.firstRowBasis, ThreeRowNormalForm.variableBasis]

/--
In the canonical Lemma 4.6 coordinates, the first-row pure vector is the
`y_tail` variable in the ambient variable basis.
-/
theorem ThreeRowNormalForm.firstRowBasis_pureLeft_eq_variable_yPure
    {A B C : Submodule K E} (hA : A ≤ B ⊔ C) (hB : B ≤ A ⊔ C)
    (i : Basis.ofVectorSpaceIndex K
      (productPureLeftCoord (quotientByInfThirdPairCoordinates A B C))) :
    ((ThreeRowNormalForm.firstRowBasis (A := A) (B := B) (C := C) hA
        (Sum.inr (Sum.inr i)) : ↥A) : E) =
      ((ThreeRowNormalForm.variableBasis (A := A) (B := B) (C := C) hA hB
        (Sum.inr (Sum.inl (Sum.inr i))) : ↥(A ⊔ B)) : E) := by
  simp [ThreeRowNormalForm.firstRowBasis, ThreeRowNormalForm.variableBasis]

/--
In the canonical Lemma 4.6 coordinates, the second-row mixed vector is the
`z_head` variable in the ambient variable basis.
-/
theorem ThreeRowNormalForm.secondRowBasis_mixed_eq_variable_zMixed
    {A B C : Submodule K E} (hA : A ≤ B ⊔ C) (hB : B ≤ A ⊔ C)
    (i : Basis.ofVectorSpaceIndex K (productFstRange (ThreeRowNormalForm.mixedComplement A B C))) :
    ((ThreeRowNormalForm.secondRowBasis (A := A) (B := B) (C := C) hB
        (Sum.inr (Sum.inl i)) : ↥B) : E) =
      ((ThreeRowNormalForm.variableBasis (A := A) (B := B) (C := C) hA hB
        (Sum.inr (Sum.inr (Sum.inl i))) : ↥(A ⊔ B)) : E) := by
  simp [ThreeRowNormalForm.secondRowBasis, ThreeRowNormalForm.variableBasis]

/--
In the canonical Lemma 4.6 coordinates, the second-row pure vector is the
`z_tail` variable in the ambient variable basis.
-/
theorem ThreeRowNormalForm.secondRowBasis_pureRight_eq_variable_zPure
    {A B C : Submodule K E} (hA : A ≤ B ⊔ C) (hB : B ≤ A ⊔ C)
    (i : Basis.ofVectorSpaceIndex K
      (productPureRightCoord (quotientByInfThirdPairCoordinates A B C))) :
    ((ThreeRowNormalForm.secondRowBasis (A := A) (B := B) (C := C) hB
        (Sum.inr (Sum.inr i)) : ↥B) : E) =
      ((ThreeRowNormalForm.variableBasis (A := A) (B := B) (C := C) hA hB
        (Sum.inr (Sum.inr (Sum.inr i))) : ↥(A ⊔ B)) : E) := by
  simp [ThreeRowNormalForm.secondRowBasis, ThreeRowNormalForm.variableBasis]

/--
In the canonical Lemma 4.6 coordinates, the third-row mixed vector has quotient
coordinate `y_head + z_head` modulo the shared block `A ⊓ B`.
-/
theorem ThreeRowNormalForm.thirdRowBasis_mixed_mkQ_eq_variable_yMixed_add_zMixed
    {A B C : Submodule K E} (hA : A ≤ B ⊔ C) (hB : B ≤ A ⊔ C)
    (hC : C ≤ A ⊔ B) (hABC : A ⊓ B ⊓ C = ⊥)
    (i : Basis.ofVectorSpaceIndex K (productFstRange (ThreeRowNormalForm.mixedComplement A B C))) :
    (A ⊓ B).mkQ
        (((ThreeRowNormalForm.thirdRowBasis (A := A) (B := B) (C := C) hC hABC
          (Sum.inl i) : C) : E)) =
      (A ⊓ B).mkQ
          (((ThreeRowNormalForm.variableBasis (A := A) (B := B) (C := C) hA hB
            (Sum.inr (Sum.inl (Sum.inl i))) : ↥(A ⊔ B)) : E)) +
      (A ⊓ B).mkQ
          (((ThreeRowNormalForm.variableBasis (A := A) (B := B) (C := C) hA hB
            (Sum.inr (Sum.inr (Sum.inl i))) : ↥(A ⊔ B)) : E)) := by
  simpa [ThreeRowNormalForm.thirdRowBasis, ThreeRowNormalForm.variableBasis] using
    (quotientByInfA1FstLiftFamily_mixed_mkQ_eq_privateBasis_add
      (A := A) (B := B) (C := C)
      (U := ThreeRowNormalForm.firstPrivateComplement A B)
      (V := ThreeRowNormalForm.secondPrivateComplement A B)
      (hA := hA) (hB := hB)
      (hU := ThreeRowNormalForm.firstPrivateComplement_le A B)
      (hV := ThreeRowNormalForm.secondPrivateComplement_le A B)
      (hUdis := ThreeRowNormalForm.firstPrivateComplement_disjoint A B)
      (hVdis := ThreeRowNormalForm.secondPrivateComplement_disjoint A B)
      (hUsup := ThreeRowNormalForm.firstPrivateComplement_sup A B)
      (hVsup := ThreeRowNormalForm.secondPrivateComplement_sup A B)
      (hABC := hABC)
      (M := ThreeRowNormalForm.mixedComplement A B C)
      (hMle := ThreeRowNormalForm.mixedComplement_le A B C)
      (hMInr := ThreeRowNormalForm.mixedComplement_disjoint_inr A B C)
      (hMInl := ThreeRowNormalForm.mixedComplement_disjoint_inl A B C)
      (hPureDis := ThreeRowNormalForm.mixedComplement_pure_disjoint A B C)
      (hSup := ThreeRowNormalForm.mixedComplement_sup A B C)
      (u := ThreeRowNormalForm.pureLeftBasis A B C)
      (v := ThreeRowNormalForm.pureRightBasis A B C)
      (m := ThreeRowNormalForm.mixedFirstBasis A B C)
      (t := i))

/--
In the canonical Lemma 4.6 coordinates, the third-row pure-left vector has the
same quotient coordinate as the ambient `y_tail` variable.
-/
theorem ThreeRowNormalForm.thirdRowBasis_pureLeft_mkQ_eq_variable_yPure
    {A B C : Submodule K E} (hA : A ≤ B ⊔ C) (hB : B ≤ A ⊔ C)
    (hC : C ≤ A ⊔ B) (hABC : A ⊓ B ⊓ C = ⊥)
    (i : Basis.ofVectorSpaceIndex K
      (productPureLeftCoord (quotientByInfThirdPairCoordinates A B C))) :
    (A ⊓ B).mkQ
        (((ThreeRowNormalForm.thirdRowBasis (A := A) (B := B) (C := C) hC hABC
          (Sum.inr (Sum.inl i)) : C) : E)) =
      (A ⊓ B).mkQ
        (((ThreeRowNormalForm.variableBasis (A := A) (B := B) (C := C) hA hB
          (Sum.inr (Sum.inl (Sum.inr i))) : ↥(A ⊔ B)) : E)) := by
  simpa [ThreeRowNormalForm.thirdRowBasis, ThreeRowNormalForm.variableBasis] using
    (quotientByInfA1FstLiftFamily_pureLeft_mkQ_eq_privateBasis
      (A := A) (B := B) (C := C)
      (U := ThreeRowNormalForm.firstPrivateComplement A B)
      (hA := hA)
      (hU := ThreeRowNormalForm.firstPrivateComplement_le A B)
      (hUdis := ThreeRowNormalForm.firstPrivateComplement_disjoint A B)
      (hUsup := ThreeRowNormalForm.firstPrivateComplement_sup A B)
      (hABC := hABC)
      (M := ThreeRowNormalForm.mixedComplement A B C)
      (hMle := ThreeRowNormalForm.mixedComplement_le A B C)
      (hMInr := ThreeRowNormalForm.mixedComplement_disjoint_inr A B C)
      (hPureDis := ThreeRowNormalForm.mixedComplement_pure_disjoint A B C)
      (hSup := ThreeRowNormalForm.mixedComplement_sup A B C)
      (u := ThreeRowNormalForm.pureLeftBasis A B C)
      (v := ThreeRowNormalForm.pureRightBasis A B C)
      (m := ThreeRowNormalForm.mixedFirstBasis A B C)
      (i := i))

/--
In the canonical Lemma 4.6 coordinates, the third-row pure-right vector has the
same quotient coordinate as the ambient `z_tail` variable.
-/
theorem ThreeRowNormalForm.thirdRowBasis_pureRight_mkQ_eq_variable_zPure
    {A B C : Submodule K E} (hA : A ≤ B ⊔ C) (hB : B ≤ A ⊔ C)
    (hC : C ≤ A ⊔ B) (hABC : A ⊓ B ⊓ C = ⊥)
    (i : Basis.ofVectorSpaceIndex K
      (productPureRightCoord (quotientByInfThirdPairCoordinates A B C))) :
    (A ⊓ B).mkQ
        (((ThreeRowNormalForm.thirdRowBasis (A := A) (B := B) (C := C) hC hABC
          (Sum.inr (Sum.inr i)) : C) : E)) =
      (A ⊓ B).mkQ
        (((ThreeRowNormalForm.variableBasis (A := A) (B := B) (C := C) hA hB
          (Sum.inr (Sum.inr (Sum.inr i))) : ↥(A ⊔ B)) : E)) := by
  simpa [ThreeRowNormalForm.thirdRowBasis, ThreeRowNormalForm.variableBasis] using
    (quotientByInfA1FstLiftFamily_pureRight_mkQ_eq_privateBasis
      (A := A) (B := B) (C := C)
      (V := ThreeRowNormalForm.secondPrivateComplement A B)
      (hB := hB)
      (hV := ThreeRowNormalForm.secondPrivateComplement_le A B)
      (hVdis := ThreeRowNormalForm.secondPrivateComplement_disjoint A B)
      (hVsup := ThreeRowNormalForm.secondPrivateComplement_sup A B)
      (hABC := hABC)
      (M := ThreeRowNormalForm.mixedComplement A B C)
      (hMle := ThreeRowNormalForm.mixedComplement_le A B C)
      (hMInr := ThreeRowNormalForm.mixedComplement_disjoint_inr A B C)
      (hMInl := ThreeRowNormalForm.mixedComplement_disjoint_inl A B C)
      (hPureDis := ThreeRowNormalForm.mixedComplement_pure_disjoint A B C)
      (hSup := ThreeRowNormalForm.mixedComplement_sup A B C)
      (u := ThreeRowNormalForm.pureLeftBasis A B C)
      (v := ThreeRowNormalForm.pureRightBasis A B C)
      (m := ThreeRowNormalForm.mixedFirstBasis A B C)
      (i := i))

/--
The canonical third-row mixed vector differs from the displayed
`y_head + z_head` variable expression by a shared vector in `A ⊓ B`.
-/
theorem ThreeRowNormalForm.thirdRowBasis_mixed_sub_variable_yMixed_add_zMixed_mem_shared
    {A B C : Submodule K E} (hA : A ≤ B ⊔ C) (hB : B ≤ A ⊔ C)
    (hC : C ≤ A ⊔ B) (hABC : A ⊓ B ⊓ C = ⊥)
    (i : Basis.ofVectorSpaceIndex K (productFstRange (ThreeRowNormalForm.mixedComplement A B C))) :
    (((ThreeRowNormalForm.thirdRowBasis (A := A) (B := B) (C := C) hC hABC
          (Sum.inl i) : C) : E) -
        (((ThreeRowNormalForm.variableBasis (A := A) (B := B) (C := C) hA hB
            (Sum.inr (Sum.inl (Sum.inl i))) : ↥(A ⊔ B)) : E) +
          ((ThreeRowNormalForm.variableBasis (A := A) (B := B) (C := C) hA hB
            (Sum.inr (Sum.inr (Sum.inl i))) : ↥(A ⊔ B)) : E))) ∈
      A ⊓ B := by
  have hq :=
    ThreeRowNormalForm.thirdRowBasis_mixed_mkQ_eq_variable_yMixed_add_zMixed
      hA hB hC hABC i
  have hq' :
      (A ⊓ B).mkQ
          (((ThreeRowNormalForm.thirdRowBasis (A := A) (B := B) (C := C) hC hABC
            (Sum.inl i) : C) : E)) =
        (A ⊓ B).mkQ
          (((ThreeRowNormalForm.variableBasis (A := A) (B := B) (C := C) hA hB
              (Sum.inr (Sum.inl (Sum.inl i))) : ↥(A ⊔ B)) : E) +
            ((ThreeRowNormalForm.variableBasis (A := A) (B := B) (C := C) hA hB
              (Sum.inr (Sum.inr (Sum.inl i))) : ↥(A ⊔ B)) : E)) := by
    simpa [map_add] using hq
  rw [Submodule.mkQ_apply] at hq'
  exact (Submodule.Quotient.eq (A ⊓ B)).mp hq'

/--
The canonical third-row pure-left vector differs from the displayed `y_tail`
variable by a shared vector in `A ⊓ B`.
-/
theorem ThreeRowNormalForm.thirdRowBasis_pureLeft_sub_variable_yPure_mem_shared
    {A B C : Submodule K E} (hA : A ≤ B ⊔ C) (hB : B ≤ A ⊔ C)
    (hC : C ≤ A ⊔ B) (hABC : A ⊓ B ⊓ C = ⊥)
    (i : Basis.ofVectorSpaceIndex K
      (productPureLeftCoord (quotientByInfThirdPairCoordinates A B C))) :
    (((ThreeRowNormalForm.thirdRowBasis (A := A) (B := B) (C := C) hC hABC
        (Sum.inr (Sum.inl i)) : C) : E) -
      ((ThreeRowNormalForm.variableBasis (A := A) (B := B) (C := C) hA hB
        (Sum.inr (Sum.inl (Sum.inr i))) : ↥(A ⊔ B)) : E)) ∈
      A ⊓ B := by
  have hq :=
    ThreeRowNormalForm.thirdRowBasis_pureLeft_mkQ_eq_variable_yPure
      hA hB hC hABC i
  rw [Submodule.mkQ_apply] at hq
  exact (Submodule.Quotient.eq (A ⊓ B)).mp hq

/--
The canonical third-row pure-right vector differs from the displayed `z_tail`
variable by a shared vector in `A ⊓ B`.
-/
theorem ThreeRowNormalForm.thirdRowBasis_pureRight_sub_variable_zPure_mem_shared
    {A B C : Submodule K E} (hA : A ≤ B ⊔ C) (hB : B ≤ A ⊔ C)
    (hC : C ≤ A ⊔ B) (hABC : A ⊓ B ⊓ C = ⊥)
    (i : Basis.ofVectorSpaceIndex K
      (productPureRightCoord (quotientByInfThirdPairCoordinates A B C))) :
    (((ThreeRowNormalForm.thirdRowBasis (A := A) (B := B) (C := C) hC hABC
        (Sum.inr (Sum.inr i)) : C) : E) -
      ((ThreeRowNormalForm.variableBasis (A := A) (B := B) (C := C) hA hB
        (Sum.inr (Sum.inr (Sum.inr i))) : ↥(A ⊔ B)) : E)) ∈
      A ⊓ B := by
  have hq :=
    ThreeRowNormalForm.thirdRowBasis_pureRight_mkQ_eq_variable_zPure
      hA hB hC hABC i
  rw [Submodule.mkQ_apply] at hq
  exact (Submodule.Quotient.eq (A ⊓ B)).mp hq

/--
The shared-block correction in the mixed third-row entry of the canonical
Lemma 4.6 basis.
-/
def ThreeRowNormalForm.thirdRowBasis_mixedSharedCorrection
    {A B C : Submodule K E} (hA : A ≤ B ⊔ C) (hB : B ≤ A ⊔ C)
    (hC : C ≤ A ⊔ B) (hABC : A ⊓ B ⊓ C = ⊥)
    (i : Basis.ofVectorSpaceIndex K (productFstRange (ThreeRowNormalForm.mixedComplement A B C))) :
    ↥(A ⊓ B) :=
  ⟨(((ThreeRowNormalForm.thirdRowBasis (A := A) (B := B) (C := C) hC hABC
        (Sum.inl i) : C) : E) -
      (((ThreeRowNormalForm.variableBasis (A := A) (B := B) (C := C) hA hB
          (Sum.inr (Sum.inl (Sum.inl i))) : ↥(A ⊔ B)) : E) +
        ((ThreeRowNormalForm.variableBasis (A := A) (B := B) (C := C) hA hB
          (Sum.inr (Sum.inr (Sum.inl i))) : ↥(A ⊔ B)) : E))),
    ThreeRowNormalForm.thirdRowBasis_mixed_sub_variable_yMixed_add_zMixed_mem_shared
      hA hB hC hABC i⟩

/--
In ambient coordinates, the mixed third-row vector is the displayed
`y_head + z_head` variable expression plus a shared-block correction.
-/
theorem ThreeRowNormalForm.thirdRowBasis_mixed_eq_sharedCorrection_add_variable_yMixed_add_zMixed
    {A B C : Submodule K E} (hA : A ≤ B ⊔ C) (hB : B ≤ A ⊔ C)
    (hC : C ≤ A ⊔ B) (hABC : A ⊓ B ⊓ C = ⊥)
    (i : Basis.ofVectorSpaceIndex K (productFstRange (ThreeRowNormalForm.mixedComplement A B C))) :
    ((ThreeRowNormalForm.thirdRowBasis (A := A) (B := B) (C := C) hC hABC
        (Sum.inl i) : C) : E) =
      ((ThreeRowNormalForm.thirdRowBasis_mixedSharedCorrection
          hA hB hC hABC i : ↥(A ⊓ B)) : E) +
        (((ThreeRowNormalForm.variableBasis (A := A) (B := B) (C := C) hA hB
            (Sum.inr (Sum.inl (Sum.inl i))) : ↥(A ⊔ B)) : E) +
          ((ThreeRowNormalForm.variableBasis (A := A) (B := B) (C := C) hA hB
            (Sum.inr (Sum.inr (Sum.inl i))) : ↥(A ⊔ B)) : E)) := by
  dsimp [ThreeRowNormalForm.thirdRowBasis_mixedSharedCorrection]
  abel

/--
Paper's redefinition step for the mixed coordinates: absorbing the shared
correction into the `y_head` variable makes the third-row mixed vector literally
`y_head + z_head`.
-/
theorem ThreeRowNormalForm.thirdRowBasis_mixed_eq_corrected_yMixed_add_zMixed
    {A B C : Submodule K E} (hA : A ≤ B ⊔ C) (hB : B ≤ A ⊔ C)
    (hC : C ≤ A ⊔ B) (hABC : A ⊓ B ⊓ C = ⊥)
    (i : Basis.ofVectorSpaceIndex K (productFstRange (ThreeRowNormalForm.mixedComplement A B C))) :
    ((ThreeRowNormalForm.thirdRowBasis (A := A) (B := B) (C := C) hC hABC
        (Sum.inl i) : C) : E) =
      (((ThreeRowNormalForm.variableBasis (A := A) (B := B) (C := C) hA hB
          (Sum.inr (Sum.inl (Sum.inl i))) : ↥(A ⊔ B)) : E) +
        ((ThreeRowNormalForm.thirdRowBasis_mixedSharedCorrection
          hA hB hC hABC i : ↥(A ⊓ B)) : E)) +
        ((ThreeRowNormalForm.variableBasis (A := A) (B := B) (C := C) hA hB
          (Sum.inr (Sum.inr (Sum.inl i))) : ↥(A ⊔ B)) : E) := by
  dsimp [ThreeRowNormalForm.thirdRowBasis_mixedSharedCorrection]
  abel

/--
The corrected mixed `y_head` variable remains in the first rowspace `A`, since
the absorbed correction lies in the shared block `A ⊓ B`.
-/
theorem ThreeRowNormalForm.corrected_yMixed_mem_firstRow
    {A B C : Submodule K E} (hA : A ≤ B ⊔ C) (hB : B ≤ A ⊔ C)
    (hC : C ≤ A ⊔ B) (hABC : A ⊓ B ⊓ C = ⊥)
    (i : Basis.ofVectorSpaceIndex K (productFstRange (ThreeRowNormalForm.mixedComplement A B C))) :
    (((ThreeRowNormalForm.variableBasis (A := A) (B := B) (C := C) hA hB
        (Sum.inr (Sum.inl (Sum.inl i))) : ↥(A ⊔ B)) : E) +
      ((ThreeRowNormalForm.thirdRowBasis_mixedSharedCorrection
        hA hB hC hABC i : ↥(A ⊓ B)) : E)) ∈
      A := by
  have hy :
      ((ThreeRowNormalForm.variableBasis (A := A) (B := B) (C := C) hA hB
          (Sum.inr (Sum.inl (Sum.inl i))) : ↥(A ⊔ B)) : E) ∈ A := by
    rw [← ThreeRowNormalForm.firstRowBasis_mixed_eq_variable_yMixed hA hB i]
    exact (ThreeRowNormalForm.firstRowBasis (A := A) (B := B) (C := C) hA
      (Sum.inr (Sum.inl i))).2
  have hcorr :
      ((ThreeRowNormalForm.thirdRowBasis_mixedSharedCorrection
        hA hB hC hABC i : ↥(A ⊓ B)) : E) ∈ A :=
    (Submodule.mem_inf.mp
      (ThreeRowNormalForm.thirdRowBasis_mixedSharedCorrection
        hA hB hC hABC i).2).1
  exact A.add_mem hy hcorr

/--
The shared-block correction in the pure-left third-row entry of the canonical
Lemma 4.6 basis.
-/
def ThreeRowNormalForm.thirdRowBasis_pureLeftSharedCorrection
    {A B C : Submodule K E} (hA : A ≤ B ⊔ C) (hB : B ≤ A ⊔ C)
    (hC : C ≤ A ⊔ B) (hABC : A ⊓ B ⊓ C = ⊥)
    (i : Basis.ofVectorSpaceIndex K
      (productPureLeftCoord (quotientByInfThirdPairCoordinates A B C))) :
    ↥(A ⊓ B) :=
  ⟨(((ThreeRowNormalForm.thirdRowBasis (A := A) (B := B) (C := C) hC hABC
        (Sum.inr (Sum.inl i)) : C) : E) -
      ((ThreeRowNormalForm.variableBasis (A := A) (B := B) (C := C) hA hB
        (Sum.inr (Sum.inl (Sum.inr i))) : ↥(A ⊔ B)) : E)),
    ThreeRowNormalForm.thirdRowBasis_pureLeft_sub_variable_yPure_mem_shared
      hA hB hC hABC i⟩

/--
In ambient coordinates, the pure-left third-row vector is the displayed
`y_tail` variable plus a shared-block correction.
-/
theorem ThreeRowNormalForm.thirdRowBasis_pureLeft_eq_sharedCorrection_add_variable_yPure
    {A B C : Submodule K E} (hA : A ≤ B ⊔ C) (hB : B ≤ A ⊔ C)
    (hC : C ≤ A ⊔ B) (hABC : A ⊓ B ⊓ C = ⊥)
    (i : Basis.ofVectorSpaceIndex K
      (productPureLeftCoord (quotientByInfThirdPairCoordinates A B C))) :
    ((ThreeRowNormalForm.thirdRowBasis (A := A) (B := B) (C := C) hC hABC
        (Sum.inr (Sum.inl i)) : C) : E) =
      ((ThreeRowNormalForm.thirdRowBasis_pureLeftSharedCorrection
          hA hB hC hABC i : ↥(A ⊓ B)) : E) +
        ((ThreeRowNormalForm.variableBasis (A := A) (B := B) (C := C) hA hB
          (Sum.inr (Sum.inl (Sum.inr i))) : ↥(A ⊔ B)) : E) := by
  dsimp [ThreeRowNormalForm.thirdRowBasis_pureLeftSharedCorrection]
  abel

/--
Paper's redefinition step for the pure-left coordinates: absorbing the shared
correction into the `y_tail` variable makes the third-row pure-left vector
literal `y_tail`.
-/
theorem ThreeRowNormalForm.thirdRowBasis_pureLeft_eq_corrected_yPure
    {A B C : Submodule K E} (hA : A ≤ B ⊔ C) (hB : B ≤ A ⊔ C)
    (hC : C ≤ A ⊔ B) (hABC : A ⊓ B ⊓ C = ⊥)
    (i : Basis.ofVectorSpaceIndex K
      (productPureLeftCoord (quotientByInfThirdPairCoordinates A B C))) :
    ((ThreeRowNormalForm.thirdRowBasis (A := A) (B := B) (C := C) hC hABC
        (Sum.inr (Sum.inl i)) : C) : E) =
      ((ThreeRowNormalForm.variableBasis (A := A) (B := B) (C := C) hA hB
        (Sum.inr (Sum.inl (Sum.inr i))) : ↥(A ⊔ B)) : E) +
        ((ThreeRowNormalForm.thirdRowBasis_pureLeftSharedCorrection
          hA hB hC hABC i : ↥(A ⊓ B)) : E) := by
  dsimp [ThreeRowNormalForm.thirdRowBasis_pureLeftSharedCorrection]
  abel

/--
The corrected pure-left `y_tail` variable remains in the first rowspace `A`.
-/
theorem ThreeRowNormalForm.corrected_yPure_mem_firstRow
    {A B C : Submodule K E} (hA : A ≤ B ⊔ C) (hB : B ≤ A ⊔ C)
    (hC : C ≤ A ⊔ B) (hABC : A ⊓ B ⊓ C = ⊥)
    (i : Basis.ofVectorSpaceIndex K
      (productPureLeftCoord (quotientByInfThirdPairCoordinates A B C))) :
    (((ThreeRowNormalForm.variableBasis (A := A) (B := B) (C := C) hA hB
        (Sum.inr (Sum.inl (Sum.inr i))) : ↥(A ⊔ B)) : E) +
      ((ThreeRowNormalForm.thirdRowBasis_pureLeftSharedCorrection
        hA hB hC hABC i : ↥(A ⊓ B)) : E)) ∈
      A := by
  have hy :
      ((ThreeRowNormalForm.variableBasis (A := A) (B := B) (C := C) hA hB
          (Sum.inr (Sum.inl (Sum.inr i))) : ↥(A ⊔ B)) : E) ∈ A := by
    rw [← ThreeRowNormalForm.firstRowBasis_pureLeft_eq_variable_yPure hA hB i]
    exact (ThreeRowNormalForm.firstRowBasis (A := A) (B := B) (C := C) hA
      (Sum.inr (Sum.inr i))).2
  have hcorr :
      ((ThreeRowNormalForm.thirdRowBasis_pureLeftSharedCorrection
        hA hB hC hABC i : ↥(A ⊓ B)) : E) ∈ A :=
    (Submodule.mem_inf.mp
      (ThreeRowNormalForm.thirdRowBasis_pureLeftSharedCorrection
        hA hB hC hABC i).2).1
  exact A.add_mem hy hcorr

/--
The shared-block correction in the pure-right third-row entry of the canonical
Lemma 4.6 basis.
-/
def ThreeRowNormalForm.thirdRowBasis_pureRightSharedCorrection
    {A B C : Submodule K E} (hA : A ≤ B ⊔ C) (hB : B ≤ A ⊔ C)
    (hC : C ≤ A ⊔ B) (hABC : A ⊓ B ⊓ C = ⊥)
    (i : Basis.ofVectorSpaceIndex K
      (productPureRightCoord (quotientByInfThirdPairCoordinates A B C))) :
    ↥(A ⊓ B) :=
  ⟨(((ThreeRowNormalForm.thirdRowBasis (A := A) (B := B) (C := C) hC hABC
        (Sum.inr (Sum.inr i)) : C) : E) -
      ((ThreeRowNormalForm.variableBasis (A := A) (B := B) (C := C) hA hB
        (Sum.inr (Sum.inr (Sum.inr i))) : ↥(A ⊔ B)) : E)),
    ThreeRowNormalForm.thirdRowBasis_pureRight_sub_variable_zPure_mem_shared
      hA hB hC hABC i⟩

/--
In ambient coordinates, the pure-right third-row vector is the displayed
`z_tail` variable plus a shared-block correction.
-/
theorem ThreeRowNormalForm.thirdRowBasis_pureRight_eq_sharedCorrection_add_variable_zPure
    {A B C : Submodule K E} (hA : A ≤ B ⊔ C) (hB : B ≤ A ⊔ C)
    (hC : C ≤ A ⊔ B) (hABC : A ⊓ B ⊓ C = ⊥)
    (i : Basis.ofVectorSpaceIndex K
      (productPureRightCoord (quotientByInfThirdPairCoordinates A B C))) :
    ((ThreeRowNormalForm.thirdRowBasis (A := A) (B := B) (C := C) hC hABC
        (Sum.inr (Sum.inr i)) : C) : E) =
      ((ThreeRowNormalForm.thirdRowBasis_pureRightSharedCorrection
          hA hB hC hABC i : ↥(A ⊓ B)) : E) +
        ((ThreeRowNormalForm.variableBasis (A := A) (B := B) (C := C) hA hB
          (Sum.inr (Sum.inr (Sum.inr i))) : ↥(A ⊔ B)) : E) := by
  dsimp [ThreeRowNormalForm.thirdRowBasis_pureRightSharedCorrection]
  abel

/--
Paper's redefinition step for the pure-right coordinates: absorbing the shared
correction into the `z_tail` variable makes the third-row pure-right vector
literal `z_tail`.
-/
theorem ThreeRowNormalForm.thirdRowBasis_pureRight_eq_corrected_zPure
    {A B C : Submodule K E} (hA : A ≤ B ⊔ C) (hB : B ≤ A ⊔ C)
    (hC : C ≤ A ⊔ B) (hABC : A ⊓ B ⊓ C = ⊥)
    (i : Basis.ofVectorSpaceIndex K
      (productPureRightCoord (quotientByInfThirdPairCoordinates A B C))) :
    ((ThreeRowNormalForm.thirdRowBasis (A := A) (B := B) (C := C) hC hABC
        (Sum.inr (Sum.inr i)) : C) : E) =
      ((ThreeRowNormalForm.variableBasis (A := A) (B := B) (C := C) hA hB
        (Sum.inr (Sum.inr (Sum.inr i))) : ↥(A ⊔ B)) : E) +
        ((ThreeRowNormalForm.thirdRowBasis_pureRightSharedCorrection
          hA hB hC hABC i : ↥(A ⊓ B)) : E) := by
  dsimp [ThreeRowNormalForm.thirdRowBasis_pureRightSharedCorrection]
  abel

/--
The corrected pure-right `z_tail` variable remains in the second rowspace `B`.
-/
theorem ThreeRowNormalForm.corrected_zPure_mem_secondRow
    {A B C : Submodule K E} (hA : A ≤ B ⊔ C) (hB : B ≤ A ⊔ C)
    (hC : C ≤ A ⊔ B) (hABC : A ⊓ B ⊓ C = ⊥)
    (i : Basis.ofVectorSpaceIndex K
      (productPureRightCoord (quotientByInfThirdPairCoordinates A B C))) :
    (((ThreeRowNormalForm.variableBasis (A := A) (B := B) (C := C) hA hB
        (Sum.inr (Sum.inr (Sum.inr i))) : ↥(A ⊔ B)) : E) +
      ((ThreeRowNormalForm.thirdRowBasis_pureRightSharedCorrection
        hA hB hC hABC i : ↥(A ⊓ B)) : E)) ∈
      B := by
  have hz :
      ((ThreeRowNormalForm.variableBasis (A := A) (B := B) (C := C) hA hB
          (Sum.inr (Sum.inr (Sum.inr i))) : ↥(A ⊔ B)) : E) ∈ B := by
    rw [← ThreeRowNormalForm.secondRowBasis_pureRight_eq_variable_zPure hA hB i]
    exact (ThreeRowNormalForm.secondRowBasis (A := A) (B := B) (C := C) hB
      (Sum.inr (Sum.inr i))).2
  have hcorr :
      ((ThreeRowNormalForm.thirdRowBasis_pureRightSharedCorrection
        hA hB hC hABC i : ↥(A ⊓ B)) : E) ∈ B :=
    (Submodule.mem_inf.mp
      (ThreeRowNormalForm.thirdRowBasis_pureRightSharedCorrection
        hA hB hC hABC i).2).2
  exact B.add_mem hz hcorr

/--
The first-row variables after the paper's shared-correction redefinition:
`w`, corrected `y_head`, and corrected `y_tail`.
-/
def ThreeRowNormalForm.correctedFirstVariableFamily
    {A B C : Submodule K E} (hA : A ≤ B ⊔ C) (hB : B ≤ A ⊔ C)
    (hC : C ≤ A ⊔ B) (hABC : A ⊓ B ⊓ C = ⊥) :
    (Basis.ofVectorSpaceIndex K ↥(A ⊓ B) ⊕
      (Basis.ofVectorSpaceIndex K (productFstRange (ThreeRowNormalForm.mixedComplement A B C)) ⊕
        Basis.ofVectorSpaceIndex K
          (productPureLeftCoord (quotientByInfThirdPairCoordinates A B C)))) → A
  | Sum.inl i =>
      ⟨((ThreeRowNormalForm.sharedBasis A B i : ↥(A ⊓ B)) : E),
        (Submodule.mem_inf.mp (ThreeRowNormalForm.sharedBasis A B i).2).1⟩
  | Sum.inr (Sum.inl i) =>
      ⟨((ThreeRowNormalForm.thirdRowBasis_mixedSharedCorrection
            hA hB hC hABC i : ↥(A ⊓ B)) : E) +
          ((ThreeRowNormalForm.firstRowBasis (A := A) (B := B) (C := C) hA
            (Sum.inr (Sum.inl i)) : A) : E),
        A.add_mem
          (Submodule.mem_inf.mp
            (ThreeRowNormalForm.thirdRowBasis_mixedSharedCorrection
              hA hB hC hABC i).2).1
          (ThreeRowNormalForm.firstRowBasis (A := A) (B := B) (C := C) hA
            (Sum.inr (Sum.inl i))).2⟩
  | Sum.inr (Sum.inr i) =>
      ⟨((ThreeRowNormalForm.thirdRowBasis_pureLeftSharedCorrection
            hA hB hC hABC i : ↥(A ⊓ B)) : E) +
          ((ThreeRowNormalForm.firstRowBasis (A := A) (B := B) (C := C) hA
            (Sum.inr (Sum.inr i)) : A) : E),
        A.add_mem
          (Submodule.mem_inf.mp
            (ThreeRowNormalForm.thirdRowBasis_pureLeftSharedCorrection
              hA hB hC hABC i).2).1
          (ThreeRowNormalForm.firstRowBasis (A := A) (B := B) (C := C) hA
            (Sum.inr (Sum.inr i))).2⟩

/--
The corrected first-row variables remain linearly independent after absorbing
shared-block correction terms.
-/
theorem ThreeRowNormalForm.correctedFirstVariableFamily_linearIndependent
    {A B C : Submodule K E} (hA : A ≤ B ⊔ C) (hB : B ≤ A ⊔ C)
    (hC : C ≤ A ⊔ B) (hABC : A ⊓ B ⊓ C = ⊥) :
    LinearIndependent K
      (ThreeRowNormalForm.correctedFirstVariableFamily (A := A) (B := B) (C := C)
        hA hB hC hABC) := by
  let privateBasis :=
    quotientByInfA1FstPrivateBasis
      (A := A) (B := B) (C := C)
      (U := ThreeRowNormalForm.firstPrivateComplement A B)
      hA
      (ThreeRowNormalForm.firstPrivateComplement_le A B)
      (ThreeRowNormalForm.firstPrivateComplement_disjoint A B)
      (ThreeRowNormalForm.firstPrivateComplement_sup A B)
      (ThreeRowNormalForm.mixedComplement A B C)
      (ThreeRowNormalForm.mixedComplement_le A B C)
      (ThreeRowNormalForm.mixedComplement_disjoint_inr A B C)
      (ThreeRowNormalForm.mixedComplement_pure_disjoint A B C)
      (ThreeRowNormalForm.mixedComplement_sup A B C)
      (ThreeRowNormalForm.pureLeftBasis A B C)
      (ThreeRowNormalForm.pureRightBasis A B C)
      (ThreeRowNormalForm.mixedFirstBasis A B C)
  let tailPrivate :
      (Basis.ofVectorSpaceIndex K (productFstRange (ThreeRowNormalForm.mixedComplement A B C)) ⊕
        Basis.ofVectorSpaceIndex K
          (productPureLeftCoord (quotientByInfThirdPairCoordinates A B C))) →
        ThreeRowNormalForm.firstPrivateComplement A B :=
    Sum.elim (fun i => privateBasis (Sum.inr i)) (fun i => privateBasis (Sum.inl i))
  let tailNoise :
      (Basis.ofVectorSpaceIndex K (productFstRange (ThreeRowNormalForm.mixedComplement A B C)) ⊕
        Basis.ofVectorSpaceIndex K
          (productPureLeftCoord (quotientByInfThirdPairCoordinates A B C))) →
        ↥(A ⊓ B) :=
    Sum.elim
      (fun i => ThreeRowNormalForm.thirdRowBasis_mixedSharedCorrection
        hA hB hC hABC i)
      (fun i => ThreeRowNormalForm.thirdRowBasis_pureLeftSharedCorrection
        hA hB hC hABC i)
  have htail : LinearIndependent K tailPrivate := by
    let e :
        (Basis.ofVectorSpaceIndex K (productFstRange (ThreeRowNormalForm.mixedComplement A B C)) ⊕
          Basis.ofVectorSpaceIndex K
            (productPureLeftCoord (quotientByInfThirdPairCoordinates A B C))) ≃
          (Basis.ofVectorSpaceIndex K
            (productPureLeftCoord (quotientByInfThirdPairCoordinates A B C)) ⊕
          Basis.ofVectorSpaceIndex K (productFstRange (ThreeRowNormalForm.mixedComplement A B C))) :=
      Equiv.sumComm _ _
    have h := privateBasis.linearIndependent.comp e e.injective
    have hfun : privateBasis ∘ e = tailPrivate := by
      funext s
      cases s <;> rfl
    rw [hfun] at h
    exact h
  have hE :
      LinearIndependent K
        (fun s =>
          ((ThreeRowNormalForm.correctedFirstVariableFamily
            (A := A) (B := B) (C := C) hA hB hC hABC s : A) : E)) := by
    have hshear :=
      submodulePairSum_rightNoise_linearIndependent
        (A := A ⊓ B) (B := ThreeRowNormalForm.firstPrivateComplement A B)
        (ThreeRowNormalForm.firstPrivateComplement_disjoint A B)
        (ThreeRowNormalForm.sharedBasis A B) tailPrivate tailNoise
        (ThreeRowNormalForm.sharedBasis A B).linearIndependent htail
    convert hshear using 1
    funext s
    cases s with
    | inl i =>
        rfl
    | inr s =>
        cases s <;>
          simp [ThreeRowNormalForm.correctedFirstVariableFamily, tailPrivate, tailNoise,
            privateBasis,
            ThreeRowNormalForm.firstRowBasis, quotientByInfA1FstFirstRowPaperBasis,
            quotientByInfA1FstFirstRowBasis, ThreeRowNormalForm.rowIndexEquiv]
  exact LinearIndependent.of_comp A.subtype hE

/--
The corrected first-row variables after the paper's shared-correction
redefinition still span the first rowspace.
-/
theorem ThreeRowNormalForm.correctedFirstVariableFamily_span
    {A B C : Submodule K E} (hA : A ≤ B ⊔ C) (hB : B ≤ A ⊔ C)
    (hC : C ≤ A ⊔ B) (hABC : A ⊓ B ⊓ C = ⊥) :
    Submodule.span K
        (Set.range fun s =>
          ((ThreeRowNormalForm.correctedFirstVariableFamily (A := A) (B := B) (C := C)
            hA hB hC hABC s : A) : E)) =
      A := by
  let privateBasis :=
    quotientByInfA1FstPrivateBasis
      (A := A) (B := B) (C := C)
      (U := ThreeRowNormalForm.firstPrivateComplement A B)
      hA
      (ThreeRowNormalForm.firstPrivateComplement_le A B)
      (ThreeRowNormalForm.firstPrivateComplement_disjoint A B)
      (ThreeRowNormalForm.firstPrivateComplement_sup A B)
      (ThreeRowNormalForm.mixedComplement A B C)
      (ThreeRowNormalForm.mixedComplement_le A B C)
      (ThreeRowNormalForm.mixedComplement_disjoint_inr A B C)
      (ThreeRowNormalForm.mixedComplement_pure_disjoint A B C)
      (ThreeRowNormalForm.mixedComplement_sup A B C)
      (ThreeRowNormalForm.pureLeftBasis A B C)
      (ThreeRowNormalForm.pureRightBasis A B C)
      (ThreeRowNormalForm.mixedFirstBasis A B C)
  let tailPrivate :
      (Basis.ofVectorSpaceIndex K (productFstRange (ThreeRowNormalForm.mixedComplement A B C)) ⊕
        Basis.ofVectorSpaceIndex K
          (productPureLeftCoord (quotientByInfThirdPairCoordinates A B C))) →
        ThreeRowNormalForm.firstPrivateComplement A B :=
    Sum.elim (fun i => privateBasis (Sum.inr i)) (fun i => privateBasis (Sum.inl i))
  let tailNoise :
      (Basis.ofVectorSpaceIndex K (productFstRange (ThreeRowNormalForm.mixedComplement A B C)) ⊕
        Basis.ofVectorSpaceIndex K
          (productPureLeftCoord (quotientByInfThirdPairCoordinates A B C))) →
        ↥(A ⊓ B) :=
    Sum.elim
      (fun i => ThreeRowNormalForm.thirdRowBasis_mixedSharedCorrection
        hA hB hC hABC i)
      (fun i => ThreeRowNormalForm.thirdRowBasis_pureLeftSharedCorrection
        hA hB hC hABC i)
  have htailSpan :
      Submodule.span K
          (Set.range fun s => ((tailPrivate s : ThreeRowNormalForm.firstPrivateComplement A B) : E)) =
        ThreeRowNormalForm.firstPrivateComplement A B := by
    let e :
        (Basis.ofVectorSpaceIndex K (productFstRange (ThreeRowNormalForm.mixedComplement A B C)) ⊕
          Basis.ofVectorSpaceIndex K
            (productPureLeftCoord (quotientByInfThirdPairCoordinates A B C))) ≃
          (Basis.ofVectorSpaceIndex K
            (productPureLeftCoord (quotientByInfThirdPairCoordinates A B C)) ⊕
          Basis.ofVectorSpaceIndex K (productFstRange (ThreeRowNormalForm.mixedComplement A B C))) :=
      Equiv.sumComm _ _
    have hrange :
        Set.range (fun s => ((tailPrivate s : ThreeRowNormalForm.firstPrivateComplement A B) : E)) =
          Set.range
            (fun t => ((privateBasis t : ThreeRowNormalForm.firstPrivateComplement A B) : E)) := by
      ext x
      constructor
      · rintro ⟨s, rfl⟩
        exact ⟨e s, by cases s <;> rfl⟩
      · rintro ⟨t, rfl⟩
        exact ⟨e.symm t, by cases t <;> rfl⟩
    rw [hrange]
    exact span_submodule_basis_coe (ThreeRowNormalForm.firstPrivateComplement A B) privateBasis
  have hraw :=
    submodulePairSum_rightNoise_span
      (A := A ⊓ B) (B := ThreeRowNormalForm.firstPrivateComplement A B)
      (ThreeRowNormalForm.sharedBasis A B) tailPrivate tailNoise
      (span_submodule_basis_coe (A ⊓ B) (ThreeRowNormalForm.sharedBasis A B)) htailSpan
  rw [ThreeRowNormalForm.firstPrivateComplement_sup A B] at hraw
  have hfamily :
      (fun s =>
        ((ThreeRowNormalForm.correctedFirstVariableFamily (A := A) (B := B) (C := C)
          hA hB hC hABC s : A) : E)) =
        Sum.elim (fun i => ((ThreeRowNormalForm.sharedBasis A B i : ↥(A ⊓ B)) : E))
          (fun s => ((tailNoise s : ↥(A ⊓ B)) : E) +
            ((tailPrivate s : ThreeRowNormalForm.firstPrivateComplement A B) : E)) := by
    funext s
    cases s with
    | inl i =>
        rfl
    | inr s =>
        cases s <;>
          simp [ThreeRowNormalForm.correctedFirstVariableFamily, tailPrivate, tailNoise,
            privateBasis,
            ThreeRowNormalForm.firstRowBasis, quotientByInfA1FstFirstRowPaperBasis,
            quotientByInfA1FstFirstRowBasis, ThreeRowNormalForm.rowIndexEquiv]
  rw [hfamily]
  exact hraw

/--
The full corrected `w,y,z` variable family used after Lemma 4.6: shared
variables, corrected `y` variables, unchanged mixed `z` variables, and corrected
pure-right `z` variables.
-/
def ThreeRowNormalForm.correctedVariableFamily
    {A B C : Submodule K E} (hA : A ≤ B ⊔ C) (hB : B ≤ A ⊔ C)
    (hC : C ≤ A ⊔ B) (hABC : A ⊓ B ⊓ C = ⊥) :
    (Basis.ofVectorSpaceIndex K ↥(A ⊓ B) ⊕
      ((Basis.ofVectorSpaceIndex K (productFstRange (ThreeRowNormalForm.mixedComplement A B C)) ⊕
          Basis.ofVectorSpaceIndex K
            (productPureLeftCoord (quotientByInfThirdPairCoordinates A B C))) ⊕
        (Basis.ofVectorSpaceIndex K (productFstRange (ThreeRowNormalForm.mixedComplement A B C)) ⊕
          Basis.ofVectorSpaceIndex K
            (productPureRightCoord (quotientByInfThirdPairCoordinates A B C))))) → E :=
  fun s =>
    Sum.elim
      (fun y =>
        ((ThreeRowNormalForm.correctedFirstVariableFamily
          (A := A) (B := B) (C := C) hA hB hC hABC y : A) : E))
      (Sum.elim
        (fun i =>
          ((ThreeRowNormalForm.secondRowBasis (A := A) (B := B) (C := C) hB
            (Sum.inr (Sum.inl i)) : B) : E))
        (fun i =>
          ((ThreeRowNormalForm.thirdRowBasis_pureRightSharedCorrection
              hA hB hC hABC i : ↥(A ⊓ B)) : E) +
            ((ThreeRowNormalForm.secondRowBasis (A := A) (B := B) (C := C) hB
              (Sum.inr (Sum.inr i)) : B) : E)))
      ((Equiv.sumAssoc
        (Basis.ofVectorSpaceIndex K ↥(A ⊓ B))
        (Basis.ofVectorSpaceIndex K (productFstRange (ThreeRowNormalForm.mixedComplement A B C)) ⊕
          Basis.ofVectorSpaceIndex K
            (productPureLeftCoord (quotientByInfThirdPairCoordinates A B C)))
        (Basis.ofVectorSpaceIndex K (productFstRange (ThreeRowNormalForm.mixedComplement A B C)) ⊕
          Basis.ofVectorSpaceIndex K
            (productPureRightCoord (quotientByInfThirdPairCoordinates A B C)))).symm s)

/--
The full corrected `w,y,z` variable family is linearly independent.  This is
the formal change-of-variables fact used after TR18-006 Lemma 4.6.
-/
theorem ThreeRowNormalForm.correctedVariableFamily_linearIndependent
    {A B C : Submodule K E} (hA : A ≤ B ⊔ C) (hB : B ≤ A ⊔ C)
    (hC : C ≤ A ⊔ B) (hABC : A ⊓ B ⊓ C = ⊥) :
    LinearIndependent K
      (ThreeRowNormalForm.correctedVariableFamily (A := A) (B := B) (C := C)
        hA hB hC hABC) := by
  let zPrivateBasis :=
    quotientByInfA1SndPrivateBasis
      (A := A) (B := B) (C := C)
      (V := ThreeRowNormalForm.secondPrivateComplement A B)
      hB
      (ThreeRowNormalForm.secondPrivateComplement_le A B)
      (ThreeRowNormalForm.secondPrivateComplement_disjoint A B)
      (ThreeRowNormalForm.secondPrivateComplement_sup A B)
      (ThreeRowNormalForm.mixedComplement A B C)
      (ThreeRowNormalForm.mixedComplement_le A B C)
      (ThreeRowNormalForm.mixedComplement_disjoint_inl A B C)
      (ThreeRowNormalForm.mixedComplement_pure_disjoint A B C)
      (ThreeRowNormalForm.mixedComplement_sup A B C)
      (ThreeRowNormalForm.pureLeftBasis A B C)
      (ThreeRowNormalForm.pureRightBasis A B C)
      (productFstSndRangeBasis (ThreeRowNormalForm.mixedComplement A B C)
        (ThreeRowNormalForm.mixedComplement_disjoint_inr A B C)
        (ThreeRowNormalForm.mixedComplement_disjoint_inl A B C)
        (ThreeRowNormalForm.mixedFirstBasis A B C))
  let zPrivate :
      (Basis.ofVectorSpaceIndex K (productFstRange (ThreeRowNormalForm.mixedComplement A B C)) ⊕
        Basis.ofVectorSpaceIndex K
          (productPureRightCoord (quotientByInfThirdPairCoordinates A B C))) →
        ThreeRowNormalForm.secondPrivateComplement A B :=
    Sum.elim (fun i => zPrivateBasis (Sum.inr i)) (fun i => zPrivateBasis (Sum.inl i))
  let zNoise :
      (Basis.ofVectorSpaceIndex K (productFstRange (ThreeRowNormalForm.mixedComplement A B C)) ⊕
        Basis.ofVectorSpaceIndex K
          (productPureRightCoord (quotientByInfThirdPairCoordinates A B C))) → A :=
    Sum.elim (fun _ => 0)
      (fun i =>
        ⟨((ThreeRowNormalForm.thirdRowBasis_pureRightSharedCorrection
            hA hB hC hABC i : ↥(A ⊓ B)) : E),
          (Submodule.mem_inf.mp
            (ThreeRowNormalForm.thirdRowBasis_pureRightSharedCorrection
              hA hB hC hABC i).2).1⟩)
  have hzPrivate : LinearIndependent K zPrivate := by
    let e :
        (Basis.ofVectorSpaceIndex K (productFstRange (ThreeRowNormalForm.mixedComplement A B C)) ⊕
          Basis.ofVectorSpaceIndex K
            (productPureRightCoord (quotientByInfThirdPairCoordinates A B C))) ≃
          (Basis.ofVectorSpaceIndex K
            (productPureRightCoord (quotientByInfThirdPairCoordinates A B C)) ⊕
          Basis.ofVectorSpaceIndex K (productFstRange (ThreeRowNormalForm.mixedComplement A B C))) :=
      Equiv.sumComm _ _
    have h := zPrivateBasis.linearIndependent.comp e e.injective
    have hfun : zPrivateBasis ∘ e = zPrivate := by
      funext s
      cases s <;> rfl
    rw [hfun] at h
    exact h
  have hraw :=
    submodulePairSum_rightNoise_linearIndependent
      (A := A) (B := ThreeRowNormalForm.secondPrivateComplement A B)
      (disjoint_right_private_of_disjoint_inf
        (ThreeRowNormalForm.secondPrivateComplement_le A B)
        (ThreeRowNormalForm.secondPrivateComplement_disjoint A B))
      (ThreeRowNormalForm.correctedFirstVariableFamily
        (A := A) (B := B) (C := C) hA hB hC hABC)
      zPrivate zNoise
      (ThreeRowNormalForm.correctedFirstVariableFamily_linearIndependent
        (A := A) (B := B) (C := C) hA hB hC hABC)
      hzPrivate
  let variableAssoc :=
    Equiv.sumAssoc
      (Basis.ofVectorSpaceIndex K ↥(A ⊓ B))
      (Basis.ofVectorSpaceIndex K (productFstRange (ThreeRowNormalForm.mixedComplement A B C)) ⊕
        Basis.ofVectorSpaceIndex K
          (productPureLeftCoord (quotientByInfThirdPairCoordinates A B C)))
      (Basis.ofVectorSpaceIndex K (productFstRange (ThreeRowNormalForm.mixedComplement A B C)) ⊕
        Basis.ofVectorSpaceIndex K
          (productPureRightCoord (quotientByInfThirdPairCoordinates A B C)))
  have hcomp :=
    hraw.comp variableAssoc.symm variableAssoc.symm.injective
  convert hcomp using 1
  funext s
  cases hs : variableAssoc.symm s with
  | inl y =>
      simp [ThreeRowNormalForm.correctedVariableFamily, variableAssoc, hs]
  | inr z =>
      cases z with
      | inl i =>
          simp [ThreeRowNormalForm.correctedVariableFamily, variableAssoc, hs, zPrivate,
            zNoise, zPrivateBasis, ThreeRowNormalForm.secondRowBasis,
            quotientByInfA1SndSecondRowPaperBasis, quotientByInfA1SndSecondRowBasis,
            ThreeRowNormalForm.rowIndexEquiv]
      | inr i =>
          simp [ThreeRowNormalForm.correctedVariableFamily, variableAssoc, hs, zPrivate,
            zNoise, zPrivateBasis, ThreeRowNormalForm.secondRowBasis,
            quotientByInfA1SndSecondRowPaperBasis, quotientByInfA1SndSecondRowBasis,
            ThreeRowNormalForm.rowIndexEquiv]

/--
The full corrected `w,y,z` variable family used after Lemma 4.6 still spans
the ambient first-two-rowspace span `A ⊔ B`.
-/
theorem ThreeRowNormalForm.correctedVariableFamily_span
    {A B C : Submodule K E} (hA : A ≤ B ⊔ C) (hB : B ≤ A ⊔ C)
    (hC : C ≤ A ⊔ B) (hABC : A ⊓ B ⊓ C = ⊥) :
    Submodule.span K
        (Set.range (ThreeRowNormalForm.correctedVariableFamily (A := A) (B := B) (C := C)
          hA hB hC hABC)) =
      A ⊔ B := by
  let zPrivateBasis :=
    quotientByInfA1SndPrivateBasis
      (A := A) (B := B) (C := C)
      (V := ThreeRowNormalForm.secondPrivateComplement A B)
      hB
      (ThreeRowNormalForm.secondPrivateComplement_le A B)
      (ThreeRowNormalForm.secondPrivateComplement_disjoint A B)
      (ThreeRowNormalForm.secondPrivateComplement_sup A B)
      (ThreeRowNormalForm.mixedComplement A B C)
      (ThreeRowNormalForm.mixedComplement_le A B C)
      (ThreeRowNormalForm.mixedComplement_disjoint_inl A B C)
      (ThreeRowNormalForm.mixedComplement_pure_disjoint A B C)
      (ThreeRowNormalForm.mixedComplement_sup A B C)
      (ThreeRowNormalForm.pureLeftBasis A B C)
      (ThreeRowNormalForm.pureRightBasis A B C)
      (productFstSndRangeBasis (ThreeRowNormalForm.mixedComplement A B C)
        (ThreeRowNormalForm.mixedComplement_disjoint_inr A B C)
        (ThreeRowNormalForm.mixedComplement_disjoint_inl A B C)
        (ThreeRowNormalForm.mixedFirstBasis A B C))
  let zPrivate :
      (Basis.ofVectorSpaceIndex K (productFstRange (ThreeRowNormalForm.mixedComplement A B C)) ⊕
        Basis.ofVectorSpaceIndex K
          (productPureRightCoord (quotientByInfThirdPairCoordinates A B C))) →
        ThreeRowNormalForm.secondPrivateComplement A B :=
    Sum.elim (fun i => zPrivateBasis (Sum.inr i)) (fun i => zPrivateBasis (Sum.inl i))
  let zNoise :
      (Basis.ofVectorSpaceIndex K (productFstRange (ThreeRowNormalForm.mixedComplement A B C)) ⊕
        Basis.ofVectorSpaceIndex K
          (productPureRightCoord (quotientByInfThirdPairCoordinates A B C))) → A :=
    Sum.elim (fun _ => 0)
      (fun i =>
        ⟨((ThreeRowNormalForm.thirdRowBasis_pureRightSharedCorrection
            hA hB hC hABC i : ↥(A ⊓ B)) : E),
          (Submodule.mem_inf.mp
            (ThreeRowNormalForm.thirdRowBasis_pureRightSharedCorrection
              hA hB hC hABC i).2).1⟩)
  have hzSpan :
      Submodule.span K
          (Set.range fun s => ((zPrivate s : ThreeRowNormalForm.secondPrivateComplement A B) : E)) =
        ThreeRowNormalForm.secondPrivateComplement A B := by
    let e :
        (Basis.ofVectorSpaceIndex K (productFstRange (ThreeRowNormalForm.mixedComplement A B C)) ⊕
          Basis.ofVectorSpaceIndex K
            (productPureRightCoord (quotientByInfThirdPairCoordinates A B C))) ≃
          (Basis.ofVectorSpaceIndex K
            (productPureRightCoord (quotientByInfThirdPairCoordinates A B C)) ⊕
          Basis.ofVectorSpaceIndex K (productFstRange (ThreeRowNormalForm.mixedComplement A B C))) :=
      Equiv.sumComm _ _
    have hrange :
        Set.range (fun s => ((zPrivate s : ThreeRowNormalForm.secondPrivateComplement A B) : E)) =
          Set.range
            (fun t => ((zPrivateBasis t : ThreeRowNormalForm.secondPrivateComplement A B) : E)) := by
      ext x
      constructor
      · rintro ⟨s, rfl⟩
        exact ⟨e s, by cases s <;> rfl⟩
      · rintro ⟨t, rfl⟩
        exact ⟨e.symm t, by cases t <;> rfl⟩
    rw [hrange]
    exact span_submodule_basis_coe (ThreeRowNormalForm.secondPrivateComplement A B) zPrivateBasis
  have hAV : A ⊔ ThreeRowNormalForm.secondPrivateComplement A B = A ⊔ B := by
    calc
      A ⊔ ThreeRowNormalForm.secondPrivateComplement A B =
          (A ⊔ A ⊓ B) ⊔ ThreeRowNormalForm.secondPrivateComplement A B := by
            rw [show A ⊔ A ⊓ B = A from sup_of_le_left inf_le_left]
      _ = A ⊔ (A ⊓ B ⊔ ThreeRowNormalForm.secondPrivateComplement A B) := by
            rw [sup_assoc]
      _ = A ⊔ B := by
            rw [ThreeRowNormalForm.secondPrivateComplement_sup A B]
  let rawFamily :
      (Basis.ofVectorSpaceIndex K ↥(A ⊓ B) ⊕
        (Basis.ofVectorSpaceIndex K (productFstRange (ThreeRowNormalForm.mixedComplement A B C)) ⊕
          Basis.ofVectorSpaceIndex K
            (productPureLeftCoord (quotientByInfThirdPairCoordinates A B C)))) ⊕
        (Basis.ofVectorSpaceIndex K (productFstRange (ThreeRowNormalForm.mixedComplement A B C)) ⊕
          Basis.ofVectorSpaceIndex K
            (productPureRightCoord (quotientByInfThirdPairCoordinates A B C))) → E :=
    Sum.elim
      (fun y =>
        ((ThreeRowNormalForm.correctedFirstVariableFamily
          (A := A) (B := B) (C := C) hA hB hC hABC y : A) : E))
      (fun z => ((zNoise z : A) : E) +
        ((zPrivate z : ThreeRowNormalForm.secondPrivateComplement A B) : E))
  have hraw : Submodule.span K (Set.range rawFamily) = A ⊔ B := by
    have h :=
      submodulePairSum_rightNoise_span
        (A := A) (B := ThreeRowNormalForm.secondPrivateComplement A B)
        (ThreeRowNormalForm.correctedFirstVariableFamily
          (A := A) (B := B) (C := C) hA hB hC hABC)
        zPrivate zNoise
        (ThreeRowNormalForm.correctedFirstVariableFamily_span
          (A := A) (B := B) (C := C) hA hB hC hABC)
        hzSpan
    rw [hAV] at h
    simpa [rawFamily] using h
  let variableAssoc :=
    Equiv.sumAssoc
      (Basis.ofVectorSpaceIndex K ↥(A ⊓ B))
      (Basis.ofVectorSpaceIndex K (productFstRange (ThreeRowNormalForm.mixedComplement A B C)) ⊕
        Basis.ofVectorSpaceIndex K
          (productPureLeftCoord (quotientByInfThirdPairCoordinates A B C)))
      (Basis.ofVectorSpaceIndex K (productFstRange (ThreeRowNormalForm.mixedComplement A B C)) ⊕
        Basis.ofVectorSpaceIndex K
          (productPureRightCoord (quotientByInfThirdPairCoordinates A B C)))
  have hassoc :
      Submodule.span K (Set.range fun s => rawFamily (variableAssoc.symm s)) =
        A ⊔ B := by
    have hrange :
        Set.range (fun s => rawFamily (variableAssoc.symm s)) =
          Set.range rawFamily := by
      ext x
      constructor
      · rintro ⟨s, rfl⟩
        exact ⟨variableAssoc.symm s, rfl⟩
      · rintro ⟨s, rfl⟩
        exact ⟨variableAssoc s, by simp [variableAssoc]⟩
    rw [hrange]
    exact hraw
  have hfamily :
      ThreeRowNormalForm.correctedVariableFamily (A := A) (B := B) (C := C)
          hA hB hC hABC =
        fun s => rawFamily (variableAssoc.symm s) := by
    funext s
    cases hs : variableAssoc.symm s with
    | inl y =>
        simp [ThreeRowNormalForm.correctedVariableFamily, variableAssoc, hs, rawFamily]
    | inr z =>
        cases z with
        | inl i =>
            simp [ThreeRowNormalForm.correctedVariableFamily, variableAssoc, hs, rawFamily,
              zPrivate, zNoise, zPrivateBasis, ThreeRowNormalForm.secondRowBasis,
              quotientByInfA1SndSecondRowPaperBasis, quotientByInfA1SndSecondRowBasis,
              ThreeRowNormalForm.rowIndexEquiv]
        | inr i =>
            simp [ThreeRowNormalForm.correctedVariableFamily, variableAssoc, hs, rawFamily,
              zPrivate, zNoise, zPrivateBasis, ThreeRowNormalForm.secondRowBasis,
              quotientByInfA1SndSecondRowPaperBasis, quotientByInfA1SndSecondRowBasis,
              ThreeRowNormalForm.rowIndexEquiv]
  rw [hfamily]
  exact hassoc

/--
In the corrected Lemma 4.6 variables, the mixed third-row vector is literally
`y_head + z_head`.
-/
theorem ThreeRowNormalForm.thirdRowBasis_mixed_eq_correctedVariable_yMixed_add_zMixed
    {A B C : Submodule K E} (hA : A ≤ B ⊔ C) (hB : B ≤ A ⊔ C)
    (hC : C ≤ A ⊔ B) (hABC : A ⊓ B ⊓ C = ⊥)
    (i : Basis.ofVectorSpaceIndex K (productFstRange (ThreeRowNormalForm.mixedComplement A B C))) :
    ((ThreeRowNormalForm.thirdRowBasis (A := A) (B := B) (C := C) hC hABC
        (Sum.inl i) : C) : E) =
      ThreeRowNormalForm.correctedVariableFamily (A := A) (B := B) (C := C)
          hA hB hC hABC (Sum.inr (Sum.inl (Sum.inl i))) +
        ThreeRowNormalForm.correctedVariableFamily (A := A) (B := B) (C := C)
          hA hB hC hABC (Sum.inr (Sum.inr (Sum.inl i))) := by
  rw [ThreeRowNormalForm.thirdRowBasis_mixed_eq_corrected_yMixed_add_zMixed hA hB hC hABC i]
  rw [← ThreeRowNormalForm.firstRowBasis_mixed_eq_variable_yMixed hA hB i]
  rw [← ThreeRowNormalForm.secondRowBasis_mixed_eq_variable_zMixed hA hB i]
  simp [ThreeRowNormalForm.correctedVariableFamily, ThreeRowNormalForm.correctedFirstVariableFamily,
    ThreeRowNormalForm.firstRowBasis, ThreeRowNormalForm.secondRowBasis,
    quotientByInfA1FstFirstRowPaperBasis, quotientByInfA1FstFirstRowBasis,
    quotientByInfA1SndSecondRowPaperBasis, quotientByInfA1SndSecondRowBasis,
    ThreeRowNormalForm.rowIndexEquiv]
  abel

/--
In the corrected Lemma 4.6 variables, the pure-left third-row vector is
literally `y_tail`.
-/
theorem ThreeRowNormalForm.thirdRowBasis_pureLeft_eq_correctedVariable_yPure
    {A B C : Submodule K E} (hA : A ≤ B ⊔ C) (hB : B ≤ A ⊔ C)
    (hC : C ≤ A ⊔ B) (hABC : A ⊓ B ⊓ C = ⊥)
    (i : Basis.ofVectorSpaceIndex K
      (productPureLeftCoord (quotientByInfThirdPairCoordinates A B C))) :
    ((ThreeRowNormalForm.thirdRowBasis (A := A) (B := B) (C := C) hC hABC
        (Sum.inr (Sum.inl i)) : C) : E) =
      ThreeRowNormalForm.correctedVariableFamily (A := A) (B := B) (C := C)
        hA hB hC hABC (Sum.inr (Sum.inl (Sum.inr i))) := by
  rw [ThreeRowNormalForm.thirdRowBasis_pureLeft_eq_corrected_yPure hA hB hC hABC i]
  rw [← ThreeRowNormalForm.firstRowBasis_pureLeft_eq_variable_yPure hA hB i]
  simp [ThreeRowNormalForm.correctedVariableFamily, ThreeRowNormalForm.correctedFirstVariableFamily,
    ThreeRowNormalForm.firstRowBasis, quotientByInfA1FstFirstRowPaperBasis,
    quotientByInfA1FstFirstRowBasis, ThreeRowNormalForm.rowIndexEquiv]
  abel

/--
In the corrected Lemma 4.6 variables, the pure-right third-row vector is
literally `z_tail`.
-/
theorem ThreeRowNormalForm.thirdRowBasis_pureRight_eq_correctedVariable_zPure
    {A B C : Submodule K E} (hA : A ≤ B ⊔ C) (hB : B ≤ A ⊔ C)
    (hC : C ≤ A ⊔ B) (hABC : A ⊓ B ⊓ C = ⊥)
    (i : Basis.ofVectorSpaceIndex K
      (productPureRightCoord (quotientByInfThirdPairCoordinates A B C))) :
    ((ThreeRowNormalForm.thirdRowBasis (A := A) (B := B) (C := C) hC hABC
        (Sum.inr (Sum.inr i)) : C) : E) =
      ThreeRowNormalForm.correctedVariableFamily (A := A) (B := B) (C := C)
        hA hB hC hABC (Sum.inr (Sum.inr (Sum.inr i))) := by
  rw [ThreeRowNormalForm.thirdRowBasis_pureRight_eq_corrected_zPure hA hB hC hABC i]
  rw [← ThreeRowNormalForm.secondRowBasis_pureRight_eq_variable_zPure hA hB i]
  simp [ThreeRowNormalForm.correctedVariableFamily, ThreeRowNormalForm.secondRowBasis,
    quotientByInfA1SndSecondRowPaperBasis, quotientByInfA1SndSecondRowBasis,
    ThreeRowNormalForm.rowIndexEquiv]
  abel

/--
In the corrected Lemma 4.6 variables, the shared second-row vector is literally
the shared `w` variable (`ThreeRowNormalForm.correctedVariableFamily` at the shared index,
which unfolds through `ThreeRowNormalForm.correctedFirstVariableFamily` to
`ThreeRowNormalForm.sharedBasis`).
-/
theorem ThreeRowNormalForm.secondRowBasis_shared_eq_correctedVariable
    {A B C : Submodule K E} (hA : A ≤ B ⊔ C) (hB : B ≤ A ⊔ C)
    (hC : C ≤ A ⊔ B) (hABC : A ⊓ B ⊓ C = ⊥)
    (i : Basis.ofVectorSpaceIndex K ↥(A ⊓ B)) :
    ((ThreeRowNormalForm.secondRowBasis (A := A) (B := B) (C := C) hB
        (Sum.inl i) : ↥B) : E) =
      ThreeRowNormalForm.correctedVariableFamily (A := A) (B := B) (C := C)
        hA hB hC hABC (Sum.inl i) := by
  simp [ThreeRowNormalForm.correctedVariableFamily, ThreeRowNormalForm.correctedFirstVariableFamily,
    ThreeRowNormalForm.secondRowBasis, ThreeRowNormalForm.sharedBasis,
    quotientByInfA1SndSecondRowPaperBasis, quotientByInfA1SndSecondRowBasis,
    ThreeRowNormalForm.rowIndexEquiv]

/--
In the corrected Lemma 4.6 variables, the mixed second-row vector is literally
`z_head` (`ThreeRowNormalForm.correctedVariableFamily` at the second-row mixed index, which
is definitionally the mixed entry of `ThreeRowNormalForm.secondRowBasis`).
-/
theorem ThreeRowNormalForm.secondRowBasis_mixed_eq_correctedVariable_zMixed
    {A B C : Submodule K E} (hA : A ≤ B ⊔ C) (hB : B ≤ A ⊔ C)
    (hC : C ≤ A ⊔ B) (hABC : A ⊓ B ⊓ C = ⊥)
    (i : Basis.ofVectorSpaceIndex K (productFstRange (ThreeRowNormalForm.mixedComplement A B C))) :
    ((ThreeRowNormalForm.secondRowBasis (A := A) (B := B) (C := C) hB
        (Sum.inr (Sum.inl i)) : ↥B) : E) =
      ThreeRowNormalForm.correctedVariableFamily (A := A) (B := B) (C := C)
        hA hB hC hABC (Sum.inr (Sum.inr (Sum.inl i))) := by
  simp [ThreeRowNormalForm.correctedVariableFamily]

/--
In the corrected Lemma 4.6 variables, the pure-right second-row vector is
`z_tail` minus the pure-right shared correction (the corrected variable absorbs
that correction to keep the third row clean, so the second row carries `-corr`).
-/
theorem ThreeRowNormalForm.secondRowBasis_pureRight_eq_correctedVariable_sub_zPure
    {A B C : Submodule K E} (hA : A ≤ B ⊔ C) (hB : B ≤ A ⊔ C)
    (hC : C ≤ A ⊔ B) (hABC : A ⊓ B ⊓ C = ⊥)
    (i : Basis.ofVectorSpaceIndex K
      (productPureRightCoord (quotientByInfThirdPairCoordinates A B C))) :
    ((ThreeRowNormalForm.secondRowBasis (A := A) (B := B) (C := C) hB
        (Sum.inr (Sum.inr i)) : ↥B) : E) =
      ThreeRowNormalForm.correctedVariableFamily (A := A) (B := B) (C := C)
          hA hB hC hABC (Sum.inr (Sum.inr (Sum.inr i))) -
        ((ThreeRowNormalForm.thirdRowBasis_pureRightSharedCorrection
          hA hB hC hABC i : ↥(A ⊓ B)) : E) := by
  have h : ThreeRowNormalForm.correctedVariableFamily (A := A) (B := B) (C := C)
      hA hB hC hABC (Sum.inr (Sum.inr (Sum.inr i))) =
        ((ThreeRowNormalForm.thirdRowBasis_pureRightSharedCorrection
          hA hB hC hABC i : ↥(A ⊓ B)) : E) +
          ((ThreeRowNormalForm.secondRowBasis (A := A) (B := B) (C := C) hB
            (Sum.inr (Sum.inr i)) : ↥B) : E) := by
    simp [ThreeRowNormalForm.correctedVariableFamily]
  rw [h]; abel

/-- The first displayed Lemma 4.6 family spans the first rowspace. -/
theorem ThreeRowNormalForm.firstRowBasis_span {A B C : Submodule K E}
    (hA : A ≤ B ⊔ C) :
    Submodule.span K
        (Set.range fun s => ((ThreeRowNormalForm.firstRowBasis (A := A) (B := B) (C := C)
          hA s : ↥A) : E)) =
      A := by
  exact span_submodule_basis_coe A (ThreeRowNormalForm.firstRowBasis (A := A) (B := B)
    (C := C) hA)

/-- The first displayed Lemma 4.6 family is linearly independent in the ambient space. -/
theorem ThreeRowNormalForm.firstRowBasis_linearIndependent {A B C : Submodule K E}
    (hA : A ≤ B ⊔ C) :
    LinearIndependent K
        (fun s => ((ThreeRowNormalForm.firstRowBasis (A := A) (B := B) (C := C)
          hA s : ↥A) : E)) := by
  exact linearIndependent_submodule_basis_coe A (ThreeRowNormalForm.firstRowBasis (A := A)
    (B := B) (C := C) hA)

/-- The second displayed Lemma 4.6 family spans the second rowspace. -/
theorem ThreeRowNormalForm.secondRowBasis_span {A B C : Submodule K E}
    (hB : B ≤ A ⊔ C) :
    Submodule.span K
        (Set.range fun s => ((ThreeRowNormalForm.secondRowBasis (A := A) (B := B) (C := C)
          hB s : ↥B) : E)) =
      B := by
  exact span_submodule_basis_coe B (ThreeRowNormalForm.secondRowBasis (A := A) (B := B)
    (C := C) hB)

/-- The second displayed Lemma 4.6 family is linearly independent in the ambient space. -/
theorem ThreeRowNormalForm.secondRowBasis_linearIndependent {A B C : Submodule K E}
    (hB : B ≤ A ⊔ C) :
    LinearIndependent K
        (fun s => ((ThreeRowNormalForm.secondRowBasis (A := A) (B := B) (C := C)
          hB s : ↥B) : E)) := by
  exact linearIndependent_submodule_basis_coe B (ThreeRowNormalForm.secondRowBasis (A := A)
    (B := B) (C := C) hB)

/-- The third displayed Lemma 4.6 family spans the third rowspace. -/
theorem ThreeRowNormalForm.thirdRowBasis_span {A B C : Submodule K E}
    (hC : C ≤ A ⊔ B) (hABC : A ⊓ B ⊓ C = ⊥) :
    Submodule.span K
        (Set.range fun s => ((ThreeRowNormalForm.thirdRowBasis (A := A) (B := B) (C := C)
          hC hABC s : C) : E)) =
      C := by
  exact span_submodule_basis_coe C (ThreeRowNormalForm.thirdRowBasis (A := A) (B := B)
    (C := C) hC hABC)

/-- The third displayed Lemma 4.6 family is linearly independent in the ambient space. -/
theorem ThreeRowNormalForm.thirdRowBasis_linearIndependent {A B C : Submodule K E}
    (hC : C ≤ A ⊔ B) (hABC : A ⊓ B ⊓ C = ⊥) :
    LinearIndependent K
        (fun s => ((ThreeRowNormalForm.thirdRowBasis (A := A) (B := B) (C := C)
          hC hABC s : C) : E)) := by
  exact linearIndependent_submodule_basis_coe C (ThreeRowNormalForm.thirdRowBasis (A := A)
    (B := B) (C := C) hC hABC)

/-- The displayed `w,y,z` variable family from Lemma 4.6 spans `A ⊔ B`. -/
theorem ThreeRowNormalForm.variableBasis_span {A B C : Submodule K E}
    (hA : A ≤ B ⊔ C) (hB : B ≤ A ⊔ C) :
    Submodule.span K
        (Set.range fun s =>
          ((ThreeRowNormalForm.variableBasis (A := A) (B := B) (C := C) hA hB s :
            ↥(A ⊔ B)) : E)) =
      A ⊔ B := by
  exact span_submodule_basis_coe (A ⊔ B) (ThreeRowNormalForm.variableBasis (A := A)
    (B := B) (C := C) hA hB)

/-- The displayed `w,y,z` variable family from Lemma 4.6 is linearly independent in `E`. -/
theorem ThreeRowNormalForm.variableBasis_linearIndependent {A B C : Submodule K E}
    (hA : A ≤ B ⊔ C) (hB : B ≤ A ⊔ C) :
    LinearIndependent K
        (fun s =>
          ((ThreeRowNormalForm.variableBasis (A := A) (B := B) (C := C) hA hB s :
            ↥(A ⊔ B)) : E)) := by
  exact linearIndependent_submodule_basis_coe (A ⊔ B)
    (ThreeRowNormalForm.variableBasis (A := A) (B := B) (C := C) hA hB)

end Grassmann.Pseudorandom
