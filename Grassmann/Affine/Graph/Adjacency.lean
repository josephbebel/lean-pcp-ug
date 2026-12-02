import Mathlib.LinearAlgebra.Basis.VectorSpace
import Grassmann.Affine.Graph.Conductance
import Grassmann.Affine.Flat.QuotientCounts

/-!
# Grassmann adjacency and elementary degree counts

The Grassmann graph on `h`-dimensional subspaces (`LinFlat K V h`) of a finite-dimensional
vector space: two subspaces are adjacent when they meet in dimension `h - 1` (`Adjacent`). This
file proves that the graph is connected, by basis exchange (`walk_connected_adjacent`), and gives
the counting facts for its degree: a neighbour of `W` corresponds to a hyperplane `C` of `W`
together with an `h`-dimensional subspace through `C` other than `W`
(`neighborEquivPredCoreExtension`), and both factors are Gaussian binomials
(`card_pred_cores_below_eq_gaussianBinom`, `card_aboveExcept_pred_core`).
-/

namespace Grassmann.Affine

noncomputable section

namespace LinFlat

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

/--
The ordinary Grassmann adjacency relation on `h`-dimensional linear flats:
two vertices are adjacent when their intersection has dimension `h - 1`.
-/
def Adjacent {h : ℕ} (A B : LinFlat K V h) : Prop :=
  Module.finrank K ((A.carrier ⊓ B.carrier : Submodule K V)) = h - 1

omit [FiniteDimensional K V] in
theorem adjacent_comm {h : ℕ} (A B : LinFlat K V h) :
    Adjacent A B ↔ Adjacent B A := by
  unfold Adjacent
  rw [inf_comm]

/--
If two distinct `h`-flats both contain a common `(h-1)`-flat, then they are
adjacent.  This is the basic basis-exchange edge verification: replacing one
basis direction preserves a common hyperplane.
-/
theorem adjacent_of_common_pred_subflat_of_ne {h : ℕ}
    (A B : LinFlat K V h) (C : LinFlat K V (h - 1))
    (hCA : C.carrier ≤ A.carrier) (hCB : C.carrier ≤ B.carrier)
    (hne : A ≠ B) :
    Adjacent A B := by
  classical
  have hC_le_inf : C.carrier ≤ (A.carrier ⊓ B.carrier : Submodule K V) := le_inf hCA hCB
  have hge : h - 1 ≤ Module.finrank K ((A.carrier ⊓ B.carrier : Submodule K V)) := by
    simpa [C.finrank_eq] using Submodule.finrank_mono hC_le_inf
  have hle : Module.finrank K ((A.carrier ⊓ B.carrier : Submodule K V)) ≤ h := by
    simpa [A.finrank_eq] using
      Submodule.finrank_mono
        (show (A.carrier ⊓ B.carrier : Submodule K V) ≤ A.carrier from inf_le_left)
  have hlt : Module.finrank K ((A.carrier ⊓ B.carrier : Submodule K V)) < h := by
    refine lt_of_le_of_ne hle ?_
    intro hdim
    have hinf_eq_A : (A.carrier ⊓ B.carrier : Submodule K V) = A.carrier := by
      apply Submodule.eq_of_le_of_finrank_eq
        (show (A.carrier ⊓ B.carrier : Submodule K V) ≤ A.carrier from inf_le_left)
      simpa [A.finrank_eq] using hdim
    have hA_le_B : A.carrier ≤ B.carrier := by
      intro x hxA
      have hxinf : x ∈ A.carrier ⊓ B.carrier := by
        simpa [hinf_eq_A] using hxA
      exact hxinf.2
    have hcarrier : A.carrier = B.carrier := by
      apply Submodule.eq_of_le_of_finrank_eq hA_le_B
      rw [A.finrank_eq, B.finrank_eq]
    exact hne (LinFlat.ext hcarrier)
  unfold Adjacent
  omega

/--
Hyperplane extension inside a Grassmann vertex: if `I` is a proper subspace of
an `h`-flat `A`, then there is an `(h-1)`-flat `C` with `I ≤ C ≤ A`.

This is the constructive linear-algebra core behind basis exchange.  Applying
it to `I = A ∩ B` gives the common hyperplane of `A` used before replacing one
direction by a vector from `B`.
-/
theorem exists_pred_subflat_between {h : ℕ} (A : LinFlat K V h) {I : Submodule K V}
    (hIA : I ≤ A.carrier) (hIlt : Module.finrank K I < h) :
    ∃ C : LinFlat K V (h - 1), I ≤ C.carrier ∧ C.carrier ≤ A.carrier := by
  classical
  let IinA : Submodule K A.carrier := I.comap A.carrier.subtype
  have hIinA_fin : Module.finrank K IinA = Module.finrank K I := by
    exact (Submodule.comapSubtypeEquivOfLe (p := I) (q := A.carrier) hIA).finrank_eq
  have hIinA_lt : Module.finrank K IinA < Module.finrank K A.carrier := by
    simpa [hIinA_fin, A.finrank_eq] using hIlt
  have hIinA_ne_top : IinA ≠ ⊤ := by
    intro htop
    have hdim : Module.finrank K IinA = Module.finrank K A.carrier := by
      rw [htop, finrank_top]
    exact (ne_of_lt hIinA_lt) hdim
  have hIinA_lt_top : IinA < ⊤ := lt_top_iff_ne_top.2 hIinA_ne_top
  rcases Submodule.exists_le_ker_of_lt_top IinA hIinA_lt_top with ⟨f, hf_ne, hIf⟩
  rcases DFunLike.ne_iff.mp hf_ne with ⟨a, ha⟩
  have hsurj : Function.Surjective f := by
    intro y
    refine ⟨(y / f a) • a, ?_⟩
    have hscale : y / f a * f a = y := div_mul_cancel₀ y ha
    simp [map_smul, hscale]
  have hrange_top : LinearMap.range f = ⊤ :=
    LinearMap.range_eq_top.2 hsurj
  have hrange_fin : Module.finrank K (LinearMap.range f) = 1 := by
    rw [hrange_top, finrank_top, Module.finrank_self K]
  have hsum := LinearMap.finrank_range_add_finrank_ker f
  have hker_fin : Module.finrank K (LinearMap.ker f) = h - 1 := by
    rw [hrange_fin, A.finrank_eq] at hsum
    omega
  let Ccarrier : Submodule K V := (LinearMap.ker f).map A.carrier.subtype
  have hCfin : Module.finrank K Ccarrier = h - 1 := by
    rw [Submodule.finrank_map_subtype_eq, hker_fin]
  refine ⟨{ carrier := Ccarrier, finrank_eq := hCfin }, ?_, ?_⟩
  · intro x hxI
    change x ∈ Ccarrier
    refine ⟨⟨x, hIA hxI⟩, ?_, rfl⟩
    exact hIf hxI
  · intro x hxC
    change x ∈ Ccarrier at hxC
    rcases hxC with ⟨y, _hy, rfl⟩
    exact y.2

/--
One basis-exchange step.  If `A` and `B` are distinct `h`-flats, there is an
`h`-flat adjacent to `A` whose intersection with `B` has strictly larger
dimension than `A ∩ B`.

Iterating this theorem gives the usual connectedness of the Grassmann graph.
-/
theorem exists_adjacent_with_larger_target_intersection {h : ℕ}
    (A B : LinFlat K V h) (hne : A ≠ B) :
    ∃ A' : LinFlat K V h,
      Adjacent A A' ∧
        Module.finrank K ((A.carrier ⊓ B.carrier : Submodule K V)) <
          Module.finrank K ((A'.carrier ⊓ B.carrier : Submodule K V)) := by
  classical
  let I : Submodule K V := A.carrier ⊓ B.carrier
  have hIlt : Module.finrank K I < h := by
    have hle : Module.finrank K I ≤ h := by
      simpa [I, A.finrank_eq] using
        Submodule.finrank_mono
          (show (A.carrier ⊓ B.carrier : Submodule K V) ≤ A.carrier from inf_le_left)
    refine lt_of_le_of_ne hle ?_
    intro hdim
    have hI_eq_A : I = A.carrier := by
      apply Submodule.eq_of_le_of_finrank_eq
        (show I ≤ A.carrier from by
          intro x hx
          exact hx.1)
      simpa [I, A.finrank_eq] using hdim
    have hA_le_B : A.carrier ≤ B.carrier := by
      intro x hxA
      have hxI : x ∈ I := by
        simpa [hI_eq_A] using hxA
      exact hxI.2
    have hcarrier : A.carrier = B.carrier := by
      apply Submodule.eq_of_le_of_finrank_eq hA_le_B
      rw [A.finrank_eq, B.finrank_eq]
    exact hne (LinFlat.ext hcarrier)
  rcases exists_pred_subflat_between A
      (I := I)
      (show I ≤ A.carrier from by
        intro x hx
        exact hx.1)
      hIlt with
    ⟨C, hI_le_C, hC_le_A⟩
  have hB_not_le_A : ¬ B.carrier ≤ A.carrier := by
    intro hB_le_A
    have hcarrier : B.carrier = A.carrier := by
      apply Submodule.eq_of_le_of_finrank_eq hB_le_A
      rw [B.finrank_eq, A.finrank_eq]
    exact hne (LinFlat.ext hcarrier.symm)
  have hb_exists : ∃ b : V, b ∈ B.carrier ∧ b ∉ A.carrier := by
    by_contra hnone
    apply hB_not_le_A
    intro b hbB
    by_contra hbA
    exact hnone ⟨b, hbB, hbA⟩
  rcases hb_exists with ⟨b, hbB, hbA⟩
  have hb_not_C : b ∉ C.carrier := fun hbC => hbA (hC_le_A hbC)
  let A'carrier : Submodule K V := C.carrier ⊔ Submodule.span K ({b} : Set V)
  have hA'fin : Module.finrank K A'carrier = h := by
    rw [Submodule.finrank_sup_span_singleton hb_not_C, C.finrank_eq]
    omega
  let A' : LinFlat K V h := { carrier := A'carrier, finrank_eq := hA'fin }
  have hC_le_A' : C.carrier ≤ A'.carrier := by
    intro x hx
    exact (show C.carrier ≤ A'.carrier from le_sup_left) hx
  have hb_span_le_A' : Submodule.span K ({b} : Set V) ≤ A'.carrier := by
    intro x hx
    exact (show Submodule.span K ({b} : Set V) ≤ A'.carrier from le_sup_right) hx
  have hb_mem_A' : b ∈ A'.carrier := by
    exact hb_span_le_A' (Submodule.subset_span (Set.mem_singleton b))
  have hA'_ne_A : A' ≠ A := by
    intro hEq
    apply hbA
    have : b ∈ A'.carrier := hb_mem_A'
    simpa [hEq] using this
  have hadj : Adjacent A A' :=
    adjacent_of_common_pred_subflat_of_ne A A' C hC_le_A hC_le_A' (fun hAA' => hA'_ne_A hAA'.symm)
  have hb_not_I : b ∉ I := fun hbI => hbA hbI.1
  have hI_span_fin :
      Module.finrank K (I ⊔ Submodule.span K ({b} : Set V) : Submodule K V) =
        Module.finrank K I + 1 := by
    exact Submodule.finrank_sup_span_singleton hb_not_I
  have hI_span_le_inter :
      (I ⊔ Submodule.span K ({b} : Set V) : Submodule K V) ≤ A'.carrier ⊓ B.carrier := by
    apply sup_le
    · intro x hxI
      exact ⟨hC_le_A' (hI_le_C hxI), hxI.2⟩
    · intro x hxspan
      exact ⟨hb_span_le_A' hxspan,
        Submodule.span_le.mpr (by
          intro y hy
          rw [Set.mem_singleton_iff] at hy
          subst y
          exact hbB) hxspan⟩
  have hle_inter :
      Module.finrank K (I ⊔ Submodule.span K ({b} : Set V) : Submodule K V) ≤
        Module.finrank K ((A'.carrier ⊓ B.carrier : Submodule K V)) :=
    Submodule.finrank_mono hI_span_le_inter
  refine ⟨A', hadj, ?_⟩
  change Module.finrank K I < Module.finrank K ((A'.carrier ⊓ B.carrier : Submodule K V))
  omega

/--
The Grassmann graph on `h`-dimensional subspaces, with edges between subspaces meeting in
dimension `h - 1`, is connected: any two are joined by a walk. The proof iterates the
basis-exchange step `exists_adjacent_with_larger_target_intersection`.
-/
theorem walk_connected_adjacent {h : ℕ} (A B : LinFlat K V h) :
    FiniteGraph.Walk (fun X Y : LinFlat K V h => Adjacent X Y) A B := by
  classical
  let m (X : LinFlat K V h) : ℕ :=
    h - Module.finrank K ((X.carrier ⊓ B.carrier : Submodule K V))
  have haux : ∀ n : ℕ, ∀ X : LinFlat K V h, m X = n →
      FiniteGraph.Walk (fun X Y : LinFlat K V h => Adjacent X Y) X B := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
        intro X hmX
        by_cases hXB : X = B
        · subst B
          exact FiniteGraph.Walk.nil X
        · rcases exists_adjacent_with_larger_target_intersection X B hXB with
            ⟨X', hXX', hlarger⟩
          have hX_le :
              Module.finrank K ((X.carrier ⊓ B.carrier : Submodule K V)) ≤ h := by
            simpa [X.finrank_eq] using
              Submodule.finrank_mono
                (show (X.carrier ⊓ B.carrier : Submodule K V) ≤ X.carrier from inf_le_left)
          have hX'_le :
              Module.finrank K ((X'.carrier ⊓ B.carrier : Submodule K V)) ≤ h := by
            simpa [X'.finrank_eq] using
              Submodule.finrank_mono
                (show (X'.carrier ⊓ B.carrier : Submodule K V) ≤ X'.carrier from inf_le_left)
          have hm_lt : m X' < n := by
            rw [← hmX]
            unfold m
            omega
          exact FiniteGraph.Walk.cons hXX' (ih (m X') hm_lt X' rfl)
  exact haux (m A) A rfl

omit [FiniteDimensional K V] in
/-- Adjacent flats are distinct when `h > 0`. -/
theorem ne_of_adjacent {h : ℕ} (hh : 0 < h) {A B : LinFlat K V h}
    (hadj : Adjacent A B) :
    A ≠ B := by
  intro hAB
  subst B
  unfold Adjacent at hadj
  have hfin : Module.finrank K ((A.carrier ⊓ A.carrier : Submodule K V)) = h := by
    rw [inf_eq_left.mpr le_rfl, A.finrank_eq]
  rw [hfin] at hadj
  omega

/--
The intersection `A ⊓ B` of an adjacent pair, as an `(h-1)`-dimensional subspace.
-/
def infPredFlat {h : ℕ} (A B : LinFlat K V h) (hadj : Adjacent A B) :
    LinFlat K V (h - 1) where
  carrier := A.carrier ⊓ B.carrier
  finrank_eq := by
    simpa [Adjacent] using hadj

omit [FiniteDimensional K V] in
@[simp]
theorem infPredFlat_carrier {h : ℕ} (A B : LinFlat K V h) (hadj : Adjacent A B) :
    (infPredFlat A B hadj).carrier = A.carrier ⊓ B.carrier := rfl

omit [FiniteDimensional K V] in
theorem infPredFlat_le_left {h : ℕ} (A B : LinFlat K V h) (hadj : Adjacent A B) :
    (infPredFlat A B hadj).carrier ≤ A.carrier :=
  inf_le_left

omit [FiniteDimensional K V] in
theorem infPredFlat_le_right {h : ℕ} (A B : LinFlat K V h) (hadj : Adjacent A B) :
    (infPredFlat A B hadj).carrier ≤ B.carrier :=
  inf_le_right

/-- The intersection of an adjacent pair `A, B`, as an `(h-1)`-dimensional subspace of `A`. -/
def infPredBelowLeft {h : ℕ} (A B : LinFlat K V h) (hadj : Adjacent A B) :
    Below A (h - 1) :=
  ⟨infPredFlat A B hadj, infPredFlat_le_left A B hadj⟩

/-- The intersection of an adjacent pair `A, B`, as an `(h-1)`-dimensional subspace of `B`. -/
def infPredBelowRight {h : ℕ} (A B : LinFlat K V h) (hadj : Adjacent A B) :
    Below B (h - 1) :=
  ⟨infPredFlat A B hadj, infPredFlat_le_right A B hadj⟩

/--
The number of `h`-dimensional subspaces containing a fixed `t`-dimensional subspace `C` is the
Gaussian binomial counting `(h - t)`-dimensional subspaces of `V ⧸ C`.
-/
theorem card_above_core_eq_gaussianBinom_quotient [Fintype V] {t h : ℕ}
    (ht : t ≤ h) (C : LinFlat K V t) :
    Fintype.card (Above C h) =
      gaussianBinom K (V ⧸ C.carrier) (h - t) :=
  card_above_eq_gaussianBinom_quotient ht C

/--
The `h`-dimensional subspaces containing `C` other than a fixed one `W`. For a hyperplane `C` of
`W` these are the neighbours of `W` through `C`; their number is the second factor
`binom(n-h+1, 1)_q - 1` of the Grassmann degree formula.
-/
def AboveExcept {t h : ℕ} (C : LinFlat K V t) (W : Above C h) : Type _ :=
  {H : Above C h // H ≠ W}

instance instFintypeAboveExcept [Fintype V] {t h : ℕ}
    (C : LinFlat K V t) (W : Above C h) :
    Fintype (AboveExcept C W) := by
  classical
  unfold AboveExcept
  infer_instance

/-- The neighbours of `W` in the Grassmann graph. -/
def Neighbor {h : ℕ} (W : LinFlat K V h) : Type _ :=
  {H : LinFlat K V h // Adjacent W H}

instance instFintypeNeighbor [Fintype V] {h : ℕ} (W : LinFlat K V h) :
    Fintype (Neighbor W) := by
  classical
  unfold Neighbor
  infer_instance

/--
Pairs `(C, H)` with `C` an `(h-1)`-dimensional subspace of `W` and `H ≠ W` an `h`-dimensional
subspace containing `C`. They count the neighbours of `W` (`neighborEquivPredCoreExtension`).

This is a subtype of pairs rather than a dependent `Sigma` type, which makes the counting
equivalence easier to use.
-/
def PredCoreExtension {h : ℕ} (W : LinFlat K V h) : Type _ :=
  {P : LinFlat K V (h - 1) × LinFlat K V h //
    P.1.carrier ≤ W.carrier ∧ P.1.carrier ≤ P.2.carrier ∧ P.2 ≠ W}

instance instFintypePredCoreExtension [Fintype V] {h : ℕ} (W : LinFlat K V h) :
    Fintype (PredCoreExtension W) := by
  classical
  unfold PredCoreExtension
  infer_instance

/--
For `0 < h`, the neighbours of `W` are in bijection with the pairs `(C, H)` of
`PredCoreExtension W`: a neighbour `H` is sent to `(W ⊓ H, H)`.
-/
def neighborEquivPredCoreExtension {h : ℕ} (hh : 0 < h) (W : LinFlat K V h) :
    Neighbor W ≃ PredCoreExtension W where
  toFun N :=
    ⟨(infPredFlat W N.1 N.2, N.1),
      infPredFlat_le_left W N.1 N.2,
      infPredFlat_le_right W N.1 N.2,
      (ne_of_adjacent hh N.2).symm⟩
  invFun P :=
    ⟨P.1.2,
      adjacent_of_common_pred_subflat_of_ne W P.1.2 P.1.1 P.2.1 P.2.2.1
        (fun hEq => P.2.2.2 hEq.symm)⟩
  left_inv N := by
    apply Subtype.ext
    rfl
  right_inv P := by
    rcases P with ⟨⟨C, H⟩, hC_le_W, hC_le_H, hH_ne_W⟩
    let hadj : Adjacent W H :=
      adjacent_of_common_pred_subflat_of_ne W H C hC_le_W hC_le_H
        (fun hEq => hH_ne_W hEq.symm)
    have hC_eq :
        infPredFlat W H hadj = C := by
      apply LinFlat.ext
      have hC_le_inf : C.carrier ≤ (W.carrier ⊓ H.carrier : Submodule K V) :=
        le_inf hC_le_W hC_le_H
      have hcarrier :
          C.carrier = (infPredFlat W H hadj).carrier := by
        apply Submodule.eq_of_le_of_finrank_eq hC_le_inf
        rw [C.finrank_eq]
        exact (infPredFlat W H hadj).finrank_eq.symm
      exact hcarrier.symm
    apply Subtype.ext
    apply Prod.ext
    · exact hC_eq
    · rfl

theorem card_neighbor_eq_predCoreExtension [Fintype V] {h : ℕ}
    (hh : 0 < h) (W : LinFlat K V h) :
    Fintype.card (Neighbor W) = Fintype.card (PredCoreExtension W) :=
  Fintype.card_congr (neighborEquivPredCoreExtension hh W)

omit [FiniteDimensional K V] in
theorem card_aboveExcept_eq_card_above_sub_one [Fintype V] {t h : ℕ}
    (C : LinFlat K V t) (W : Above C h) :
    Fintype.card (AboveExcept C W) = Fintype.card (Above C h) - 1 := by
  classical
  unfold AboveExcept
  exact Set.card_ne_eq (α := Above C h) W

theorem card_aboveExcept_eq_gaussianBinom_quotient_sub_one [Fintype V] {t h : ℕ}
    (ht : t ≤ h) (C : LinFlat K V t) (W : Above C h) :
    Fintype.card (AboveExcept C W) =
      gaussianBinom K (V ⧸ C.carrier) (h - t) - 1 := by
  rw [card_aboveExcept_eq_card_above_sub_one, card_above_core_eq_gaussianBinom_quotient ht]

/--
The number of `h`-dimensional subspaces other than `W` through an `(h-1)`-dimensional
subspace `C ≤ W`, as a Gaussian binomial of `V ⧸ C` minus one.
-/
theorem card_aboveExcept_pred_core [Fintype V] {h : ℕ}
    (C : LinFlat K V (h - 1)) (W : Above C h) :
    Fintype.card (AboveExcept C W) =
      gaussianBinom K (V ⧸ C.carrier) (h - (h - 1)) - 1 := by
  exact card_aboveExcept_eq_gaussianBinom_quotient_sub_one (Nat.sub_le h 1) C W

omit [FiniteDimensional K V] in
/-- The first factor of the Grassmann degree: the number of `(h-1)`-dimensional subspaces of a
fixed `h`-dimensional subspace `W`. -/
theorem card_pred_cores_below_eq_gaussianBinom [Fintype V] {h : ℕ}
    (W : LinFlat K V h) :
    Fintype.card (Below W (h - 1)) =
      gaussianBinom K W.carrier (h - 1) := by
  classical
  calc
    Fintype.card (Below W (h - 1)) =
        Fintype.card (LinFlat K W.carrier (h - 1)) :=
      Fintype.card_congr (belowEquivSubspace W)
    _ = gaussianBinom K W.carrier (h - 1) := rfl

end LinFlat

end

end Grassmann.Affine
