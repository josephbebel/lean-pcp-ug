import Grassmann.BilinearForms.Fiber.Cylinder.CylinderEnergyComparison

/-! Six-subspace anchors and the geometry of the associated quotient cuts. -/

noncomputable section

namespace Grassmann.BilinearForms.Anchors

open Grassmann.BilinearForms Boolean
open Grassmann.BilinearForms.Cylinders Boolean
open Classical
open scoped BigOperators

/-- The six original subspaces defining a proper-cut anchor. -/
structure ProperCutAnchor (n : ℕ) where
  singletonP : Submodule F2 (BinaryVector n)
  singletonQ : Submodule F2 (BinaryVector n)
  singletonR : Submodule F2 (BinaryVector n)
  bilinearPQ : Submodule F2 (MatrixSpace n n)
  bilinearPR : Submodule F2 (MatrixSpace n n)
  bilinearQR : Submodule F2 (MatrixSpace n n)

def ProperCutAnchor.complexity {n : ℕ} (D : ProperCutAnchor n) : ℕ :=
  Module.finrank F2 D.singletonP + Module.finrank F2 D.singletonQ +
    Module.finrank F2 D.singletonR + Module.finrank F2 D.bilinearPQ +
    Module.finrank F2 D.bilinearPR + Module.finrank F2 D.bilinearQR

/-- The literal extension `A_P tensor Q tensor R`. -/
def singletonExtensionP {n : ℕ} (A : Submodule F2 (BinaryVector n)) :
    (Fin n → Fin n → A) →ₗ[F2] TensorSpace n n n where
  toFun f i j k := (f j k).1 i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def singletonExtensionQ {n : ℕ} (A : Submodule F2 (BinaryVector n)) :
    (Fin n → Fin n → A) →ₗ[F2] TensorSpace n n n where
  toFun f i j k := (f i k).1 j
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def singletonExtensionR {n : ℕ} (A : Submodule F2 (BinaryVector n)) :
    (Fin n → Fin n → A) →ₗ[F2] TensorSpace n n n where
  toFun f i j k := (f i j).1 k
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The literal extension `B_PQ tensor R`. -/
def bilinearExtensionPQ {n : ℕ} (B : Submodule F2 (MatrixSpace n n)) :
    (Fin n → B) →ₗ[F2] TensorSpace n n n where
  toFun f i j k := (f k).1 i j
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def bilinearExtensionPR {n : ℕ} (B : Submodule F2 (MatrixSpace n n)) :
    (Fin n → B) →ₗ[F2] TensorSpace n n n where
  toFun f i j k := (f j).1 i k
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def bilinearExtensionQR {n : ℕ} (B : Submodule F2 (MatrixSpace n n)) :
    (Fin n → B) →ₗ[F2] TensorSpace n n n where
  toFun f i j k := (f i).1 j k
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def ProperCutAnchor.frequencySpace {n : ℕ} (D : ProperCutAnchor n) :
    Submodule F2 (TensorSpace n n n) :=
  LinearMap.range (singletonExtensionP D.singletonP) ⊔
    LinearMap.range (singletonExtensionQ D.singletonQ) ⊔
    LinearMap.range (singletonExtensionR D.singletonR) ⊔
    LinearMap.range (bilinearExtensionPQ D.bilinearPQ) ⊔
    LinearMap.range (bilinearExtensionPR D.bilinearPR) ⊔
    LinearMap.range (bilinearExtensionQR D.bilinearQR)

/-- The literal frequency carrier `A0 + D + Lambda_1^0`, including zero rank. -/
def ProperCutAnchor.rankOneNeighborhood {n : ℕ} (D : ProperCutAnchor n)
    (A0 : TensorSpace n n n) : Finset (TensorSpace n n n) :=
  Finset.univ.filter (fun A => ∃ d ∈ D.frequencySpace,
    IsPartitionRankAtMostOne (A - A0 - d))

/-- A subspace contains at most its dimension many standard basis vectors. -/
theorem card_basis_mem_submodule_le_finrank {n : ℕ}
    (A : Submodule F2 (BinaryVector n)) :
    (Finset.univ.filter (fun i : Fin n => Pi.single i 1 ∈ A)).card ≤
      Module.finrank F2 A := by
  let I := {i : Fin n // Pi.single i (1 : F2) ∈ A}
  let v : I → A := fun i => ⟨Pi.single i.1 1, i.2⟩
  have hli : LinearIndependent F2 v := by
    apply LinearIndependent.of_comp A.subtype
    exact (Pi.linearIndependent_single_one (Fin n) F2).comp
      (fun i : I => i.1) Subtype.val_injective
  have hcard := hli.fintype_card_le_finrank
  rw [Fintype.card_subtype] at hcard
  exact hcard

/-- The exceptional indices in Theorem 6.1 are at most the stated complexity. -/
theorem ProperCutAnchor.card_exceptional_le {n : ℕ} (D : ProperCutAnchor n) :
    (Finset.univ.filter (fun i : Fin n =>
      Pi.single i 1 ∈ D.singletonP ∨ Pi.single i 1 ∈ D.singletonQ)).card ≤
        D.complexity := by
  rw [Finset.filter_or]
  have hcard := Finset.card_union_le
    (Finset.univ.filter (fun i : Fin n => Pi.single i 1 ∈ D.singletonP))
    (Finset.univ.filter (fun i : Fin n => Pi.single i 1 ∈ D.singletonQ))
  have hP := card_basis_mem_submodule_le_finrank D.singletonP
  have hQ := card_basis_mem_submodule_le_finrank D.singletonQ
  unfold ProperCutAnchor.complexity
  omega

/-- Coordinate form of the actual quotient map by a singleton anchor. -/
def quotientCoordinates {n : ℕ} (A : Submodule F2 (BinaryVector n)) :
    BinaryVector n →ₗ[F2]
      BinaryVector (Module.finrank F2 (BinaryVector n ⧸ A)) :=
  (Module.finBasis F2 (BinaryVector n ⧸ A)).equivFun.toLinearMap.comp A.mkQ

theorem quotientCoordinates_surjective {n : ℕ}
    (A : Submodule F2 (BinaryVector n)) : Function.Surjective (quotientCoordinates A) :=
  (Module.finBasis F2 (BinaryVector n ⧸ A)).equivFun.surjective.comp A.mkQ_surjective

theorem quotientCoordinates_eq_zero_iff {n : ℕ}
    (A : Submodule F2 (BinaryVector n)) (v : BinaryVector n) :
    quotientCoordinates A v = 0 ↔ v ∈ A := by
  simp [quotientCoordinates]

/-- Every quotient factor retains at least `n-r` dimensions. -/
theorem quotient_finrank_ge {n r : ℕ} (A : Submodule F2 (BinaryVector n))
    (hA : Module.finrank F2 A ≤ r) :
    n - r ≤ Module.finrank F2 (BinaryVector n ⧸ A) := by
  have h := A.finrank_quotient_add_finrank
  simp only [Module.finrank_pi, Fintype.card_fin] at h
  omega

/-- Apply three linear factor maps to the actual coordinate tensor. -/
def tensorFactorMap {p q r p' q' r' : ℕ}
    (F : BinaryVector p →ₗ[F2] BinaryVector p')
    (G : BinaryVector q →ₗ[F2] BinaryVector q')
    (H : BinaryVector r →ₗ[F2] BinaryVector r') :
    TensorSpace p q r →ₗ[F2] TensorSpace p' q' r' where
  toFun A a b := H (fun k => G (fun j => F (fun i => A i j k) a) b)
  map_add' A B := by
    ext a b c
    simp only [Pi.add_apply, ← Pi.add_def, map_add]
  map_smul' s A := by
    ext a b c
    simp only [Pi.smul_apply, ← Pi.smul_def, map_smul]
    rfl

theorem tensorFactorMap_tensorOfU {p q r p' q' r' : ℕ}
    (F : BinaryVector p →ₗ[F2] BinaryVector p')
    (G : BinaryVector q →ₗ[F2] BinaryVector q')
    (H : BinaryVector r →ₗ[F2] BinaryVector r')
    (u : BinaryVector p) (M : MatrixSpace q r) :
    tensorFactorMap F G H (tensorOfU u M) =
      tensorOfU (F u) (fun b => H (fun k => G (fun j => M j k) b)) := by
  ext a b c
  change H (fun k => G (fun j => F (fun i => u i * M j k) a) b) c = _
  have hF (j : Fin q) (k : Fin r) :
      F (fun i => u i * M j k) = M j k • F u := by
    rw [show (fun i => u i * M j k) = M j k • u by ext i; simp [mul_comm]]
    exact F.map_smul _ _
  simp_rw [hF, Pi.smul_apply, smul_eq_mul, mul_comm (M _ _) (F u a)]
  change H (fun k => G ((F u a) • (fun j => M j k)) b) c = _
  simp only [map_smul, Pi.smul_apply, smul_eq_mul]
  change H ((F u a) • (fun k => G (fun j => M j k) b)) c = _
  simp [tensorOfU]

theorem tensorFactorMap_tensorOfV {p q r p' q' r' : ℕ}
    (F : BinaryVector p →ₗ[F2] BinaryVector p')
    (G : BinaryVector q →ₗ[F2] BinaryVector q')
    (H : BinaryVector r →ₗ[F2] BinaryVector r')
    (v : BinaryVector q) (M : MatrixSpace p r) :
    tensorFactorMap F G H (tensorOfV v M) =
      tensorOfV (G v) (fun a => H (fun k => F (fun i => M i k) a)) := by
  ext a b c
  change H (fun k => G (fun j => F ((v j) • (fun i => M i k)) a) b) c = _
  simp only [map_smul, Pi.smul_apply, smul_eq_mul]
  have hG (k : Fin r) :
      G (fun j => v j * F (fun i => M i k) a) =
        F (fun i => M i k) a • G v := by
    rw [show (fun j => v j * F (fun i => M i k) a) =
      F (fun i => M i k) a • v by ext j; simp [mul_comm]]
    exact G.map_smul _ _
  simp_rw [hG, Pi.smul_apply, smul_eq_mul, mul_comm _ (G v b)]
  change H ((G v b) • (fun k => F (fun i => M i k) a)) c = _
  simp [tensorOfV]

theorem tensorFactorMap_tensorOfW {p q r p' q' r' : ℕ}
    (F : BinaryVector p →ₗ[F2] BinaryVector p')
    (G : BinaryVector q →ₗ[F2] BinaryVector q')
    (H : BinaryVector r →ₗ[F2] BinaryVector r')
    (w : BinaryVector r) (M : MatrixSpace p q) :
    tensorFactorMap F G H (tensorOfW w M) =
      tensorOfW (H w) (fun a b => G (fun j => F (fun i => M i j) a) b) := by
  ext a b c
  change H (fun k => G (fun j => F ((w k) • (fun i => M i j)) a) b) c = _
  simp only [map_smul, Pi.smul_apply, smul_eq_mul]
  change H (fun k => G ((w k) • (fun j => F (fun i => M i j) a)) b) c = _
  simp only [map_smul, Pi.smul_apply, smul_eq_mul]
  rw [show (fun k => w k * G (fun j => F (fun i => M i j) a) b) =
    G (fun j => F (fun i => M i j) a) b • w by ext k; simp [mul_comm]]
  simp [tensorOfW, mul_comm]

/-- The quotient map preserves each genuine proper-cut factorization,
including tensors whose surviving factor becomes zero. -/
theorem tensorFactorMap_preserves_partitionRankOne {p q r p' q' r' : ℕ}
    (F : BinaryVector p →ₗ[F2] BinaryVector p')
    (G : BinaryVector q →ₗ[F2] BinaryVector q')
    (H : BinaryVector r →ₗ[F2] BinaryVector r')
    {A : TensorSpace p q r} (hA : IsPartitionRankAtMostOne A) :
    IsPartitionRankAtMostOne (tensorFactorMap F G H A) := by
  rcases hA with ⟨u, M, rfl⟩ | ⟨v, M, rfl⟩ | ⟨w, M, rfl⟩
  · exact Or.inl ⟨_, _, tensorFactorMap_tensorOfU F G H u M⟩
  · exact Or.inr (Or.inl ⟨_, _, tensorFactorMap_tensorOfV F G H v M⟩)
  · exact Or.inr (Or.inr ⟨_, _, tensorFactorMap_tensorOfW F G H w M⟩)

def ProperCutAnchor.quotientMap {n : ℕ} (D : ProperCutAnchor n) :
    TensorSpace n n n →ₗ[F2]
      TensorSpace (Module.finrank F2 (BinaryVector n ⧸ D.singletonP))
        (Module.finrank F2 (BinaryVector n ⧸ D.singletonQ))
        (Module.finrank F2 (BinaryVector n ⧸ D.singletonR)) :=
  tensorFactorMap (quotientCoordinates D.singletonP)
    (quotientCoordinates D.singletonQ) (quotientCoordinates D.singletonR)

/-- The three singleton-generated summands vanish under the genuine quotient. -/
theorem ProperCutAnchor.quotientMap_singletons_zero {n : ℕ} (D : ProperCutAnchor n) :
    D.quotientMap.comp (singletonExtensionP D.singletonP) = 0 ∧
      D.quotientMap.comp (singletonExtensionQ D.singletonQ) = 0 ∧
      D.quotientMap.comp (singletonExtensionR D.singletonR) = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · apply LinearMap.ext
    intro f
    funext a b c
    change quotientCoordinates D.singletonR (fun k =>
      quotientCoordinates D.singletonQ (fun j =>
        quotientCoordinates D.singletonP (f j k).1 a) b) c = 0
    simp_rw [(quotientCoordinates_eq_zero_iff _ _).2 (f _ _).2]
    change quotientCoordinates D.singletonR
      (fun _ => quotientCoordinates D.singletonQ 0 b) c = 0
    rw [map_zero]
    change quotientCoordinates D.singletonR 0 c = 0
    simp
  · have hexpand (f : Fin n → Fin n → D.singletonQ) :
        singletonExtensionQ D.singletonQ f =
          ∑ i : Fin n, ∑ k : Fin n,
            tensorOfV (f i k).1 (Matrix.single i k 1) := by
      ext a b c
      simp [singletonExtensionQ, tensorOfV, Matrix.single_apply, ite_and]
    apply LinearMap.ext
    intro f
    funext a b c
    change D.quotientMap (singletonExtensionQ D.singletonQ f) a b c = 0
    rw [hexpand]
    simp only [map_sum, ProperCutAnchor.quotientMap]
    simp_rw [tensorFactorMap_tensorOfV,
      (quotientCoordinates_eq_zero_iff _ _).2 (f _ _).2]
    simp [tensorOfV]
  · have hexpand (f : Fin n → Fin n → D.singletonR) :
        singletonExtensionR D.singletonR f =
          ∑ i : Fin n, ∑ j : Fin n,
            tensorOfW (f i j).1 (Matrix.single i j 1) := by
      ext a b c
      simp [singletonExtensionR, tensorOfW, Matrix.single_apply, ite_and]
    apply LinearMap.ext
    intro f
    funext a b c
    change D.quotientMap (singletonExtensionR D.singletonR f) a b c = 0
    rw [hexpand]
    simp only [map_sum, ProperCutAnchor.quotientMap]
    simp_rw [tensorFactorMap_tensorOfW,
      (quotientCoordinates_eq_zero_iff _ _).2 (f _ _).2]
    simp [tensorOfW]

/-- Equation (6.2): only bilinear anchor dimensions contribute after quotienting. -/
theorem ProperCutAnchor.finrank_quotient_image_le {n : ℕ} (D : ProperCutAnchor n) :
    Module.finrank F2 (D.frequencySpace.map D.quotientMap) ≤ D.complexity * n := by
  obtain ⟨hP, hQ, hR⟩ := D.quotientMap_singletons_zero
  have himage : D.frequencySpace.map D.quotientMap =
      LinearMap.range (D.quotientMap.comp (bilinearExtensionPQ D.bilinearPQ)) ⊔
        LinearMap.range (D.quotientMap.comp (bilinearExtensionPR D.bilinearPR)) ⊔
        LinearMap.range (D.quotientMap.comp (bilinearExtensionQR D.bilinearQR)) := by
    simp only [ProperCutAnchor.frequencySpace, Submodule.map_sup, ← LinearMap.range_comp,
      hP, hQ, hR, LinearMap.range_zero, bot_sup_eq]
  rw [himage]
  have hPQ := (D.quotientMap.comp (bilinearExtensionPQ D.bilinearPQ)).finrank_range_le
  have hPR := (D.quotientMap.comp (bilinearExtensionPR D.bilinearPR)).finrank_range_le
  have hQR := (D.quotientMap.comp (bilinearExtensionQR D.bilinearQR)).finrank_range_le
  simp only [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul] at hPQ hPR hQR
  have hsum := Submodule.finrank_add_le_finrank_add_finrank
    (LinearMap.range (D.quotientMap.comp (bilinearExtensionPQ D.bilinearPQ)) ⊔
      LinearMap.range (D.quotientMap.comp (bilinearExtensionPR D.bilinearPR)))
    (LinearMap.range (D.quotientMap.comp (bilinearExtensionQR D.bilinearQR)))
  have hpair := Submodule.finrank_add_le_finrank_add_finrank
    (LinearMap.range (D.quotientMap.comp (bilinearExtensionPQ D.bilinearPQ)))
    (LinearMap.range (D.quotientMap.comp (bilinearExtensionPR D.bilinearPR)))
  unfold ProperCutAnchor.complexity
  nlinarith

end Grassmann.BilinearForms.Anchors
