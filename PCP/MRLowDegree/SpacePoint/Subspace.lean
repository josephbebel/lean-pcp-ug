import Mathlib.LinearAlgebra.Span.Defs
import PCP.MRLowDegree.ManifoldLDT.Nonzero

/-!
# Subspace-indexed SpacePoint oracle

Moshkovitz–Raz, "Sub-Constant Error Low Degree Test of Almost Linear Size", and Appendix B of
Moshkovitz–Raz, "Two Query PCP with Sub-Constant Error", state the SpacePoint/Theorem 21
low-degree tester for a deterministic oracle indexed by the span of the sampled three vectors,
rather than by their coordinate representation.  The span is three-dimensional when the three
vectors are independent; the index type also includes dependent triples of smaller span
dimension.

The subspace itself is a `Submodule F (F^m)`.  Local degree is stated semantically: in every
sampled coordinate representation of the subspace, the oracle's point-value function is
represented by some trivariate polynomial of total degree at most `d0`.
-/

namespace PCP.MRLowDegree
section
open PCP.MRLowDegree.ReedMuller

noncomputable section

variable {K F : Type*} [Field K] [Field F] [Algebra K F]
variable {m d0 : ℕ}

/-- The point in `F^m` with coordinates `a₀ z + a₁ y₁ + a₂ y₂`. -/
def spacePointLinearCombination
    (z : ManifoldAmbient F m) (y₁ y₂ : ManifoldDirection K m)
    (a : Fin 3 → F) : ManifoldAmbient F m :=
  a 0 • z + a 1 • embeddedDirection (F := F) y₁ +
    a 2 • embeddedDirection (F := F) y₂

/-- The three vectors generating a SpacePoint sample, as a finite family. -/
def spacePointGenerator
    (z : ManifoldAmbient F m) (y₁ y₂ : ManifoldDirection K m) :
    Fin 3 → ManifoldAmbient F m := fun i =>
  if i = 0 then z
  else if i = 1 then embeddedDirection (F := F) y₁
  else embeddedDirection (F := F) y₂

/-- The paper's non-degeneracy condition for a SpacePoint sample. -/
def spacePointIndependent
    (z : ManifoldAmbient F m) (y₁ y₂ : ManifoldDirection K m) : Prop :=
  LinearIndependent F (spacePointGenerator (K := K) (F := F) z y₁ y₂)

/-- The sample vectors `z, y₁, y₂` are linearly dependent; on such samples the SpacePoint
tester accepts automatically. -/
def spacePointDependent
    (z : ManifoldAmbient F m) (y₁ y₂ : ManifoldDirection K m) : Prop :=
  ¬ spacePointIndependent (K := K) (F := F) z y₁ y₂

/-- The linear subspace spanned by the SpacePoint sample directions. -/
def spacePointSpanOfVectors
    (z : ManifoldAmbient F m) (y₁ y₂ : ManifoldDirection K m) :
    Submodule F (ManifoldAmbient F m) :=
  Submodule.span F
    ({z, embeddedDirection (F := F) y₁,
        embeddedDirection (F := F) y₂} : Set (ManifoldAmbient F m))

/-- Coordinate combinations lie in the span of their three generators. -/
theorem spacePointLinearCombination_mem_span
    (z : ManifoldAmbient F m) (y₁ y₂ : ManifoldDirection K m)
    (a : Fin 3 → F) :
    spacePointLinearCombination (K := K) (F := F) z y₁ y₂ a ∈
      spacePointSpanOfVectors (K := K) (F := F) z y₁ y₂ := by
  classical
  unfold spacePointLinearCombination spacePointSpanOfVectors
  refine Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_
  · exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
  · exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
  · exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))

/-- Coordinate combinations lie in any subspace identified with their span. -/
theorem spacePointLinearCombination_mem_of_eq
    {S : Submodule F (ManifoldAmbient F m)}
    {z : ManifoldAmbient F m} {y₁ y₂ : ManifoldDirection K m}
    (hS : S = spacePointSpanOfVectors (K := K) (F := F) z y₁ y₂)
    (a : Fin 3 → F) :
    spacePointLinearCombination (K := K) (F := F) z y₁ y₂ a ∈ S := by
  rw [hS]
  exact spacePointLinearCombination_mem_span (K := K) (F := F) z y₁ y₂ a

/--
SpacePoint subspaces: linear subspaces of `F^m` spanned by one vector of `F^m` and two
subfield directions.
-/
abbrev SpacePointSubspace (K F : Type*) [Field K] [Field F] [Algebra K F]
    (m : ℕ) :=
  {S : Submodule F (ManifoldAmbient F m) //
    ∃ z : ManifoldAmbient F m, ∃ y₁ y₂ : ManifoldDirection K m,
      S = spacePointSpanOfVectors (K := K) (F := F) z y₁ y₂}

/--
Semantic degree bound for a subspace-indexed SpacePoint oracle value function.

For each sampled representation of the same subspace, there is a trivariate
degree-`≤ d0` polynomial whose coordinate evaluation agrees with the
subspace-indexed point-value function.
-/
def SpacePointLocalDegreeLE
    (S : SpacePointSubspace K F m) (value : S.1 → F) (d0 : ℕ) : Prop :=
  ∀ (z : ManifoldAmbient F m) (y₁ y₂ : ManifoldDirection K m),
    ∀ hS : S.1 = spacePointSpanOfVectors (K := K) (F := F) z y₁ y₂,
      ∃ P : MvPolynomial (Fin 3) F,
        P.totalDegree ≤ d0 ∧
          ∀ a : Fin 3 → F,
            value ⟨spacePointLinearCombination (K := K) (F := F) z y₁ y₂ a,
              spacePointLinearCombination_mem_of_eq (K := K) (F := F)
                (S := S.1) (z := z) (y₁ := y₁) (y₂ := y₂) hS a⟩ =
              MvPolynomial.eval a P

/-- A deterministic SpacePoint oracle: a point-value function on each SpacePoint subspace,
indexed by the subspace itself, of local degree at most `d0`. -/
structure DeterministicSpacePointOracle
    (K F : Type*) [Field K] [Field F] [Algebra K F] (m d0 : ℕ) where
  value : ∀ S : SpacePointSubspace K F m, S.1 → F
  degree_le : ∀ S : SpacePointSubspace K F m,
    SpacePointLocalDegreeLE (K := K) (F := F) (m := m) S (value S) d0

/-- The SpacePoint span associated to a full manifold-LDT sample. -/
def spacePointSpan (R : ManifoldLDTSample K F m) :
    Submodule F (ManifoldAmbient F m) :=
  spacePointSpanOfVectors (K := K) (F := F) R.2.z R.2.y₁ R.2.y₂

/-- The SpacePoint span associated to a manifold view. -/
def spacePointSpanOfView (view : ManifoldLDTView K F m) :
    Submodule F (ManifoldAmbient F m) :=
  spacePointSpanOfVectors (K := K) (F := F) view.1 view.2.1 view.2.2

/-- The SpacePoint subspace associated to a manifold view. -/
def spacePointSubspaceOfView (view : ManifoldLDTView K F m) :
    SpacePointSubspace K F m :=
  ⟨spacePointSpanOfView (K := K) (F := F) view,
    ⟨view.1, view.2.1, view.2.2, rfl⟩⟩

/-- The SpacePoint subspace associated to a full manifold-LDT sample. -/
def spacePointSubspaceOfSample (R : ManifoldLDTSample K F m) :
    SpacePointSubspace K F m :=
  ⟨spacePointSpan (K := K) (F := F) R,
    ⟨R.2.z, R.2.y₁, R.2.y₂, rfl⟩⟩

/-- The full-sampler query point belongs to its sampled SpacePoint subspace. -/
theorem manifoldQuery_mem_spacePointSpan (R : ManifoldLDTSample K F m) :
    manifoldQuery (K := K) (F := F) R ∈
      spacePointSpan (K := K) (F := F) R := by
  classical
  change
    spacePointLinearCombination (K := K) (F := F) R.2.z R.2.y₁ R.2.y₂
        (manifoldParam (K := K) (F := F) R) ∈
      spacePointSpanOfVectors (K := K) (F := F) R.2.z R.2.y₁ R.2.y₂
  exact spacePointLinearCombination_mem_span (K := K) (F := F)
    R.2.z R.2.y₁ R.2.y₂ (manifoldParam (K := K) (F := F) R)

/-- Deterministic SpacePoint acceptance on the full sampler: the sample is dependent, or the
oracle's value at the query point on the sample's subspace equals `B` there. -/
def deterministicSpacePointAccepts
    (B : ManifoldAmbient F m → F)
    (A : DeterministicSpacePointOracle K F m d0)
    (R : ManifoldLDTSample K F m) : Prop :=
  spacePointDependent (K := K) (F := F) R.2.z R.2.y₁ R.2.y₂ ∨
    A.value (spacePointSubspaceOfSample (K := K) (F := F) R)
        ⟨manifoldQuery (K := K) (F := F) R,
          manifoldQuery_mem_spacePointSpan (K := K) (F := F) R⟩ =
      B (manifoldQuery (K := K) (F := F) R)

/-- Deterministic SpacePoint acceptance on the nonzero-`t₀` sampler. -/
def deterministicSpacePointNonzeroAccepts
    (B : ManifoldAmbient F m → F)
    (A : DeterministicSpacePointOracle K F m d0)
    (R : ManifoldLDTNonzeroSample K F m) : Prop :=
  deterministicSpacePointAccepts (K := K) (F := F) (m := m) B A
    (manifoldNonzeroToFull (K := K) (F := F) (m := m) R)

namespace DeterministicSpacePointOracle

/--
Choose the representation polynomial promised by a deterministic
subspace-indexed oracle for each sampled basis representation.
-/
def toLowDegreeManifoldLDTOracle
    (A : DeterministicSpacePointOracle K F m d0) :
    LowDegreeManifoldLDTOracle K F m d0 where
  poly view :=
    Classical.choose
      (A.degree_le (spacePointSubspaceOfView (K := K) (F := F) view)
        view.1 view.2.1 view.2.2 rfl)
  degree_le view :=
    (Classical.choose_spec
      (A.degree_le (spacePointSubspaceOfView (K := K) (F := F) view)
        view.1 view.2.1 view.2.2 rfl)).1

theorem eval_toLowDegreeManifoldLDTOracle
    (A : DeterministicSpacePointOracle K F m d0)
    (view : ManifoldLDTView K F m) (a : Fin 3 → F) :
    MvPolynomial.eval a (A.toLowDegreeManifoldLDTOracle view) =
      A.value (spacePointSubspaceOfView (K := K) (F := F) view)
        ⟨spacePointLinearCombination (K := K) (F := F)
            view.1 view.2.1 view.2.2 a,
          spacePointLinearCombination_mem_span (K := K) (F := F)
            view.1 view.2.1 view.2.2 a⟩ := by
  classical
  have h :=
    (Classical.choose_spec
      (A.degree_le (spacePointSubspaceOfView (K := K) (F := F) view)
        view.1 view.2.1 view.2.2 rfl)).2 a
  exact h.symm

theorem manifoldLDTAccepts_toLowDegreeManifoldLDTOracle_imp
    (B : ManifoldAmbient F m → F)
    (A : DeterministicSpacePointOracle K F m d0)
    (R : ManifoldLDTSample K F m) :
    manifoldLDTAccepts (K := K) (F := F) B A.toLowDegreeManifoldLDTOracle R →
      deterministicSpacePointAccepts (K := K) (F := F) (m := m) B A R := by
  classical
  intro haccept
  unfold manifoldLDTAccepts manifoldOracleValue at haccept
  unfold deterministicSpacePointAccepts
  right
  rw [eval_toLowDegreeManifoldLDTOracle] at haccept
  exact haccept

theorem manifoldNonzeroLDTAccepts_toLowDegreeManifoldLDTOracle_imp
    (B : ManifoldAmbient F m → F)
    (A : DeterministicSpacePointOracle K F m d0)
    (R : ManifoldLDTNonzeroSample K F m) :
    manifoldNonzeroLDTAccepts (K := K) (F := F) (m := m) B
        A.toLowDegreeManifoldLDTOracle R →
      deterministicSpacePointNonzeroAccepts (K := K) (F := F) (m := m) B A R := by
  unfold manifoldNonzeroLDTAccepts manifoldNonzeroOracleValue
    manifoldNonzeroQuery manifoldNonzeroView deterministicSpacePointNonzeroAccepts
  exact manifoldLDTAccepts_toLowDegreeManifoldLDTOracle_imp
    (K := K) (F := F) (m := m) B A
    (manifoldNonzeroToFull (K := K) (F := F) (m := m) R)

end DeterministicSpacePointOracle

end

end
end PCP.MRLowDegree
