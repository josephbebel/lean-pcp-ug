import Grassmann.Pseudorandom.FinePartition.Descent.Recursion

/-!
# Lemma A.3: coordinates of the triangular partition rows

Lemma A.3 of Khot–Minzer–Safra, *Pseudorandom sets in Grassmann graph have near-perfect
expansion* (ECCC TR18-006), used in §5.4, produces the families of basis (19)
`A₈ = {p_i + σ(q) : i ∈ Δ₁}`, `A₉ = {q_j + σ(p_{Δ[s+1:m]})}` (pivots in `Δ₂, …, Δ_m`),
`A₁₀ = {p_i + σ(q_{Ω₁}) : i ∈ Ω₁ ∪ Ω₂}` and `A₁₁ = {q_j : j ∈ Ω₂}`; in Lean these are the blocks
of the basis `wBasis` of a `TriangularPartition`. The lemma states that every `A₁₀`
`q`-correction belongs to the span of the `Omega1` `q`-basis vectors (hypothesis
`a10QSupported`). Basis (26) needs the equivalent coordinate statement: all `q`-basis
coefficients outside the `Omega1` indices vanish. This file proves that conversion, and records
the analogous coordinate forms of the `A₈`, `A₉`, `A₁₀` and `A₁₁` rows in the matched `p`- and
`q`-bases.
-/

noncomputable section

namespace Grassmann.Pseudorandom
namespace FinePartition

universe u v w

variable {K : Type u} {P : Type v} {Q : Type w}
variable [DivisionRing K] [AddCommGroup P] [AddCommGroup Q]
variable [Module K P] [Module K Q]

/-- The ambient matched-basis index occupied by one `Omega1` q-coordinate. -/
def omega1QIndex
    [FiniteDimensional K (P × Q)] {hPQ : Module.finrank K P = Module.finrank K Q}
    {W : Submodule K (P × Q)}
    (H : TriangularPartition (K := K) hPQ W) :
    H.omega1 → H.ι :=
  fun o => H.partition.symm (Sum.inl (Sum.inr o))

/-- The `q`-component of the `A₁₀` row with pivot `p_i`, `i ∈ Ω₁ ⊕ Ω₂`. -/
def a10QCorrection
    [FiniteDimensional K (P × Q)] {hPQ : Module.finrank K P = Module.finrank K Q}
    {W : Submodule K (P × Q)}
    (H : TriangularPartition (K := K) hPQ W)
    (i : H.omega1 ⊕ H.omega2) : Q :=
  ((H.wBasis (Sum.inl (Sum.inr i)) : ↥W) : P × Q).2

/-- Under `a10QSupported` (the `A₁₀` corrections lie in the span of the `Omega1` `q`-basis
vectors), the `q`-basis representation of every `A₁₀` correction is supported on the matched
`Omega1` indices. -/
theorem a10QCorrection_repr_support_subset
    [FiniteDimensional K (P × Q)] {hPQ : Module.finrank K P = Module.finrank K Q}
    {W : Submodule K (P × Q)}
    (H : TriangularPartition (K := K) hPQ W)
    (hsupport : a10QSupported H)
    (i : H.omega1 ⊕ H.omega2) :
    ↑(H.qBasis.repr (a10QCorrection H i)).support ⊆
      Set.range (omega1QIndex H) := by
  have hmem := hsupport i
  change a10QCorrection H i ∈
    Submodule.span K (Set.range (fun o : H.omega1 =>
      H.qBasis (omega1QIndex H o))) at hmem
  have hrange :
      Set.range (fun o : H.omega1 =>
        H.qBasis (omega1QIndex H o)) =
        H.qBasis '' Set.range (omega1QIndex H) := by
    ext q
    constructor
    · rintro ⟨o, rfl⟩
      exact ⟨omega1QIndex H o, ⟨o, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨o, rfl⟩, rfl⟩
      exact ⟨o, rfl⟩
  rw [hrange] at hmem
  exact H.qBasis.repr_support_subset_of_mem_span
    (Set.range (omega1QIndex H)) hmem

/-- Equivalently, every `q`-basis coefficient of an `A₁₀` correction vanishes outside the
`Omega1` block. -/
theorem a10QCorrection_repr_eq_zero_of_not_omega1
    [FiniteDimensional K (P × Q)] {hPQ : Module.finrank K P = Module.finrank K Q}
    {W : Submodule K (P × Q)}
    (H : TriangularPartition (K := K) hPQ W)
    (hsupport : a10QSupported H)
    (i : H.omega1 ⊕ H.omega2) (j : H.ι)
    (hj : j ∉ Set.range (omega1QIndex H)) :
    H.qBasis.repr (a10QCorrection H i) j = 0 := by
  rw [← Finsupp.notMem_support_iff]
  intro hjSupport
  exact hj (a10QCorrection_repr_support_subset H hsupport i hjSupport)

/-- The matched-basis index of the `p`-pivot of one `A₈` row, i.e. of one `Delta1` index. -/
def delta1PIndex
    [FiniteDimensional K (P × Q)] {hPQ : Module.finrank K P = Module.finrank K Q}
    {W : Submodule K (P × Q)}
    (H : TriangularPartition (K := K) hPQ W) :
    H.delta1 → H.ι :=
  fun i => H.partition.symm (Sum.inl (Sum.inl (Sum.inl (Sum.inr i))))

/-- The first (`p`-) coordinate of one `A₈` row. -/
def a8PCoordinate
    [FiniteDimensional K (P × Q)] {hPQ : Module.finrank K P = Module.finrank K Q}
    {W : Submodule K (P × Q)}
    (H : TriangularPartition (K := K) hPQ W)
    (i : H.delta1) : P :=
  ((H.wBasis (Sum.inl (Sum.inl (Sum.inl i))) : ↥W) : P × Q).1

/-- Every `A₈` first coordinate is exactly its `Delta1` `p`-basis vector. -/
theorem a8PCoordinate_repr
    [FiniteDimensional K (P × Q)] {hPQ : Module.finrank K P = Module.finrank K Q}
    {W : Submodule K (P × Q)}
    (H : TriangularPartition (K := K) hPQ W)
    (i : H.delta1) :
    H.pBasis.repr (a8PCoordinate H i) =
      Finsupp.single (delta1PIndex H i) 1 := by
  rw [a8PCoordinate, H.a8_fst]
  exact H.pBasis.repr_self (delta1PIndex H i)

/-- The matched `p`-basis indices allowed in the first-coordinate correction of an `A₉` row:
the `DeltaTail` block and the two terminal blocks `Omega1`, `Omega2`. -/
def tailOmegaPIndex
    [FiniteDimensional K (P × Q)] {hPQ : Module.finrank K P = Module.finrank K Q}
    {W : Submodule K (P × Q)}
    (H : TriangularPartition (K := K) hPQ W) :
    H.deltaTail ⊕ (H.omega1 ⊕ H.omega2) → H.ι
  | Sum.inl j => H.partition.symm (Sum.inl (Sum.inl (Sum.inr j)))
  | Sum.inr (Sum.inl o) => H.partition.symm (Sum.inl (Sum.inr o))
  | Sum.inr (Sum.inr o) => H.partition.symm (Sum.inr o)

/-- The first-coordinate (`p`) correction of the `A₉` row with `q`-pivot `j ∈ DeltaTail`. -/
def a9PCorrection
    [FiniteDimensional K (P × Q)] {hPQ : Module.finrank K P = Module.finrank K Q}
    {W : Submodule K (P × Q)}
    (H : TriangularPartition (K := K) hPQ W)
    (j : H.deltaTail) : P :=
  ((H.wBasis (Sum.inl (Sum.inl (Sum.inr j))) : ↥W) : P × Q).1

/-- The triangular support condition on `A₉` gives support of the `p`-basis representation of
its correction on `DeltaTail ⊕ Omega1 ⊕ Omega2`. -/
theorem a9PCorrection_repr_support_subset
    [FiniteDimensional K (P × Q)] {hPQ : Module.finrank K P = Module.finrank K Q}
    {W : Submodule K (P × Q)}
    (H : TriangularPartition (K := K) hPQ W)
    (j : H.deltaTail) :
    ↑(H.pBasis.repr (a9PCorrection H j)).support ⊆
      Set.range (tailOmegaPIndex H) := by
  have hmem := H.a9_fst_mem_tailOmega j
  change a9PCorrection H j ∈
    Submodule.span K (Set.range (fun s : H.deltaTail ⊕ (H.omega1 ⊕ H.omega2) =>
      H.pBasis (H.partition.symm
        (Sum.elim
          (fun j => Sum.inl (Sum.inl (Sum.inr j)))
          (Sum.elim (fun o => Sum.inl (Sum.inr o)) (fun o => Sum.inr o)) s)))) at hmem
  have hfamily :
      (fun s : H.deltaTail ⊕ (H.omega1 ⊕ H.omega2) =>
        H.pBasis (H.partition.symm
          (Sum.elim
            (fun j => Sum.inl (Sum.inl (Sum.inr j)))
            (Sum.elim (fun o => Sum.inl (Sum.inr o)) (fun o => Sum.inr o)) s))) =
        fun s => H.pBasis (tailOmegaPIndex H s) := by
    funext s
    rcases s with j | (o | o) <;> rfl
  rw [hfamily] at hmem
  have hrange :
      Set.range (fun s : H.deltaTail ⊕ (H.omega1 ⊕ H.omega2) =>
        H.pBasis (tailOmegaPIndex H s)) =
        H.pBasis '' Set.range (tailOmegaPIndex H) := by
    ext p
    constructor
    · rintro ⟨s, rfl⟩
      exact ⟨tailOmegaPIndex H s, ⟨s, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨s, rfl⟩, rfl⟩
      exact ⟨s, rfl⟩
  rw [hrange] at hmem
  exact H.pBasis.repr_support_subset_of_mem_span
    (Set.range (tailOmegaPIndex H)) hmem

/-- Every `p`-basis coefficient of an `A₉` correction outside `DeltaTail ⊕ Omega1 ⊕ Omega2`
is zero. -/
theorem a9PCorrection_repr_eq_zero_of_not_tailOmega
    [FiniteDimensional K (P × Q)] {hPQ : Module.finrank K P = Module.finrank K Q}
    {W : Submodule K (P × Q)}
    (H : TriangularPartition (K := K) hPQ W)
    (j : H.deltaTail) (k : H.ι)
    (hk : k ∉ Set.range (tailOmegaPIndex H)) :
    H.pBasis.repr (a9PCorrection H j) k = 0 := by
  rw [← Finsupp.notMem_support_iff]
  intro hkSupport
  exact hk (a9PCorrection_repr_support_subset H j hkSupport)

/-- The matched `q`-basis index of the pivot of one `A₉` row, i.e. of one `DeltaTail` index. -/
def deltaTailQIndex
    [FiniteDimensional K (P × Q)] {hPQ : Module.finrank K P = Module.finrank K Q}
    {W : Submodule K (P × Q)}
    (H : TriangularPartition (K := K) hPQ W) :
    H.deltaTail → H.ι :=
  fun j => H.partition.symm (Sum.inl (Sum.inl (Sum.inr j)))

/-- The second (`q`-) coordinate of one `A₉` row. -/
def a9QCoordinate
    [FiniteDimensional K (P × Q)] {hPQ : Module.finrank K P = Module.finrank K Q}
    {W : Submodule K (P × Q)}
    (H : TriangularPartition (K := K) hPQ W)
    (j : H.deltaTail) : Q :=
  ((H.wBasis (Sum.inl (Sum.inl (Sum.inr j))) : ↥W) : P × Q).2

/-- Every `A₉` second coordinate is exactly its `DeltaTail` `q`-basis vector. -/
theorem a9QCoordinate_repr
    [FiniteDimensional K (P × Q)] {hPQ : Module.finrank K P = Module.finrank K Q}
    {W : Submodule K (P × Q)}
    (H : TriangularPartition (K := K) hPQ W)
    (j : H.deltaTail) :
    H.qBasis.repr (a9QCoordinate H j) =
      Finsupp.single (deltaTailQIndex H j) 1 := by
  rw [a9QCoordinate, H.a9_snd]
  exact H.qBasis.repr_self (deltaTailQIndex H j)

/-- The matched `p`-basis index of the pivot of one `A₁₀` row (an index of `Omega1 ⊕ Omega2`). -/
def a10PIndex
    [FiniteDimensional K (P × Q)] {hPQ : Module.finrank K P = Module.finrank K Q}
    {W : Submodule K (P × Q)}
    (H : TriangularPartition (K := K) hPQ W) :
    H.omega1 ⊕ H.omega2 → H.ι
  | Sum.inl o => H.partition.symm (Sum.inl (Sum.inr o))
  | Sum.inr o => H.partition.symm (Sum.inr o)

/-- The first (`p`-) coordinate of one `A₁₀` row. -/
def a10PCoordinate
    [FiniteDimensional K (P × Q)] {hPQ : Module.finrank K P = Module.finrank K Q}
    {W : Submodule K (P × Q)}
    (H : TriangularPartition (K := K) hPQ W)
    (i : H.omega1 ⊕ H.omega2) : P :=
  ((H.wBasis (Sum.inl (Sum.inr i)) : ↥W) : P × Q).1

/-- Every `A₁₀` first coordinate is exactly its `p`-basis vector `p_i`, `i ∈ Omega1 ⊕ Omega2`. -/
theorem a10PCoordinate_repr
    [FiniteDimensional K (P × Q)] {hPQ : Module.finrank K P = Module.finrank K Q}
    {W : Submodule K (P × Q)}
    (H : TriangularPartition (K := K) hPQ W)
    (i : H.omega1 ⊕ H.omega2) :
    H.pBasis.repr (a10PCoordinate H i) =
      Finsupp.single (a10PIndex H i) 1 := by
  rw [a10PCoordinate, H.a10_fst]
  rcases i with o | o
  · exact H.pBasis.repr_self (a10PIndex H (Sum.inl o))
  · exact H.pBasis.repr_self (a10PIndex H (Sum.inr o))

/-- The matched `q`-basis index of the pivot of one `A₁₁` row, i.e. of one `Omega2` index. -/
def a11QIndex
    [FiniteDimensional K (P × Q)] {hPQ : Module.finrank K P = Module.finrank K Q}
    {W : Submodule K (P × Q)}
    (H : TriangularPartition (K := K) hPQ W) :
    H.omega2 → H.ι :=
  fun o => H.partition.symm (Sum.inr o)

/-- The first (`p`-) coordinate of one `A₁₁` row. -/
def a11PCoordinate
    [FiniteDimensional K (P × Q)] {hPQ : Module.finrank K P = Module.finrank K Q}
    {W : Submodule K (P × Q)}
    (H : TriangularPartition (K := K) hPQ W)
    (o : H.omega2) : P :=
  ((H.wBasis (Sum.inr o) : ↥W) : P × Q).1

/-- The second (`q`-) coordinate of one `A₁₁` row. -/
def a11QCoordinate
    [FiniteDimensional K (P × Q)] {hPQ : Module.finrank K P = Module.finrank K Q}
    {W : Submodule K (P × Q)}
    (H : TriangularPartition (K := K) hPQ W)
    (o : H.omega2) : Q :=
  ((H.wBasis (Sum.inr o) : ↥W) : P × Q).2

/-- The `p`-coordinate of an `A₁₁` row is zero. -/
theorem a11PCoordinate_repr
    [FiniteDimensional K (P × Q)] {hPQ : Module.finrank K P = Module.finrank K Q}
    {W : Submodule K (P × Q)}
    (H : TriangularPartition (K := K) hPQ W)
    (o : H.omega2) :
    H.pBasis.repr (a11PCoordinate H o) = 0 := by
  rw [a11PCoordinate, H.a11_fst]
  exact map_zero H.pBasis.repr

/-- The `q`-coordinate of an `A₁₁` row is its `Omega2` `q`-basis vector. -/
theorem a11QCoordinate_repr
    [FiniteDimensional K (P × Q)] {hPQ : Module.finrank K P = Module.finrank K Q}
    {W : Submodule K (P × Q)}
    (H : TriangularPartition (K := K) hPQ W)
    (o : H.omega2) :
    H.qBasis.repr (a11QCoordinate H o) =
      Finsupp.single (a11QIndex H o) 1 := by
  rw [a11QCoordinate, H.a11_snd]
  exact H.qBasis.repr_self (a11QIndex H o)

end FinePartition
end Grassmann.Pseudorandom
