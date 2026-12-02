import PCP.ABSSW.ZeroGrid
import Mathlib.Combinatorics.Nullstellensatz
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors

/-!
# Vanishing certificates on a product grid

The constructive direction of Corollary 2.10 of Amireddy–Behera–Srinivasan–Sudan–Willumsgaard
(A simple algebraic proof of the PCP theorem, ECCC TR26-134): if `P` vanishes on `H^m`, the
Combinatorial Nullstellensatz writes `P = ∑ᵢ Qᵢ · Z_H(Xᵢ)` with `Z_H(X) = ∏_{h ∈ H} (X - h)`,
and replacing each factor `Z_H(Xᵢ)` by a fresh variable `Yᵢ` gives a certificate
`M(X, Y) = ∑ᵢ Qᵢ(X) Yᵢ` of degree at most `deg P` with `M(X, 0) = 0` and `M(X, Z_H(X)) = P(X)`.
The last theorem uses the certificate to show that the honest tables are never rejected by the
zero-grid test of Algorithm 7.
-/

namespace PCP.ABSSW
section

noncomputable section

open scoped BigOperators

variable {F : Type*} [Field F]

/-- The certificate `M(X, Y) = ∑ᵢ Qᵢ(X) Yᵢ` in `m + m` variables, obtained from a
Nullstellensatz decomposition `P = ∑ᵢ Qᵢ · Z_H(Xᵢ)` by replacing each `Z_H(Xᵢ)` with `Yᵢ`. -/
def zeroGridVanishingCertificate {m : ℕ}
    (Q : Fin m → MvPolynomial (Fin m) F) : MvPolynomial (Fin (m + m)) F :=
  ∑ i, MvPolynomial.rename (Fin.castAdd m) (Q i) * MvPolynomial.X (Fin.natAdd m i)

/-- The coordinate `Z_H(Xᵢ) = ∏_{h ∈ H} (Xᵢ - h)` has total degree `|H|`. -/
theorem zeroGridVanishingCoordinate_totalDegree_eq_card {m : ℕ}
    (H : Finset F) (i : Fin m) :
    (zeroGridVanishingCoordinate H i).totalDegree = H.card := by
  have hfactor : ∀ x : F,
      (MvPolynomial.X i - MvPolynomial.C x : MvPolynomial (Fin m) F).degreeOf i = 1 := by
    intro x
    have hzero : (0 : Fin m →₀ ℕ) ≠ Finsupp.single i 1 := by
      intro h
      have hi := DFunLike.congr_fun h i
      simp at hi
    apply le_antisymm
    · exact (MvPolynomial.degreeOf_sub_le i _ _).trans (by simp)
    · have hmem : Finsupp.single i 1 ∈
          (MvPolynomial.X i - MvPolynomial.C x : MvPolynomial (Fin m) F).support := by
        rw [MvPolynomial.mem_support_iff]
        simp [hzero]
      have hle := MvPolynomial.le_degreeOf_of_mem_support i hmem
      simpa using hle
  have hdegreeOf : (zeroGridVanishingCoordinate H i).degreeOf i = H.card := by
    unfold zeroGridVanishingCoordinate
    rw [MvPolynomial.degreeOf_prod_eq]
    · simp [hfactor]
    · intro x hx hzero
      have hdegree := hfactor x
      rw [hzero] at hdegree
      simp at hdegree
  apply le_antisymm
  · exact zeroGridVanishingCoordinate_totalDegree_le H i
  · exact hdegreeOf.symm.le.trans
      (MvPolynomial.degreeOf_le_totalDegree (zeroGridVanishingCoordinate H i) i)

/-- The certificate vanishes at every point `(a, 0)`. -/
theorem zeroGridVanishingCertificate_eval_origin {m : ℕ}
    (Q : Fin m → MvPolynomial (Fin m) F) (a : Fin m → F) :
    MvPolynomial.eval (zeroGridOrigin a) (zeroGridVanishingCertificate Q) = 0 := by
  have hleft : zeroGridOrigin a ∘ Fin.castAdd m = a := by
    funext i
    simp [zeroGridOrigin]
  simp only [zeroGridVanishingCertificate, map_sum, MvPolynomial.eval_mul,
    MvPolynomial.eval_rename, MvPolynomial.eval_X, hleft]
  apply Finset.sum_eq_zero
  intro i hi
  change MvPolynomial.eval a (Q i) *
    Fin.addCases a (fun _ => 0) (Fin.natAdd m i) = 0
  rw [Fin.addCases_right]
  ring

/-- At the point `(a, Z_H(a))`, the certificate evaluates to `∑ᵢ Qᵢ(a) · Z_H(aᵢ)`. -/
theorem zeroGridVanishingCertificate_eval_vanishingMap {m : ℕ}
    (H : Finset F) (Q : Fin m → MvPolynomial (Fin m) F) (a : Fin m → F) :
    MvPolynomial.eval
        (zeroGridGraphPoint
          (fun x i => MvPolynomial.eval x (zeroGridVanishingMap H i)) a)
        (zeroGridVanishingCertificate Q) =
      ∑ i, MvPolynomial.eval a (Q i) *
        MvPolynomial.eval a (zeroGridVanishingCoordinate H i) := by
  have hleft :
      zeroGridGraphPoint
          (fun x i => MvPolynomial.eval x (zeroGridVanishingMap H i)) a ∘
        Fin.castAdd m = a := by
    funext i
    simp [zeroGridGraphPoint]
  simp only [zeroGridVanishingCertificate, map_sum, MvPolynomial.eval_mul,
    MvPolynomial.eval_rename, MvPolynomial.eval_X, hleft]
  apply Finset.sum_congr rfl
  intro i hi
  change MvPolynomial.eval a (Q i) *
    Fin.addCases a (fun j => MvPolynomial.eval a (zeroGridVanishingMap H j))
      (Fin.natAdd m i) =
      MvPolynomial.eval a (Q i) *
        MvPolynomial.eval a (zeroGridVanishingCoordinate H i)
  rw [Fin.addCases_right]
  rfl

/-- For nonempty `H`, if every term `Z_H(Xᵢ) · Qᵢ` has degree at most `d`, the certificate has
degree at most `d`. -/
theorem zeroGridVanishingCertificate_totalDegree_le {m d : ℕ}
    (H : Finset F) (hH : H.Nonempty)
    (Q : Fin m → MvPolynomial (Fin m) F)
    (hdegree : ∀ i, (zeroGridVanishingCoordinate H i * Q i).totalDegree ≤ d) :
    (zeroGridVanishingCertificate Q).totalDegree ≤ d := by
  apply MvPolynomial.totalDegree_finsetSum_le
  intro i hi
  by_cases hQ : Q i = 0
  · simp [hQ]
  · have hHpos : 1 ≤ H.card := hH.card_pos
    have hZ : zeroGridVanishingCoordinate H i ≠ 0 := by
      intro hzero
      have hcard : H.card = 0 := by
        rw [← zeroGridVanishingCoordinate_totalDegree_eq_card H i, hzero]
        rfl
      exact (Nat.ne_of_gt hH.card_pos) hcard
    calc
      (MvPolynomial.rename (Fin.castAdd m) (Q i) * MvPolynomial.X (Fin.natAdd m i)).totalDegree ≤
          (MvPolynomial.rename (Fin.castAdd m) (Q i)).totalDegree +
            (MvPolynomial.X (Fin.natAdd m i) : MvPolynomial (Fin (m + m)) F).totalDegree :=
        MvPolynomial.totalDegree_mul _ _
      _ ≤ (Q i).totalDegree + 1 :=
        Nat.add_le_add (MvPolynomial.totalDegree_rename_le _ _) (by simp)
      _ ≤ (Q i).totalDegree + H.card :=
        Nat.add_le_add_left hHpos _
      _ = (zeroGridVanishingCoordinate H i * Q i).totalDegree := by
        rw [MvPolynomial.totalDegree_mul_of_isDomain hZ hQ,
          zeroGridVanishingCoordinate_totalDegree_eq_card H i, add_comm]
      _ ≤ d := hdegree i

/-- If `P` vanishes on `H^m` (`H` nonempty), there are `Qᵢ` with
`deg (Z_H(Xᵢ) · Qᵢ) ≤ deg P` whose certificate vanishes at every `(a, 0)` and equals `P(a)` at
`(a, Z_H(a))`. The `Qᵢ` come from
`MvPolynomial.combinatorial_nullstellensatz_exists_linearCombination`. -/
theorem exists_zeroGridVanishingCertificate_identities {m : ℕ}
    (H : Finset F) (hH : H.Nonempty) (P : MvPolynomial (Fin m) F)
    (hvanish : ∀ a : Fin m → F, (∀ i, a i ∈ H) → MvPolynomial.eval a P = 0) :
    ∃ Q : Fin m → MvPolynomial (Fin m) F,
      (∀ i, (zeroGridVanishingCoordinate H i * Q i).totalDegree ≤ P.totalDegree) ∧
      (∀ a : Fin m → F,
        MvPolynomial.eval (zeroGridOrigin a) (zeroGridVanishingCertificate Q) = 0) ∧
      (∀ a : Fin m → F,
        MvPolynomial.eval
            (zeroGridGraphPoint
              (fun x i => MvPolynomial.eval x (zeroGridVanishingMap H i)) a)
            (zeroGridVanishingCertificate Q) = MvPolynomial.eval a P) := by
  obtain ⟨Q, hdegree, hdecomposition⟩ :=
    MvPolynomial.combinatorial_nullstellensatz_exists_linearCombination
      (fun _ : Fin m => H) (fun _ => hH) P hvanish
  refine ⟨fun i => Q i, ?_, ?_, ?_⟩
  · intro i
    simpa only [zeroGridVanishingCoordinate, mul_comm] using hdegree i
  · intro a
    exact zeroGridVanishingCertificate_eval_origin (fun i => Q i) a
  · intro a
    rw [zeroGridVanishingCertificate_eval_vanishingMap]
    rw [hdecomposition, Finsupp.linearCombination_apply, Finsupp.sum_fintype]
    · simp [smul_eq_mul, zeroGridVanishingCoordinate]
    · intro i
      simp

/-- Corollary 2.10: if `P` vanishes on `H^m` for a nonempty `H`, there is a polynomial `M` in
`m + m` variables with `deg M ≤ deg P`, `M(a, 0) = 0` and `M(a, Z_H(a)) = P(a)` for all `a`. -/
theorem exists_zeroGridVanishingCertificate {m : ℕ}
    (H : Finset F) (hH : H.Nonempty) (P : MvPolynomial (Fin m) F)
    (hvanish : ∀ a : Fin m → F, (∀ i, a i ∈ H) → MvPolynomial.eval a P = 0) :
    ∃ M : MvPolynomial (Fin (m + m)) F,
      M.totalDegree ≤ P.totalDegree ∧
      (∀ a : Fin m → F, MvPolynomial.eval (zeroGridOrigin a) M = 0) ∧
      (∀ a : Fin m → F,
        MvPolynomial.eval
            (zeroGridGraphPoint
              (fun x i => MvPolynomial.eval x (zeroGridVanishingMap H i)) a) M =
          MvPolynomial.eval a P) := by
  obtain ⟨Q, hdegree, horigin, hgraph⟩ :=
    exists_zeroGridVanishingCertificate_identities H hH P hvanish
  refine ⟨zeroGridVanishingCertificate Q,
    zeroGridVanishingCertificate_totalDegree_le H hH Q hdegree, horigin, hgraph⟩

/-- Perfect completeness of Algorithm 7: if `P` vanishes on `H^m` and `deg P < m1^c`, there is a
certificate `M` with `deg M < m1^c` such that the honest tables of `P` and `M` are rejected by
`zeroGridReject` on no sample. -/
theorem exists_zeroGridReject_honest_not
    {m m1 c t r : ℕ} [Algebra (ZMod 2) F] [CharP F 2]
    (H : Finset F) (hH : H.Nonempty)
    (basis : Module.Basis (Fin t) (ZMod 2) F) (hr : 1 ≤ r) (hc : Even c)
    {zeta : F} (hzeta : IsPrimitiveRoot zeta (c + 1)) (hm1 : 2 ≤ m1)
    (P : MvPolynomial (Fin m) F) (hPdegree : P.totalDegree < m1 ^ c)
    (hvanish : ∀ a : Fin m → F, (∀ i, a i ∈ H) → MvPolynomial.eval a P = 0) :
    ∃ M : MvPolynomial (Fin (m + m)) F,
      ∃ hMdegree : M.totalDegree < m1 ^ c,
        ∀ (a : Fin m → F) (L : HomogeneousHadamardQuery t)
          (s : WeightedNewLCTestSample (F := F) (m + m) m1 c t r),
          ¬ zeroGridReject
            (fun x i => MvPolynomial.eval x (zeroGridVanishingMap H i))
            basis zeta hr
            (zeroGridHonestTable basis P)
            (zeroGridHonestTable basis M)
            (zeroGridHonestLineTable basis M hm1 M.totalDegree le_rfl hMdegree)
            a L s := by
  obtain ⟨M, hdegree, horigin, hgraph⟩ :=
    exists_zeroGridVanishingCertificate H hH P hvanish
  have hMdegree : M.totalDegree < m1 ^ c := lt_of_le_of_lt hdegree hPdegree
  refine ⟨M, hMdegree, ?_⟩
  intro a L s
  exact zeroGridReject_honest_not basis hr hc hzeta hm1
    (fun x i => MvPolynomial.eval x (zeroGridVanishingMap H i)) P M hMdegree a L
    (horigin a) (hgraph a) s

end

end
end PCP.ABSSW
