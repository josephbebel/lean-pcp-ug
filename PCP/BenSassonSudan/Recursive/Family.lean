import PCP.BenSassonSudan.Recursive.OneStepVerifier
import PCP.BenSassonSudan.Recursive.Geometry
import PCP.BenSassonSudan.Recursive.Resources
import PCP.RobustLTC.Proximity

/-!
# The recursive Reed–Solomon PCPP family

This file constructs the recursive Reed–Solomon proximity verifier `VRS` of Proposition 6.9 of
Ben-Sasson–Sudan (full version). `rsVerifierFamily k L` is a 64-query PCPP verifier for the
Reed–Solomon code of degree `|L| / 8` on an additive subgroup `L` of size `2^k` of a field of
characteristic two. For `k ≤ 6` it is the base verifier, which reads the whole word; for `k ≥ 7`
it is the one-step verifier `structuredRecursiveBitTapePCPPVerifier` applied to row and column
families of smaller dimension. A family member (`RSVerifierFamily`) stores the verifier with its
proof-index type and that type's instances; soundness is a field of `PCPPVerifier`, not an extra
hypothesis.
-/

namespace PCP.BenSassonSudan
section

noncomputable section

open scoped BigOperators

universe uF

variable {F : Type uF} [Field F] [Fintype F] [DecidableEq F] [CharP F 2]

/-- The soundness curve `δ ↦ δ / 704^d` of the family member of dimension `k`, where
`d = rsRecursionDepth k`: the one-step normalization `δ ↦ δ / 704` iterated `d` times. It is `0`
for `δ ≤ 0`, so no monotonicity assumption on the proximity parameter is needed. -/
def rsFamilySoundness (k : ℕ) (δ : ℝ) : ℝ :=
  if 0 < δ then δ / (704 : ℝ) ^ rsRecursionDepth k else 0

theorem rsFamilySoundness_le_pow_normalization
    (child D : ℕ) (hdepth : rsRecursionDepth child ≤ D) (δ : ℝ) :
    δ / (704 : ℝ) ^ D ≤ rsFamilySoundness child δ := by
  by_cases hδ : 0 < δ
  · rw [rsFamilySoundness, ite_eq_left hδ]
    have hchild : 0 < (704 : ℝ) ^ rsRecursionDepth child := by positivity
    have hparent : 0 < (704 : ℝ) ^ D := by positivity
    have hpow : (704 : ℝ) ^ rsRecursionDepth child ≤
        (704 : ℝ) ^ D := by
      gcongr
      norm_num
    exact (div_le_div_iff₀ hparent hchild).2
      (mul_le_mul_of_nonneg_left hpow (le_of_lt hδ))
  · rw [rsFamilySoundness, ite_eq_right hδ]
    have hparent : 0 ≤ (704 : ℝ) ^ D := by positivity
    exact div_nonpos_of_nonpos_of_nonneg (le_of_not_gt hδ) hparent

theorem rsFamilySoundness_le_common_normalization
    (k child : ℕ)
    (hdepth : rsRecursionDepth child ≤ rsRecursionDepth k) (δ : ℝ) :
    δ / (704 : ℝ) ^ rsRecursionDepth k ≤ rsFamilySoundness child δ :=
  rsFamilySoundness_le_pow_normalization child (rsRecursionDepth k) hdepth δ

/-- A member of the recursive family at dimension `k` on `L`: a proof-index type with its
`Fintype` and `DecidableEq` instances and at most `rsProofSizeBound k` elements, and a 64-query
PCPP verifier for the Reed–Solomon code of degree `|L| / 8` on `parentCoordinates L`, with a tape
of one branch bit and `rsRandomnessBitsBound k` binary coordinates and soundness curve
`rsFamilySoundness k`. The proof-index type depends on the geometric split chosen at each depth,
so it is a field of the structure. -/
structure RSVerifierFamily
    (k : ℕ) (L : AddSubgroup F) [Fintype L] where
  ProofIndex : Type uF
  proofFintype : Fintype ProofIndex
  proofDecidableEq : DecidableEq ProofIndex
  proofIndexCard : @Fintype.card ProofIndex proofFintype ≤ rsProofSizeBound k
  verifier : @PCPPVerifier (parentCoordinates L) ProofIndex F
      inferInstance inferInstance proofFintype inferInstance inferInstance
      64 (structuredRecursiveBitTape (rsRandomnessBitsBound k)) inferInstance
      (reedSolomonCode (parentCoordinates L) (Fintype.card L / 8))
      (rsFamilySoundness k)

/-- A PCPP verifier with soundness curve `s` is also a verifier with any curve `t` such that
`t δ ≤ s δ` whenever `δ` is at most the distance of the input from the code; queries and
acceptance are unchanged. The recursive family uses this to bring both child curves to the
common child depth. -/
def pcppVerifier_weakenSoundness
    {Index ProofIndex Alphabet : Type*}
    [Fintype Index] [DecidableEq Index] [Fintype ProofIndex]
    [Fintype Alphabet] [DecidableEq Alphabet]
    {q : ℕ} {Rand : Type*} [Fintype Rand]
    {C : Set (Word Index Alphabet)} {s t : ℝ → ℝ}
    (V : PCPPVerifier (Index := Index) (ProofIndex := ProofIndex)
      q Rand C s)
    (h : ∀ δ x, δ ≤ distanceFromCode C x → t δ ≤ s δ) :
    PCPPVerifier (Index := Index) (ProofIndex := ProofIndex)
      q Rand C t := by
  refine
    { query := V.query
      accept := V.accept
      completeness := V.completeness
      soundness := ?_ }
  intro δ x hδ π
  exact (h δ x hδ).trans (V.soundness δ x hδ π)

/-- Replace the soundness curve `s` of a PCPP verifier by `t`, given `t δ ≤ s δ` for `δ > 0` and
`t δ ≤ 0` for `δ ≤ 0`; the second case holds because event probabilities are nonnegative. The
recursive family uses this to give its curve the value `0` at nonpositive proximity parameters. -/
def pcppVerifier_clipSoundness
    {Index ProofIndex Alphabet : Type*}
    [Fintype Index] [DecidableEq Index] [Fintype ProofIndex]
    [Fintype Alphabet] [DecidableEq Alphabet]
    {q : ℕ} {Rand : Type*} [Fintype Rand]
    {C : Set (Word Index Alphabet)} {s t : ℝ → ℝ}
    (V : PCPPVerifier (Index := Index) (ProofIndex := ProofIndex)
      q Rand C s)
    (hpos : ∀ δ, 0 < δ → t δ ≤ s δ)
    (hnonpos : ∀ δ, ¬ 0 < δ → t δ ≤ 0) :
    PCPPVerifier (Index := Index) (ProofIndex := ProofIndex)
      q Rand C t := by
  refine
    { query := V.query
      accept := V.accept
      completeness := V.completeness
      soundness := ?_ }
  intro δ x hδ π
  by_cases hδpos : 0 < δ
  · exact (hpos δ hδpos).trans (V.soundness δ x hδ π)
  · exact (hnonpos δ hδpos).trans (Probability.eventProb_nonneg _)

omit [CharP F 2] in
theorem reedSolomon_distanceFromCode_le_one
    {S : Finset F} [Nonempty S] (d : ℕ) (x : Word S F) :
    distanceFromCode (reedSolomonCode S d) x ≤ 1 := by
  have hdist := distanceFromCode_le
    (C := reedSolomonCode S d) (x := x)
    (c := fun _ : S => (0 : F))
    (zero_mem_reedSolomonCode S d)
  exact hdist.trans
    (PCP.RobustLTC.Proximity.relativeDistance_le_one_of_nonempty x
      (fun _ : S => (0 : F)))

omit [DecidableEq F] in
/-- A subgroup `L` and its reinterpretation `AddSubgroup.toZModSubmodule 2 L` as a
`ZMod 2`-subspace have the same cardinality. With `finrank_zmodSubmodule_eq_of_card_eq_pow` this
relates `|L| = 2^k` to the dimension used by the geometric split. -/
theorem zmodSubmodule_card_eq_addSubgroup_card
    (L : AddSubgroup F) [Fintype L] :
    letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    letI : Algebra (ZMod 2) F := ZMod.algebra (R := F) 2
    letI : Fintype (AddSubgroup.toZModSubmodule 2 L) := Fintype.ofFinite _
    Fintype.card (AddSubgroup.toZModSubmodule 2 L) = Fintype.card L := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let : Algebra (ZMod 2) F := ZMod.algebra (R := F) 2
  let : Fintype (AddSubgroup.toZModSubmodule 2 L) := Fintype.ofFinite _
  let e : (AddSubgroup.toZModSubmodule 2 L) ≃ L :=
    { toFun := fun x => ⟨x.1, x.2⟩
      invFun := fun x => ⟨x.1, x.2⟩
      left_inv := by intro x; rfl
      right_inv := by intro x; rfl }
  exact Fintype.card_congr e

omit [DecidableEq F] in
theorem finrank_zmodSubmodule_eq_of_card_eq_pow
    (L : AddSubgroup F) [Fintype L] (k : ℕ)
    (hcard : Fintype.card L = 2 ^ k) :
    letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    letI : Algebra (ZMod 2) F := ZMod.algebra (R := F) 2
    Module.finrank (ZMod 2) (AddSubgroup.toZModSubmodule 2 L) = k := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let : Algebra (ZMod 2) F := ZMod.algebra (R := F) 2
  let : Fintype (AddSubgroup.toZModSubmodule 2 L) := Fintype.ofFinite _
  have hpow :
      2 ^ Module.finrank (ZMod 2) (AddSubgroup.toZModSubmodule 2 L) =
        Fintype.card L := by
    calc
      2 ^ Module.finrank (ZMod 2) (AddSubgroup.toZModSubmodule 2 L) =
          Fintype.card (AddSubgroup.toZModSubmodule 2 L) := by
            symm
            simpa using
              (Module.card_eq_pow_finrank
                (K := ZMod 2)
                (V := AddSubgroup.toZModSubmodule 2 L))
      _ = Fintype.card L := zmodSubmodule_card_eq_addSubgroup_card L
  have hpoweq :
      2 ^ Module.finrank (ZMod 2) (AddSubgroup.toZModSubmodule 2 L) =
        2 ^ k := by
    simpa using hpow.trans hcard
  exact Nat.pow_right_injective (show 1 < 2 by norm_num) hpoweq

/-- An equivalence `(Fin n → ZMod 2) ≃ A` for a finite type `A` with `2^n` elements, chosen
through `Fin (2^n)` (it is a bijection, not a linear map). The recursive verifier uses it to
sample elements of `L₁`, `L₀₀` and of the child tape from binary coordinates. -/
noncomputable def binaryCoordinateEquiv
    {A : Type*} [Fintype A] (n : ℕ)
    (hcard : Fintype.card A = 2 ^ n) :
    (Fin n → ZMod 2) ≃ A := by
  let eDomain : (Fin n → ZMod 2) ≃ Fin (2 ^ n) :=
    Fintype.equivFinOfCardEq (by simp)
  let eTarget : A ≃ Fin (2 ^ n) :=
    Fintype.equivFinOfCardEq hcard
  exact eDomain.trans eTarget.symm

omit [DecidableEq F] in
/-- The subgroup geometry of one recursive step, from `exists_recursive_subgroup_geometry`,
indexed by `k` with `|L| = 2^k` instead of by the `ZMod 2`-dimension of `L`. For `k ≥ 7` there
are `L₀, L₁` with `L₀ ⊔ L₁ = L`, `L₀ ⊓ L₁ = ⊥`, `|L₀| = 2^(k/2)`, `|L₁| = 2^((k+1)/2)` and
`8 ∣ |L₁|`; elements `u ∉ L₀` and `v ∉ L₀ + ⟨u⟩` with `L₀₀ = L₀ + ⟨u⟩ + ⟨v⟩` of size
`2^(k/2 + 2)`; and an element `extra ∉ L₀₀`. Indexing by `k` keeps the child dimensions equal to
`rsRowDimension k` and `rsColumnDimension k`. -/
theorem exists_recursive_subgroup_geometry_of_card
    (L : AddSubgroup F) [Fintype L] (k : ℕ)
    (hcard : Fintype.card L = 2 ^ k) (hk : 7 ≤ k) :
    letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    letI : Algebra (ZMod 2) F := ZMod.algebra (R := F) 2
    ∃ (L0 L1 L00 : AddSubgroup F) (u v extra : F),
      L0 ⊔ L1 = L ∧
      L0 ⊓ L1 = ⊥ ∧
      Nat.card L0 = 2 ^ (k / 2) ∧
      Nat.card L1 = 2 ^ ((k + 1) / 2) ∧
      8 ∣ Nat.card L1 ∧
      Nat.card L00 = 2 ^ (k / 2 + 2) ∧
      L00 = L0 ⊔ AddSubgroup.closure ({u} : Set F) ⊔
        AddSubgroup.closure ({v} : Set F) ∧
      u ∉ L0 ∧
      v ∉ L0 ⊔ AddSubgroup.closure ({u} : Set F) ∧
      extra ∉ L00 := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let : Algebra (ZMod 2) F := ZMod.algebra (R := F) 2
  have hfinrank := finrank_zmodSubmodule_eq_of_card_eq_pow L k hcard
  have hkgeom : 7 ≤ Module.finrank (ZMod 2)
      (AddSubgroup.toZModSubmodule 2 L) := by
    simpa [hfinrank] using hk
  obtain ⟨L0, L1, L00, u, v, extra, hsup, hdisj, hcard0, hcard1,
    hdiv, hL00, hu, hv, hextra⟩ := exists_recursive_subgroup_geometry L hkgeom
  let : Fintype L0 := Fintype.ofFinite _
  let : Fintype L1 := Fintype.ofFinite _
  let : Fintype L00 := Fintype.ofFinite _
  have hcard0' : Nat.card L0 = 2 ^ (k / 2) := by
    calc
      Nat.card L0 = 2 ^ (Module.finrank (ZMod 2)
          (AddSubgroup.toZModSubmodule 2 L) / 2) := hcard0
      _ = 2 ^ (k / 2) := by rw [hfinrank]
  have hdim : Module.finrank (ZMod 2)
      (AddSubgroup.toZModSubmodule 2 L) -
        Module.finrank (ZMod 2) (AddSubgroup.toZModSubmodule 2 L) / 2 =
      (k + 1) / 2 := by
    rw [hfinrank]
    omega
  have hcard1' : Nat.card L1 = 2 ^ ((k + 1) / 2) := by
    calc
      Nat.card L1 = 2 ^ (Module.finrank (ZMod 2)
          (AddSubgroup.toZModSubmodule 2 L) -
            Module.finrank (ZMod 2) (AddSubgroup.toZModSubmodule 2 L) / 2) := hcard1
      _ = 2 ^ ((k + 1) / 2) := by rw [hdim]
  have hdiv' : 8 ∣ Nat.card L1 := hdiv
  have hcard0_card : Fintype.card L0 = 2 ^ (k / 2) :=
    Fintype.card_eq_nat_card.trans hcard0'
  have hcard00' : Nat.card L00 = 2 ^ (k / 2 + 2) := by
    calc
      Nat.card ↥L00 = Nat.card ↥(L0 ⊔ AddSubgroup.closure ({u} : Set F) ⊔
          AddSubgroup.closure ({v} : Set F)) := by rw [hL00]
      _ = 4 * Fintype.card L0 := by
        exact additiveSupTwoClosure_card_eq_four_mul L0 u v hu hv
      _ = 2 ^ (k / 2 + 2) := by
        rw [hcard0_card]
        rw [show 4 = 2 ^ 2 by norm_num, ← pow_add]
        ring_nf
  exact ⟨L0, L1, L00, u, v, extra, hsup, hdisj, hcard0', hcard1',
    hdiv', hcard00', hL00, hu, hv, hextra⟩

omit [Fintype F] [DecidableEq F] in
/-- If `L₀ ⊔ L₁ = L` is a direct sum and `8 ∣ |L₁|`, then `|L₀| · (|L₁| / 8) = |L| / 8`: the
degree of the one-step verifier's code is the family degree `|L| / 8`. -/
theorem rsParentDegree_eq_card_div_eight
    (L L0 L1 : AddSubgroup F) [Fintype L] [Fintype L0] [Fintype L1]
    [Fintype (↥(L0 ⊔ L1))]
    (hsup : L0 ⊔ L1 = L) (hdisj : L0 ⊓ L1 = ⊥)
    (hdiv : 8 ∣ Fintype.card L1) :
    Fintype.card L0 * (Fintype.card L1 / 8) = Fintype.card L / 8 := by
  have hsupCard : Fintype.card (↥(L0 ⊔ L1)) = Fintype.card L := by
    let e : (↥(L0 ⊔ L1)) ≃ L :=
      Equiv.cast (congrArg (fun H : AddSubgroup F => ↥H) hsup)
    exact Fintype.card_congr e
  have hcard : Fintype.card L = Fintype.card L0 * Fintype.card L1 := by
    calc
      Fintype.card L = Fintype.card (↥(L0 ⊔ L1)) := hsupCard.symm
      _ = Fintype.card (L0 × L1) :=
        (Fintype.card_congr (supEquiv L0 L1 hdisj)).symm
      _ = Fintype.card L0 * Fintype.card L1 := by simp
  calc
    Fintype.card L0 * (Fintype.card L1 / 8) =
        (Fintype.card L0 * Fintype.card L1) / 8 := by
          symm
          exact Nat.mul_div_assoc _ hdiv
    _ = Fintype.card L / 8 := by rw [hcard]

/-- The geometry of one recursive step on `L` with `|L| = 2^k`: subgroups `A = L₀` and `B = L₁`
with `A ⊕ B = L`, `C = L₀₀ = A + ⟨u0⟩ + ⟨v0⟩`, a point `extra ∉ C`, and the cardinality and
non-membership facts of `exists_recursive_subgroup_geometry_of_card`. -/
structure RecursiveGeometryData
    (L : AddSubgroup F) (k : ℕ) [Fintype L] where
  A : AddSubgroup F
  B : AddSubgroup F
  C : AddSubgroup F
  u0 : F
  v0 : F
  extra : F
  hsup : A ⊔ B = L
  hdisj : A ⊓ B = ⊥
  hcard0 : Nat.card A = 2 ^ (k / 2)
  hcard1 : Nat.card B = 2 ^ ((k + 1) / 2)
  hdiv : 8 ∣ Nat.card B
  hcard00 : Nat.card C = 2 ^ (k / 2 + 2)
  hL00 : C = A ⊔ AddSubgroup.closure ({u0} : Set F) ⊔
    AddSubgroup.closure ({v0} : Set F)
  hu : u0 ∉ A
  hv : v0 ∉ A ⊔ AddSubgroup.closure ({u0} : Set F)
  hextra : extra ∉ C

/-- The recursive geometry on `L` chosen from `exists_recursive_subgroup_geometry_of_card`, for
`|L| = 2^k` and `k ≥ 7`. -/
noncomputable def chooseRecursiveGeometry
    (L : AddSubgroup F) [Fintype L] (k : ℕ)
    (hcard : Fintype.card L = 2 ^ k) (hk : 7 ≤ k) :
    RecursiveGeometryData L k := by
  classical
  letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  letI : Algebra (ZMod 2) F := ZMod.algebra (R := F) 2
  have h := exists_recursive_subgroup_geometry_of_card L k hcard hk
  choose L0 L1 L00 u v extra hsup hdisj hcard0 hcard1 hdiv hcard00 hL00 hu hv
    hextra using h
  exact
    { A := L0
      B := L1
      C := L00
      u0 := u
      v0 := v
      extra := extra
      hsup := hsup
      hdisj := hdisj
      hcard0 := hcard0
      hcard1 := hcard1
      hdiv := hdiv
      hcard00 := hcard00
      hL00 := hL00
      hu := hu
      hv := hv
      hextra := hextra }

/-- The recursive Reed–Solomon PCPP verifier `VRS` of Proposition 6.9, defined by recursion on
`k` for `L` with `|L| = 2^k`. For `k ≤ 6` it is the base verifier `rsBaseVerifier64`, which reads
the whole word and has no proof. For `k ≥ 7` it chooses the geometry `chooseRecursiveGeometry`,
builds the row families (dimension `rsRowDimension k`) and the column family (dimension
`rsColumnDimension k`) recursively, brings their soundness curves and tapes to a common depth and
width, and applies the one-step verifier `structuredRecursiveBitTapePCPPVerifier`. The
proof-index type depends on the chosen geometry. -/
noncomputable def rsVerifierFamily
    (k : ℕ) (L : AddSubgroup F) [Fintype L]
    (hcard : Fintype.card L = 2 ^ k) :
    RSVerifierFamily k L := by
  by_cases hk : k ≤ 6
  · have hparentCard : (parentCoordinates L).card = 2 ^ k := by
      rw [parentCoordinates_card, hcard]
    have hcard64 : (parentCoordinates L).card ≤ 64 := by
      rw [hparentCard]
      calc
        2 ^ k ≤ 2 ^ 6 := by
          gcongr
        _ = 64 := by norm_num
    have hS : (parentCoordinates L).Nonempty := by
      refine ⟨parentCoordinateEquiv L (0 : L), ?_⟩
      exact (parentCoordinateEquiv L (0 : L)).property
    letI : Nonempty (parentCoordinates L) :=
      ⟨parentCoordinateEquiv L (0 : L)⟩
    let V0 := rsBaseVerifier64 (parentCoordinates L)
      ((parentCoordinates L).card / 8) hS hcard64
    have V0' : PCPPVerifier (Index := parentCoordinates L)
        (ProofIndex := PEmpty) 64 (structuredRecursiveBitTape 0)
        (reedSolomonCode (parentCoordinates L) ((parentCoordinates L).card / 8))
        (rsFamilySoundness k) := by
      exact pcppVerifier_weakenSoundness V0 (by
        intro δ x hδ
        by_cases hδpos : 0 < δ
        · calc
            rsFamilySoundness k δ = δ := by
              simp [rsFamilySoundness, hδpos,
                rsRecursionDepth_of_le_six k hk]
            _ ≤ distanceFromCode
                (reedSolomonCode (parentCoordinates L)
                  ((parentCoordinates L).card / 8)) x := hδ
            _ ≤ 1 := reedSolomon_distanceFromCode_le_one
              ((parentCoordinates L).card / 8) x
            _ = (if 0 < δ then 1 else 0) := by simp [hδpos]
        · simp [rsFamilySoundness, hδpos])
    refine
      { ProofIndex := PEmpty
        proofFintype := inferInstance
        proofDecidableEq := inferInstance
        proofIndexCard := by
          rw [rsProofSizeBound_of_le_six k hk]
          simp
        verifier := ?_ }
    have hparentEq : (parentCoordinates L).card = Fintype.card L :=
      parentCoordinates_card L
    rw [hparentEq] at V0'
    rw [rsRandomnessBitsBound_of_le_six k hk]
    exact V0'
  · have hk7 : 7 ≤ k := by omega
    letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    letI : Algebra (ZMod 2) F := ZMod.algebra (R := F) 2
    let geometry := chooseRecursiveGeometry L k hcard hk7
    let L0 := geometry.A
    let L1 := geometry.B
    let L00 := geometry.C
    let u := geometry.u0
    let v := geometry.v0
    let extra := geometry.extra
    have hsup : L0 ⊔ L1 = L := geometry.hsup
    have hdisj : L0 ⊓ L1 = ⊥ := geometry.hdisj
    have hcard0 : Nat.card L0 = 2 ^ (k / 2) := geometry.hcard0
    have hcard1 : Nat.card L1 = 2 ^ ((k + 1) / 2) := geometry.hcard1
    have hdiv : 8 ∣ Nat.card L1 := geometry.hdiv
    have hcard00 : Nat.card L00 = 2 ^ (k / 2 + 2) := geometry.hcard00
    have hL00 : L00 = L0 ⊔ AddSubgroup.closure ({u} : Set F) ⊔
        AddSubgroup.closure ({v} : Set F) := geometry.hL00
    have hu : u ∉ L0 := geometry.hu
    have hv : v ∉ L0 ⊔ AddSubgroup.closure ({u} : Set F) := geometry.hv
    have hextra : extra ∉ L00 := geometry.hextra
    letI : Fintype L0 := Fintype.ofFinite _
    letI : Fintype L1 := Fintype.ofFinite _
    letI : Fintype L00 := Fintype.ofFinite _
    letI : Fintype (↥(L0 ⊔ L1)) := Fintype.ofFinite _
    letI : Fintype (additiveVanishingPolynomialImage L0 L1) :=
      Fintype.ofFinite _
    have hcard0' : Fintype.card L0 = 2 ^ (k / 2) :=
      Fintype.card_eq_nat_card.trans hcard0
    have hcard1' : Fintype.card L1 = 2 ^ ((k + 1) / 2) :=
      Fintype.card_eq_nat_card.trans hcard1
    have hcard00' : Fintype.card L00 = 2 ^ (k / 2 + 2) :=
      Fintype.card_eq_nat_card.trans hcard00
    have hdiv' : 8 ∣ Fintype.card L1 := by
      rw [Fintype.card_eq_nat_card]
      exact hdiv
    have hrowCard : ∀ β : L1,
        Fintype.card (structuredRowSpace L00 extra β) =
          2 ^ rsRowDimension k := by
      intro β
      calc
        Fintype.card (structuredRowSpace L00 extra β) =
            8 * Fintype.card L0 :=
          structuredRowSpace_card_eq_eight_mul_card_L0
            L0 L1 L00 extra β u v hL00 hu hv hextra
        _ = 2 ^ (k / 2 + 3) := by
          rw [hcard0']
          calc
            8 * 2 ^ (k / 2) = 2 ^ 3 * 2 ^ (k / 2) := by norm_num
            _ = 2 ^ (3 + k / 2) := by rw [← pow_add]
            _ = 2 ^ (k / 2 + 3) := by congr 1; omega
        _ = 2 ^ rsRowDimension k := by rfl
    have himageCard : Fintype.card
        (additiveVanishingPolynomialImage L0 L1) =
        2 ^ rsColumnDimension k := by
      calc
        Fintype.card (additiveVanishingPolynomialImage L0 L1) =
            Nat.card (additiveVanishingPolynomialImage L0 L1) :=
          Fintype.card_eq_nat_card
        _ = Fintype.card L1 :=
          additiveVanishingPolynomialImage_card L0 L1 hdisj
        _ = 2 ^ ((k + 1) / 2) := hcard1'
        _ = 2 ^ rsColumnDimension k := by rfl
    have hL0le : L0 ≤ L00 := by
      rw [hL00]
      exact le_trans le_sup_left le_sup_left
    let rowFamily : ∀ β : L1,
        RSVerifierFamily (rsRowDimension k)
          (structuredRowSpace L00 extra β) := fun β =>
      rsVerifierFamily (rsRowDimension k)
        (structuredRowSpace L00 extra β) (hrowCard β)
    let columnFamily : RSVerifierFamily (rsColumnDimension k)
        (additiveVanishingPolynomialImage L0 L1) :=
      rsVerifierFamily (rsColumnDimension k)
        (additiveVanishingPolynomialImage L0 L1) himageCard
    let RowIndex : L1 → Type uF := fun β => (rowFamily β).ProofIndex
    let ColumnIndex : L00 → Type uF := fun _ => columnFamily.ProofIndex
    let rowFintype : ∀ β : L1, Fintype (RowIndex β) := fun β =>
      (rowFamily β).proofFintype
    let columnFintype : ∀ α : L00, Fintype (ColumnIndex α) := fun _ =>
      columnFamily.proofFintype
    let rowDecidableEq : ∀ β : L1, DecidableEq (RowIndex β) := fun β =>
      (rowFamily β).proofDecidableEq
    let columnDecidableEq : ∀ α : L00, DecidableEq (ColumnIndex α) := fun _ =>
      columnFamily.proofDecidableEq
    letI : ∀ β : L1, Fintype (RowIndex β) := rowFintype
    letI : ∀ α : L00, Fintype (ColumnIndex α) := columnFintype
    letI : ∀ β : L1, DecidableEq (RowIndex β) := rowDecidableEq
    letI : ∀ α : L00, DecidableEq (ColumnIndex α) := columnDecidableEq
    letI : Fintype columnFamily.ProofIndex := columnFamily.proofFintype
    letI : DecidableEq columnFamily.ProofIndex := columnFamily.proofDecidableEq
    let rowDepth := rsRecursionDepth (rsRowDimension k)
    let columnDepth := rsRecursionDepth (rsColumnDimension k)
    let commonDepth := max rowDepth columnDepth
    let κ : ℝ := (704 : ℝ) ^ commonDepth
    have hκ : 0 < κ := by positivity
    let commonChildBits := max
      (rsRandomnessBitsBound (rsRowDimension k))
      (rsRandomnessBitsBound (rsColumnDimension k))
    have hrowTape : rsRandomnessBitsBound (rsRowDimension k) ≤
        commonChildBits := le_max_left _ _
    have hcolumnTape : rsRandomnessBitsBound (rsColumnDimension k) ≤
        commonChildBits := le_max_right _ _
    have hrowDepth : rowDepth ≤ commonDepth := le_max_left _ _
    have hcolumnDepth : columnDepth ≤ commonDepth := le_max_right _ _
    have rowChild : ∀ β : L1,
        @PCPPVerifier (structuredRowCoordinates L0 L1 L00 extra β)
          (RowIndex β) F inferInstance inferInstance (rowFintype β)
          inferInstance inferInstance 64
          (structuredRecursiveBitTape commonChildBits) inferInstance
          (reedSolomonCode (structuredRowCoordinates L0 L1 L00 extra β)
            ((structuredRowCoordinates L0 L1 L00 extra β).card / 8))
          (fun t : ℝ => t / κ) := by
      intro β
      have Vchild := (rowFamily β).verifier
      have Vnormalized := pcppVerifier_weakenSoundness Vchild (by
        intro δ x hδ
        exact rsFamilySoundness_le_pow_normalization
          (rsRowDimension k) commonDepth hrowDepth δ)
      rw [← structuredRowCoordinates_eq_parentCoordinates
        L0 L1 L00 extra β] at Vnormalized
      have hrowCoordCard :
          (structuredRowCoordinates L0 L1 L00 extra β).card =
            Fintype.card (structuredRowSpace L00 extra β) := by
        rw [structuredRowCoordinates_card_eq_eight_mul_card_L0
          L0 L1 L00 extra β u v hL00 hu hv hextra,
          structuredRowSpace_card_eq_eight_mul_card_L0
            L0 L1 L00 extra β u v hL00 hu hv hextra]
      rw [hrowCoordCard]
      simpa [κ] using structuredRecursiveBitTapeVerifierLift hrowTape Vnormalized
    have columnChild : ∀ α : L00,
        @PCPPVerifier (structuredColumnCoordinates L0 L1)
          (ColumnIndex α) F inferInstance inferInstance (columnFintype α)
          inferInstance inferInstance 64
          (structuredRecursiveBitTape commonChildBits) inferInstance
          (reedSolomonCode (structuredColumnCoordinates L0 L1)
            ((structuredColumnCoordinates L0 L1).card / 8))
          (fun t : ℝ => t / κ) := by
      intro α
      have Vchild := columnFamily.verifier
      have Vnormalized := pcppVerifier_weakenSoundness Vchild (by
        intro δ x hδ
        exact rsFamilySoundness_le_pow_normalization
          (rsColumnDimension k) commonDepth hcolumnDepth δ)
      rw [← structuredColumnCoordinates_eq_parentCoordinates L0 L1] at Vnormalized
      have hcolumnCoordCard :
          (structuredColumnCoordinates L0 L1).card =
            Fintype.card (additiveVanishingPolynomialImage L0 L1) := by
        calc
          (structuredColumnCoordinates L0 L1).card = Fintype.card L1 :=
            structuredColumnCoordinates_card_eq_card_L1 L0 L1 hdisj
          _ = Nat.card (additiveVanishingPolynomialImage L0 L1) := by
            symm
            exact additiveVanishingPolynomialImage_card L0 L1 hdisj
          _ = Fintype.card (additiveVanishingPolynomialImage L0 L1) :=
            (Fintype.card_eq_nat_card).symm
      rw [hcolumnCoordCard]
      simpa [κ] using
        structuredRecursiveBitTapeVerifierLift hcolumnTape Vnormalized
    let childVerifiers : StructuredChildVerifiers L0 L1 L00 extra
        RowIndex ColumnIndex 64 (structuredRecursiveBitTape commonChildBits)
        (fun t : ℝ => t / κ) rowFintype columnFintype :=
      { row := rowChild
        column := columnChild }
    let e1 : (Fin ((k + 1) / 2) → ZMod 2) ≃ L1 :=
      binaryCoordinateEquiv (A := L1) ((k + 1) / 2) hcard1'
    let e00 : (Fin (k / 2 + 2) → ZMod 2) ≃ L00 :=
      binaryCoordinateEquiv (A := L00) (k / 2 + 2) hcard00'
    let er : (Fin (commonChildBits + 1) → ZMod 2) ≃
        structuredRecursiveBitTape commonChildBits :=
      binaryCoordinateEquiv (A := structuredRecursiveBitTape commonChildBits)
        (commonChildBits + 1) (structuredRecursiveBitTape_card commonChildBits)
    have hrowProofCard : ∀ β : L1,
        Fintype.card (RowIndex β) ≤ rsProofSizeBound (rsRowDimension k) := by
      intro β
      simpa [RowIndex, rowFintype] using (rowFamily β).proofIndexCard
    have hcolumnProofCard : ∀ α : L00,
        Fintype.card (ColumnIndex α) ≤ rsProofSizeBound (rsColumnDimension k) := by
      intro α
      simpa [ColumnIndex, columnFintype] using columnFamily.proofIndexCard
    have hr : (k + 1) / 2 + (commonChildBits + 1) ≤
        rsRandomnessBitsBound k := by
      rw [rsRandomnessBitsBound_of_gt_six k (by omega)]
      dsimp [commonChildBits]
      omega
    have hc : k / 2 + 2 + (commonChildBits + 1) ≤
        rsRandomnessBitsBound k := by
      rw [rsRandomnessBitsBound_of_gt_six k (by omega)]
      dsimp [commonChildBits]
      omega
    have Vstep := structuredRecursiveBitTapePCPPVerifier
      L0 L1 L00 extra hL0le hdisj u v hL00 hu hv hextra hdiv'
      RowIndex ColumnIndex 64 (structuredRecursiveBitTape commonChildBits)
      κ hκ ((k + 1) / 2) (k / 2 + 2) (commonChildBits + 1)
      (rsRandomnessBitsBound k) e1 e00 er hr hc childVerifiers
    have Vclipped : PCPPVerifier
        (Index := parentCoordinates (L0 ⊔ L1))
        (ProofIndex := structuredProofIndex L0 L1 L00 extra RowIndex ColumnIndex)
        64 (structuredRecursiveBitTape (rsRandomnessBitsBound k))
        (reedSolomonCode (parentCoordinates (L0 ⊔ L1))
          (Fintype.card L0 * (Fintype.card L1 / 8)))
        (rsFamilySoundness k) := by
      exact pcppVerifier_clipSoundness Vstep (by
        intro δ hδ
        have hdepth : rsRecursionDepth k = 1 + commonDepth := by
          rw [rsRecursionDepth_of_gt_six k hk7]
        have hden : (704 : ℝ) ^ rsRecursionDepth k = 704 * κ := by
          rw [hdepth]
          dsimp [κ]
          rw [show 1 + commonDepth = commonDepth + 1 by omega, pow_succ]
          ring
        rw [rsFamilySoundness, ite_eq_left hδ, hden]
      ) (by
        intro δ hδ
        simp [rsFamilySoundness, hδ])
    have hdegree := rsParentDegree_eq_card_div_eight
      L L0 L1 hsup hdisj hdiv'
    have hcoords : parentCoordinates (L0 ⊔ L1) = parentCoordinates L := by
      ext x
      constructor
      · intro hx
        rcases Finset.mem_image.mp hx with ⟨a, _, hax⟩
        refine Finset.mem_image.mpr ⟨⟨(a : F), ?_⟩, Finset.mem_univ _, hax⟩
        rw [← hsup]
        exact a.property
      · intro hx
        rcases Finset.mem_image.mp hx with ⟨a, _, hax⟩
        refine Finset.mem_image.mpr ⟨⟨(a : F), ?_⟩, Finset.mem_univ _, hax⟩
        rw [hsup]
        exact a.property
    rw [hdegree] at Vclipped
    rw [hcoords] at Vclipped
    refine
      { ProofIndex := structuredProofIndex L0 L1 L00 extra RowIndex ColumnIndex
        proofFintype := inferInstance
        proofDecidableEq := inferInstance
        proofIndexCard := structuredProofIndex_card_le_rsProofSizeBound_step
          k L0 L1 L00 extra RowIndex ColumnIndex hcard0' hcard1' hcard00'
          hL0le hdisj u v hL00 hu hv hextra hrowProofCard hcolumnProofCard
          (by omega)
        verifier := Vclipped }
termination_by k
decreasing_by
  · exact rsRowDimension_lt k (by omega)
  · exact rsColumnDimension_lt k (by omega)

end
end
end PCP.BenSassonSudan
