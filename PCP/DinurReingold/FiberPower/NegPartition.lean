import PCP.DinurReingold.FiberPower.Basic
import PCP.DinurReingold.FiberPower.GaussBound
import PCP.DinurReingold.FiberPower.FieldChoice
import Mathlib

/-!
# A `NegPartition` from multiplicative cosets of a Galois field

`PCP.DinurReingold.FiberSeparatedPower.NegPartition Fib Cos` is the finite-field input of the
fiber-separated-power construction: a partition of `Fib \ {0}` into `Cos`-indexed blocks, freely
permuted by negation. This file builds an instance of it, with `Fib` the additive group of a
Galois field `F_q` (`q` a prime power) and `Cos` the set of multiplicative cosets of the
order-`d` subgroup of `F_q^×`, using:

* `PCP.DinurReingold.unitsCoset` / `PCP.DinurReingold.mem_unitsCoset` /
  `PCP.DinurReingold.mem_unitsCoset_iff_mem_rootsOfUnity` / `PCP.DinurReingold.card_unitsCoset`
  (`PCP.DinurReingold.FiberPower.GaussBound`) for the coset combinatorics of `Fˣ`, and
* `PCP.DinurReingold.FiberFieldChoice.exists_field_with_valuation`
  (`PCP.DinurReingold.FiberPower.FieldChoice`) for the explicit field `q = 3 ^ (2 ^ (3t-2))` with
  `K := 8 ^ t = 2 ^ (3t)` dividing `q - 1` with an *odd* quotient `d`.

Since `q` is a proper prime power, the field of order `q` is Mathlib's
`GaloisField 3 a` (the splitting field of `X ^ 3 ^ a - X` over `ZMod 3`), not `ZMod q`.

## Main results

* `PCP.DinurReingold.FiberNegPartition.cosetNegPartition`: for a finite field `F` and odd `d`
  with `(-1 : F) ≠ 1`, the cosets of `{u : Fˣ | u ^ d = 1}` form a
  `NegPartition F (Fˣ ⧸ subgroupH d)`.
* `PCP.DinurReingold.FiberNegPartition.card_cosetType`: `Fintype.card (Fˣ ⧸ subgroupH d) = K`
  when `K ∣ Fintype.card F - 1` and `d = (Fintype.card F - 1) / K`.
* `PCP.DinurReingold.FiberNegPartition.exists_negPartition`: the existence theorem at the
  field `Fib t := GaloisField 3 (2 ^ (3t-2))`, for every `t ≥ 1`.
-/

namespace PCP.DinurReingold
section
namespace FiberNegPartition

open scoped Classical

noncomputable section

/-! ## Part 1: the generic coset construction

For a finite field `F` and `d : ℕ`, `subgroupH d := rootsOfUnity d F` is the subgroup
`H = {u : Fˣ | u ^ d = 1}` (of order `d`, whenever `d ∣ Fintype.card F - 1`), matching the
subgroup `unitsCoset d a` is a coset of (`unitsCoset d a = a • H` as a `Finset`). `CosetType d`
is the quotient group `Fˣ ⧸ subgroupH d`; the `NegPartition` is built by transporting
`unitsCoset`/`Units.val` along this quotient. -/

section CosetNegPartition

variable {F : Type*} [Field F] [Fintype F]

/-- The subgroup `H = {u : Fˣ | u ^ d = 1}` of `d`-th roots of unity, whose cosets
`unitsCoset d a` (`PCP.DinurReingold.unitsCoset`) index the fiber partition. -/
abbrev subgroupH (d : ℕ) : Subgroup Fˣ := rootsOfUnity d F

/-- The coset space `Fˣ ⧸ H`, as a quotient group (so that `unitsCoset d` descends to
a well-defined function of the coset, by `unitsCoset_congr` below). -/
abbrev CosetType (d : ℕ) : Type _ := Fˣ ⧸ (subgroupH (F := F) d)

/-- `unitsCoset d` only depends on the coset of its second argument: `a` and `b` give the same
block `a • H = b • H` whenever `a⁻¹ * b ∈ H`. This is what makes `cosetPart` below well-defined
on `CosetType d`, i.e. on cosets rather than on representatives. -/
theorem unitsCoset_congr {d : ℕ} {a b : Fˣ}
    (hab : QuotientGroup.leftRel (subgroupH (F := F) d) a b) :
    unitsCoset d a = unitsCoset d b := by
  rw [QuotientGroup.leftRel_apply] at hab
  ext u
  rw [mem_unitsCoset, mem_unitsCoset]
  have h1 : a⁻¹ * u ∈ subgroupH (F := F) d ↔ b⁻¹ * u ∈ subgroupH (F := F) d := by
    constructor
    · intro h
      have key : b⁻¹ * u = (a⁻¹ * b)⁻¹ * (a⁻¹ * u) := by group
      rw [key]
      exact (subgroupH (F := F) d).mul_mem ((subgroupH (F := F) d).inv_mem hab) h
    · intro h
      have key : a⁻¹ * u = (a⁻¹ * b) * (b⁻¹ * u) := by group
      rw [key]
      exact (subgroupH (F := F) d).mul_mem hab h
  simpa [mem_rootsOfUnity, subgroupH] using h1

/-- **Equivariance of `unitsCoset` for negation.** The coset `(-a) • H` is exactly the
pointwise negation of `a • H`; this holds unconditionally (no oddness of `d` needed) since
negation is translation by the unit `-1`. -/
theorem unitsCoset_neg (d : ℕ) (a : Fˣ) :
    unitsCoset d (-a) = (unitsCoset d a).image (fun u => -u) := by
  ext u
  simp only [mem_unitsCoset, Finset.mem_image, inv_neg, neg_mul]
  constructor
  · intro h
    exact ⟨-u, by rw [mul_neg]; exact h, neg_neg u⟩
  · rintro ⟨v, hv, rfl⟩
    rw [mul_neg, neg_neg]
    exact hv

omit [Fintype F] in
/-- Negation of units respects the `leftRel` equivalence, so it descends to the quotient
`CosetType d`. -/
theorem leftRel_neg {d : ℕ} {a b : Fˣ} (hab : QuotientGroup.leftRel (subgroupH (F := F) d) a b) :
    QuotientGroup.leftRel (subgroupH (F := F) d) (-a) (-b) := by
  rw [QuotientGroup.leftRel_apply] at hab ⊢
  rw [inv_neg, neg_mul_neg]
  exact hab

/-- The index-level negation `c ↦ -c` on cosets. -/
noncomputable def cosetNegIdx (d : ℕ) (c : CosetType (F := F) d) : CosetType (F := F) d :=
  Quotient.map' (fun a : Fˣ => -a) (fun _ _ hab => leftRel_neg hab) c

omit [Fintype F] in
theorem cosetNegIdx_mk (d : ℕ) (a : Fˣ) :
    cosetNegIdx (F := F) d (⟦a⟧ : CosetType (F := F) d) = ⟦-a⟧ := rfl

omit [Fintype F] in
theorem cosetNegIdx_involutive (d : ℕ) : Function.Involutive (cosetNegIdx (F := F) d) := by
  intro c
  induction c using Quotient.inductionOn with
  | h a => rw [cosetNegIdx_mk, cosetNegIdx_mk, neg_neg]

omit [Fintype F] in
/-- **No fixed points, for odd `d` and odd characteristic.** If `negIdx c = c` for `c = mk a`,
then `a⁻¹ * (-a) = -1 ∈ H`, so `(-1) ^ d = 1`; since `d` is odd, `(-1) ^ d = -1`, forcing
`(-1 : F) = 1`, which is exactly the excluded hypothesis `hchar`. -/
theorem cosetNegIdx_ne_self (d : ℕ) (hd : Odd d) (hchar : (-1 : F) ≠ 1)
    (c : CosetType (F := F) d) : cosetNegIdx d c ≠ c := by
  induction c using Quotient.inductionOn with
  | h a =>
    rw [cosetNegIdx_mk]
    intro hEq
    have hrel : QuotientGroup.leftRel (subgroupH (F := F) d) a (-a) := Quotient.exact hEq.symm
    rw [QuotientGroup.leftRel_apply] at hrel
    have heq : a⁻¹ * (-a) = -1 := by rw [mul_neg, inv_mul_cancel]
    rw [heq] at hrel
    have hmem : (-1 : Fˣ) ∈ subgroupH (F := F) d := hrel
    have hpow : (-1 : Fˣ) ^ d = 1 := hmem
    have hneg : (-1 : Fˣ) ^ d = -1 := Odd.neg_one_pow hd
    rw [hneg] at hpow
    have hval : ((-1 : Fˣ) : F) = ((1 : Fˣ) : F) := congrArg _ hpow
    simp at hval
    exact hchar hval

/-- The block attached to a coset: the image in `F` of the coset `unitsCoset d a`, for any
representative `a`. Well-defined by `unitsCoset_congr`. -/
noncomputable def cosetPart (d : ℕ) (c : CosetType (F := F) d) : Finset F :=
  Quotient.liftOn c (fun a => (unitsCoset d a).image (Units.val))
    (fun a b hab => by congr 1; exact unitsCoset_congr hab)

theorem cosetPart_mk (d : ℕ) (a : Fˣ) :
    cosetPart (F := F) d (⟦a⟧ : CosetType (F := F) d) = (unitsCoset d a).image Units.val := rfl

/-- **Equivariance `C_{-c} = -C_c`.** -/
theorem cosetPart_negIdx (d : ℕ) (c : CosetType (F := F) d) :
    cosetPart d (cosetNegIdx d c) = (cosetPart d c).image (fun h => -h) := by
  induction c using Quotient.inductionOn with
  | h a =>
    rw [cosetNegIdx_mk, cosetPart_mk, cosetPart_mk, unitsCoset_neg, Finset.image_image,
      Finset.image_image]
    apply Finset.image_congr
    intro u _
    simp [Units.val_neg]

/-- Blocks avoid `0`: every element is the value of some unit. -/
theorem cosetPart_ne_zero (d : ℕ) {c : CosetType (F := F) d} {h : F} (hh : h ∈ cosetPart d c) :
    h ≠ 0 := by
  induction c using Quotient.inductionOn with
  | h a =>
    rw [cosetPart_mk] at hh
    obtain ⟨u, -, rfl⟩ := Finset.mem_image.mp hh
    exact u.ne_zero

/-- **The blocks partition `F \ {0}`.** Existence: `h ≠ 0` gives a unit `hu`, whose class
`⟦hu⟧` has `h ∈ cosetPart d ⟦hu⟧` since `hu ∈ unitsCoset d hu` (`d`-th root condition trivially
holds for `a⁻¹ * a = 1`). Uniqueness: if `h ∈ cosetPart d c` for `c = ⟦a⟧`, the witnessing unit
must equal `hu` (values agree, `Units.val` is injective), so `a` and `hu` generate the same
coset. -/
theorem cosetPart_existsUnique_mem (d : ℕ) {h : F} (hh : h ≠ 0) :
    ∃! c : CosetType (F := F) d, h ∈ cosetPart d c := by
  have hu : IsUnit h := isUnit_iff_ne_zero.mpr hh
  set hunit := hu.unit with hunit_def
  refine ⟨(⟦hunit⟧ : CosetType (F := F) d), ?_, ?_⟩
  · dsimp only
    rw [cosetPart_mk]
    have hmem : hunit ∈ unitsCoset d hunit := by
      rw [mem_unitsCoset, inv_mul_cancel, one_pow]
    have hval : (hunit : F) = h := hu.unit_spec
    rw [← hval]
    exact Finset.mem_image_of_mem _ hmem
  · intro c hc
    induction c using Quotient.inductionOn with
    | h a =>
      rw [cosetPart_mk] at hc
      obtain ⟨u, hu2, hueq⟩ := Finset.mem_image.mp hc
      have huu : u = hunit := by
        apply Units.ext
        rw [hueq, hunit_def]
        exact hu.unit_spec.symm
      rw [huu] at hu2
      have hrel : (a⁻¹ * hunit) ^ d = 1 := mem_unitsCoset.mp hu2
      have hrel2 : QuotientGroup.leftRel (subgroupH (F := F) d) a hunit := by
        rw [QuotientGroup.leftRel_apply]; exact hrel
      exact Quotient.sound hrel2


/-- **Main generic construction.** For a finite field `F`, an odd `d`, and `(-1:F) ≠ 1`, the
cosets of `H = {u : Fˣ | u ^ d = 1}` supply a `NegPartition F (Fˣ ⧸ H)`. -/
noncomputable def cosetNegPartition (d : ℕ) (hd : Odd d) (hchar : (-1 : F) ≠ 1) :
    FiberSeparatedPower.NegPartition F (CosetType (F := F) d) where
  part := cosetPart d
  ne_zero := cosetPart_ne_zero d
  existsUnique_mem := fun _ hh => cosetPart_existsUnique_mem d hh
  negIdx := cosetNegIdx d
  negIdx_involutive := cosetNegIdx_involutive d
  negIdx_ne_self := cosetNegIdx_ne_self d hd hchar
  part_negIdx := cosetPart_negIdx d

/-- **Cardinality of the coset space.** `Fintype.card (Fˣ ⧸ H) = K` whenever
`K ∣ Fintype.card F - 1` and `d = (Fintype.card F - 1)/K`: by Lagrange,
`Nat.card Fˣ = Nat.card (Fˣ ⧸ H) * Nat.card H`, and `Nat.card H = d` (via `card_unitsCoset`,
identifying `H`'s carrier with the coset `unitsCoset d 1`). -/
theorem card_cosetType {K : ℕ} (hK : 0 < K) (hKdvd : K ∣ Fintype.card F - 1) :
    Fintype.card (CosetType (F := F) ((Fintype.card F - 1) / K)) = K := by
  set d := (Fintype.card F - 1) / K with hd
  have hcard : Nat.card Fˣ
      = Nat.card (CosetType (F := F) d) * Nat.card (subgroupH (F := F) d) :=
    Subgroup.card_eq_card_quotient_mul_card_subgroup _
  have hHcard : Nat.card (subgroupH (F := F) d) = d := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype (fun u : Fˣ => u ∈ subgroupH (F := F) d)]
    have heq : Finset.univ.filter (fun u : Fˣ => u ∈ subgroupH (F := F) d) = unitsCoset d 1 := by
      ext u; simp [mem_unitsCoset, subgroupH, mem_rootsOfUnity]
    rw [heq]
    exact card_unitsCoset hK hKdvd 1
  rw [hHcard] at hcard
  have hFxcard : Nat.card Fˣ = Fintype.card F - 1 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_units]
  rw [hFxcard] at hcard
  have hdpos : 0 < d := Nat.div_pos
    (Nat.le_of_dvd (by have := Fintype.one_lt_card (α := F); omega) hKdvd) hK
  have hKd : K * d = Fintype.card F - 1 := by rw [hd]; exact Nat.mul_div_cancel' hKdvd
  have hQcard : Fintype.card (CosetType (F := F) d) = Nat.card (CosetType (F := F) d) := by
    rw [Nat.card_eq_fintype_card]
  rw [hQcard]
  exact Nat.eq_of_mul_eq_mul_right hdpos (hcard.symm.trans hKd.symm)

end CosetNegPartition

/-! ## Part 2: instantiation at the explicit field from `FiberFieldChoice`

`FiberFieldChoice.exists_field_with_valuation t ht` supplies, for `t ≥ 1`, a field size
`q = 3 ^ (2 ^ (3t-2))` with `K := 2 ^ (3t) = 8 ^ t` dividing `q - 1` with odd quotient. Since
`q` is generally a prime power, the field of order `q` is `GaloisField 3 (2 ^ (3t-2))`. -/

section Instantiation

/-- The Galois-field exponent for word-length `t`: `a = 2 ^ (3t - 2)`, so that
`q = 3 ^ a = 3 ^ (2 ^ (3t-2))` matches `FiberFieldChoice.exists_field_with_valuation`. -/
def galoisExp (t : ℕ) : ℕ := 2 ^ (3 * t - 2)

/-- The finite field `F_q` with `q = 3 ^ (2 ^ (3t-2))` elements, as a Galois field. This is
*not* `ZMod q`: for `t ≥ 1` the exponent `2^(3t-2) > 1`, so `q` is a proper prime power rather
than a prime, and `ZMod q` (the ring `ℤ/qℤ`) would not even be a field. `GaloisField 3 a` is
Mathlib's splitting-field construction, which is a field of order `3 ^ a` for every `a`. It is an
`abbrev`, so the `Field`, `CharP _ 3` and `AddCommGroup` instances of `GaloisField` apply. -/
abbrev Fib (t : ℕ) : Type := GaloisField 3 (galoisExp t)

noncomputable instance instFintypeFib (t : ℕ) : Fintype (Fib t) := Fintype.ofFinite _
noncomputable instance instDecidableEqFib (t : ℕ) : DecidableEq (Fib t) := Classical.decEq _

theorem card_Fib (t : ℕ) : Fintype.card (Fib t) = 3 ^ galoisExp t := by
  have hne : galoisExp t ≠ 0 := by unfold galoisExp; positivity
  have h := GaloisField.card 3 (galoisExp t) hne
  rw [← Nat.card_eq_fintype_card]
  exact h

/-- `Fib t` has characteristic `3`, so (being of characteristic `> 2`) `-1 ≠ 1` in it, the
hypothesis `hchar` of `cosetNegIdx_ne_self`. -/
theorem neg_one_ne_one_Fib (t : ℕ) : (-1 : Fib t) ≠ 1 := by
  have : Fact (2 < 3) := ⟨by norm_num⟩
  exact CharP.neg_one_ne_one (Fib t) 3

/-- For every `t ≥ 1` there is a finite abelian group `Fib` (the additive group of the Galois
field of size `3 ^ (2 ^ (3t-2))`) together with a finite index type `Cos` of size `8 ^ t`
(matching the `K = 8^t` words of length `t` over the 8 generators of the lifted
Margulis–Gabber–Galil graph) and a `NegPartition Fib Cos`, the finite-field input of
`FiberSeparatedPower.exists_fiber_separated_power`. -/
theorem exists_negPartition (t : ℕ) (ht : 1 ≤ t) :
    ∃ (Fib Cos : Type) (_ : Fintype Fib) (_ : DecidableEq Fib) (_ : AddCommGroup Fib)
      (_ : Fintype Cos) (_ : FiberSeparatedPower.NegPartition Fib Cos),
      Fintype.card Fib = 3 ^ (2 ^ (3 * t - 2)) ∧ Fintype.card Cos = 8 ^ t := by
  classical
  obtain ⟨q, -, hq, hdvd, hodd⟩ := FiberFieldChoice.exists_field_with_valuation t ht
  set K := 2 ^ (3 * t) with hK_def
  have hK8 : K = 8 ^ t := by
    rw [hK_def, show (8 : ℕ) = 2 ^ 3 from rfl, ← pow_mul, Nat.mul_comm]
  have hcardF : Fintype.card (Fib t) = q := by rw [card_Fib]; exact hq.symm ▸ rfl
  have hKdvd : K ∣ Fintype.card (Fib t) - 1 := by rw [hcardF]; exact hdvd
  have hKpos : 0 < K := by positivity
  have hoddD : Odd ((Fintype.card (Fib t) - 1) / K) := by rw [hcardF]; exact hodd
  refine ⟨Fib t, CosetType (F := Fib t) ((Fintype.card (Fib t) - 1) / K), inferInstance,
    inferInstance, inferInstance, inferInstance,
    cosetNegPartition ((Fintype.card (Fib t) - 1) / K) hoddD (neg_one_ne_one_Fib t),
    ?_, card_cosetType hKpos hKdvd |>.trans hK8⟩
  rw [card_Fib]
  rfl

end Instantiation

end

end FiberNegPartition
end
end PCP.DinurReingold
