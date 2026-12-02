import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.GroupTheory.OrderOfElement

/-!
# Existence of a primitive irreducible polynomial over the binary field

For every `e > 0` there is a monic irreducible polynomial of degree `e` over `GF(2)` whose root
generates the multiplicative group of the field it defines
(`exists_primitiveIrreduciblePolynomial`).
-/

namespace PCP.HarshaSudan
section

/-- A primitive irreducible modulus for the inner field in Proposition 23 of Harsha–Sudan. For
every `e > 0`, there is a monic irreducible polynomial over `GF(2)` of degree `e` whose root in
its adjoin-root field (which has `2^e` elements) has multiplicative order `2^e - 1`.

The proof chooses a generator of the unit group of `GaloisField 2 e` and takes its minimal
polynomial. Because the generator multiplicatively spans every nonzero field element, it is also a
primitive field element, so the minimal polynomial has degree `e`. Evaluation embeds the
adjoin-root field back into `GaloisField 2 e` and preserves the generator's order. The theorem is
used in `primitiveModulusSearch_spec`, which shows that the explicit search finds such a
polynomial. -/
theorem exists_primitiveIrreduciblePolynomial (e : ℕ) (he : 0 < e) :
    ∃ p : Polynomial (ZMod 2), p.Monic ∧ Irreducible p ∧ p.natDegree = e ∧
      Nat.card (AdjoinRoot p) = 2 ^ e ∧ orderOf (AdjoinRoot.root p) = 2 ^ e - 1 := by
  let E := GaloisField 2 e
  let F := ZMod 2
  let : Fintype E := Fintype.ofFinite E
  let : FiniteDimensional F E := inferInstance
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Eˣ)
  let K : IntermediateField F E := IntermediateField.adjoin F {(g : E)}
  have htop : K = (⊤ : IntermediateField F E) := by
    apply top_unique
    intro x hx
    by_cases hzero : x = 0
    · rw [hzero]
      exact K.zero_mem
    · obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.mp (hg (Units.mk0 x hzero))
      have hxeq : x = (g : E) ^ n := by
        norm_cast
        rw [hn, Units.val_mk0]
      rw [hxeq]
      have hgmem : (g : E) ∈ K := by
        simpa [K] using
          (IntermediateField.subset_adjoin F ({(g : E)} : Set E) (by simp))
      exact zpow_mem hgmem n
  let p : Polynomial F := minpoly F (g : E)
  have hgint : IsIntegral F (g : E) := Algebra.IsIntegral.isIntegral (g : E)
  have hpmonic : p.Monic := minpoly.monic hgint
  have hpirr : Irreducible p := minpoly.irreducible hgint
  have hfin : Module.finrank F E = e := by
    dsimp [F, E]
    exact GaloisField.finrank 2 he.ne'
  have hpdeg : p.natDegree = e := by
    have hdegfull : p.natDegree = Module.finrank F E := by
      apply (Field.primitive_element_iff_minpoly_natDegree_eq F (g : E)).mp
      simpa [p, K] using htop
    exact hdegfull.trans hfin
  let : Fact (Irreducible p) := ⟨hpirr⟩
  have hp0 : p ≠ 0 := hpmonic.ne_zero
  let : Fintype (AdjoinRoot p) :=
    Module.fintypeOfFintype (AdjoinRoot.powerBasis hp0).basis
  have hfinRoot : Module.finrank F (AdjoinRoot p) = e := by
    rw [(AdjoinRoot.powerBasis hp0).finrank, AdjoinRoot.powerBasis_dim, hpdeg]
  have hcardRoot : Nat.card (AdjoinRoot p) = 2 ^ e := by
    rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := F), hfinRoot]
    norm_num [F]
  have hroot : Polynomial.eval₂ (algebraMap F E) (g : E) p = 0 := by
    rw [← Polynomial.aeval_def]
    exact minpoly.aeval F (g : E)
  let lift : AdjoinRoot p →+* E :=
    AdjoinRoot.lift (algebraMap F E) (g : E) hroot
  have hliftRoot : lift (AdjoinRoot.root p) = (g : E) := by
    exact AdjoinRoot.lift_root hroot
  have hliftInj : Function.Injective lift := RingHom.injective lift
  have horderLift :
      orderOf (lift (AdjoinRoot.root p)) = orderOf (AdjoinRoot.root p) :=
    orderOf_injective lift.toMonoidHom hliftInj _
  have horderUnit : orderOf g = 2 ^ e - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_units,
      GaloisField.card 2 e he.ne']
  have horderVal : orderOf (g : E) = orderOf g :=
    orderOf_injective (Units.coeHom E) Units.coeHom_injective g
  have horderRoot : orderOf (AdjoinRoot.root p) = 2 ^ e - 1 := by
    rw [← horderLift, hliftRoot, horderVal, horderUnit]
  exact ⟨p, hpmonic, hpirr, hpdeg, hcardRoot, horderRoot⟩

end
end PCP.HarshaSudan
