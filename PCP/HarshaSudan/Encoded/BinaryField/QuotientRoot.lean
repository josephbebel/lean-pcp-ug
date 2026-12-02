import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.RingTheory.AdjoinRoot

/-!
# Roots in binary extension fields

If `q` and `p` are irreducible over `ZMod 2` and `deg q` divides `deg p`, then `q` has a root in
the field `AdjoinRoot p` (`exists_root_of_natDegree_dvd`). This gives the root that embeds the
inner field into the outer field.
-/

namespace PCP.HarshaSudan
section
namespace BinaryPolynomial

open Polynomial

/-- If `q` and `p` are irreducible over `ZMod 2` and `q.natDegree ∣ p.natDegree`, then `q` has a
root in `AdjoinRoot p`. -/
theorem exists_root_of_natDegree_dvd
    (q p : Polynomial (ZMod 2))
    (hq : Irreducible q) (hp : Irreducible p)
    (hdiv : q.natDegree ∣ p.natDegree) :
    ∃ b : AdjoinRoot p, aeval b q = 0 := by
  have : Fact (Irreducible q) := ⟨hq⟩
  have : Fact (Irreducible p) := ⟨hp⟩
  have : Module.Finite (ZMod 2) (AdjoinRoot q) :=
    Module.Finite.of_basis (AdjoinRoot.powerBasis hq.ne_zero).basis
  have : Module.Finite (ZMod 2) (AdjoinRoot p) :=
    Module.Finite.of_basis (AdjoinRoot.powerBasis hp.ne_zero).basis
  have : Finite (AdjoinRoot q) := Module.finite_of_finite (ZMod 2)
  have : Finite (AdjoinRoot p) := Module.finite_of_finite (ZMod 2)
  have hfin : Module.finrank (ZMod 2) (AdjoinRoot q) ∣
      Module.finrank (ZMod 2) (AdjoinRoot p) := by
    rw [(AdjoinRoot.powerBasis hq.ne_zero).finrank, AdjoinRoot.powerBasis_dim,
      (AdjoinRoot.powerBasis hp.ne_zero).finrank, AdjoinRoot.powerBasis_dim]
    exact hdiv
  obtain ⟨f⟩ := FiniteField.nonempty_algHom_of_finrank_dvd hfin
  exact ⟨f (AdjoinRoot.root q), AdjoinRoot.aeval_algHom_eq_zero q f⟩

end BinaryPolynomial
end
end PCP.HarshaSudan
