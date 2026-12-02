import PCP.BGHSV05.CSP.FixedAffine
import PCP.BenSassonSudan.DeBruijn.Embedding

namespace PCP.BGHSV05
section

noncomputable section

open PCP.BGHSV05.FixedAffineEmbedding
open PCP.BenSassonSudan

local instance : Fact (Nat.Prime 2) := ⟨by norm_num⟩

/-! # The low-power carrier

The characteristic-two subspace of `GF(2)[X]/(q)` that carries the vertices of the univariate
construction.

The first `d` powers of the quotient-field generator span a `d`-dimensional subspace
(`lowPowerBasis`, `lowPower_card`). The affine embedding uses representatives of degree at most
`s + k`, so its vertices lie in this carrier for `d = s + k + 1` (`affineVertex_mem_lowPower`);
one additional generator power `α ^ e` supplies the disjoint translate used by the color test
(`affineVertex_ne_rootPow_add_affineVertex`).
-/

/-- The `GF(2)`-span of the first `d` powers `1, α, …, α ^ (d - 1)` of the root `α` of `q`. -/
def lowPowerSubmodule (q : Polynomial (ZMod 2)) (d : ℕ) :
    Submodule (ZMod 2) (AdjoinRoot q) :=
  Submodule.span (ZMod 2)
    (Set.range fun i : Fin d => (AdjoinRoot.root q) ^ (i : ℕ))

theorem lowPower_linearIndependent
    {q : Polynomial (ZMod 2)} (hq : q.Monic) {d : ℕ}
    (hd : d ≤ q.natDegree) :
    LinearIndependent (ZMod 2)
      (fun i : Fin d => (AdjoinRoot.root q) ^ (i : ℕ)) := by
  let : CommRing (ZMod 2) := (inferInstance : Field (ZMod 2)).toCommRing
  let pb := @AdjoinRoot.powerBasis' (ZMod 2) _ q hq
  let e : Fin d → Fin pb.dim := fun i =>
    ⟨i.val, by simpa [pb] using lt_of_lt_of_le i.isLt hd⟩
  have he : Function.Injective e := by
    intro i j hij
    apply Fin.ext
    simpa [e] using congrArg Fin.val hij
  have hli := pb.basis.linearIndependent.comp e he
  rw [linearIndependent_iff_injective_finsuppLinearCombination]
  intro a b hab
  apply hli
  rw [Finsupp.linearCombination_apply, Finsupp.linearCombination_apply]
  simp only [Function.comp_apply]
  simp_rw [pb.basis_eq_pow]
  change
    (a.sum (fun i c => c • (AdjoinRoot.root q) ^ (i : ℕ))) =
      b.sum (fun i c => c • (AdjoinRoot.root q) ^ (i : ℕ))
  simpa [Finsupp.linearCombination_apply] using hab

/-- The basis `1, α, …, α ^ (d - 1)` of `lowPowerSubmodule q d`, for monic `q` of degree at least
`d`. -/
def lowPowerBasis
    {q : Polynomial (ZMod 2)} (hq : q.Monic) (d : ℕ)
    (hd : d ≤ q.natDegree) :
    Module.Basis (Fin d) (ZMod 2) (lowPowerSubmodule q d) :=
  Module.Basis.span (lowPower_linearIndependent hq hd)

theorem mk_mem_lowPower
    {q : Polynomial (ZMod 2)} {d : ℕ} (hd : d ≠ 0)
    {p : Polynomial (ZMod 2)} (hp : p.natDegree < d) :
    AdjoinRoot.mk q p ∈ lowPowerSubmodule q d := by
  rw [lowPowerSubmodule]
  rw [PowerBasis.mem_span_pow hd]
  exact ⟨p, hp, (AdjoinRoot.aeval_eq p).symm⟩

theorem root_pow_mem_lowPower
    {q : Polynomial (ZMod 2)} {d n : ℕ} (hd : n < d) :
    (AdjoinRoot.root q) ^ n ∈ lowPowerSubmodule q d := by
  apply Submodule.subset_span
  exact ⟨⟨n, hd⟩, rfl⟩

theorem lowPower_mono
    {q : Polynomial (ZMod 2)} {d e : ℕ} (hde : d ≤ e) :
    lowPowerSubmodule q d ≤ lowPowerSubmodule q e := by
  rw [lowPowerSubmodule, lowPowerSubmodule]
  apply Submodule.span_mono
  rintro _ ⟨i, rfl⟩
  exact ⟨⟨i.val, lt_of_lt_of_le i.isLt hde⟩, rfl⟩

theorem lowPower_card
    {q : Polynomial (ZMod 2)} (hq : q.Monic) {d : ℕ}
    (hd : d ≤ q.natDegree) [Fintype (AdjoinRoot q)]
    [Fintype (lowPowerSubmodule q d)] :
    Fintype.card (lowPowerSubmodule q d) = 2 ^ d := by
  let bs := lowPowerBasis hq d hd
  have hfinrank : Module.finrank (ZMod 2) (lowPowerSubmodule q d) = d := by
    simpa [bs] using Module.finrank_eq_card_basis bs
  rw [Module.card_eq_pow_finrank (K := ZMod 2)
    (V := lowPowerSubmodule q d), hfinrank]
  norm_num

theorem quotientRepresentative_natDegree_le
    {s k : ℕ} {S : Polynomial (ZMod 2)}
    (hS : S.Monic) (hSdeg : S.natDegree = s) (hs : 0 < s)
    (w : Fin k → Bool) (i : ℕ) :
    (quotientRepresentative (s := s) S w i).natDegree ≤ s + k := by
  apply (Polynomial.natDegree_add_le _ _).trans
  apply max_le
  · exact wordPolynomial_natDegree_le w
  · have hrem := wordRemainder_natDegree_lt hS hSdeg hs i
    omega

theorem deBruijnFieldEmbedding_mem_lowPower
    {s k : ℕ} {S q : Polynomial (ZMod 2)}
    (hS : S.Monic) (hSdeg : S.natDegree = s) (hs : 0 < s)
    (w : Fin k → Bool) (i : ℕ) :
    deBruijnFieldEmbedding (s := s) S q w i ∈
      lowPowerSubmodule q (s + k + 1) := by
  unfold deBruijnFieldEmbedding
  apply mk_mem_lowPower (by omega)
  exact (quotientRepresentative_natDegree_le hS hSdeg hs w i).trans_lt (by omega)

/-- Every vertex of the fixed affine embedding lies in the carrier of the first `s + k + 1`
powers. -/
theorem affineVertex_mem_lowPower
    {s k l : ℕ} {S q : Polynomial (ZMod 2)}
    [Fact (Irreducible q)]
    (hS : S.Monic) (hSdeg : S.natDegree = s) (hs : 0 < s)
    (frame : Fin l → (Fin k → Bool) → (Fin k → Bool))
    (v : DeBruijnVertex k l) :
    FixedAffineEmbedding.vertexEmbed (s := s) frame S q v ∈
      lowPowerSubmodule q (s + k + 1) := by
  unfold FixedAffineEmbedding.vertexEmbed
  exact deBruijnFieldEmbedding_mem_lowPower hS hSdeg hs
    (frame v.1 v.2) v.1.val

/-- The translate by `α ^ e`, for `s + k + 1 ≤ e < deg q`, is disjoint from the embedded vertex
set: no embedded vertex equals `α ^ e` plus another embedded vertex. -/
theorem affineVertex_ne_rootPow_add_affineVertex
    {s k l e : ℕ} {S q : Polynomial (ZMod 2)}
    (hS : S.Monic) (hSdeg : S.natDegree = s) (hs : 0 < s)
    (hq : q.Monic) (he : s + k + 1 ≤ e) (heq : e < q.natDegree)
    (frame : Fin l → (Fin k → Bool) → (Fin k → Bool))
    (u v : DeBruijnVertex k l) :
    FixedAffineEmbedding.vertexEmbed (s := s) frame S q u ≠
      (AdjoinRoot.root q) ^ e +
        FixedAffineEmbedding.vertexEmbed (s := s) frame S q v := by
  intro huv
  let pu := quotientRepresentative (s := s) S (frame u.1 u.2) u.1.val
  let pv := quotientRepresentative (s := s) S (frame v.1 v.2) v.1.val
  let g : Polynomial (ZMod 2) := Polynomial.X ^ e + pv + pu
  have hpu : pu.natDegree ≤ s + k := by
    exact quotientRepresentative_natDegree_le hS hSdeg hs
      (frame u.1 u.2) u.1.val
  have hpv : pv.natDegree ≤ s + k := by
    exact quotientRepresentative_natDegree_le hS hSdeg hs
      (frame v.1 v.2) v.1.val
  have hpu_lt : pu.natDegree < e := lt_of_le_of_lt hpu (by omega)
  have hpv_lt : pv.natDegree < e := lt_of_le_of_lt hpv (by omega)
  have hgdeg : g.natDegree ≤ e := by
    have hsum : (Polynomial.X ^ e + pv).natDegree ≤ e := by
      apply (Polynomial.natDegree_add_le _ _).trans
      exact max_le (by simp) (hpv.trans (by omega))
    dsimp [g]
    apply (Polynomial.natDegree_add_le _ _).trans
    exact max_le hsum (hpu.trans (by omega))
  have hg0 : g ≠ 0 := by
    intro hzero
    have hc := congrArg (fun p : Polynomial (ZMod 2) => p.coeff e) hzero
    simp [g, Polynomial.coeff_add, Polynomial.coeff_X_pow,
      Polynomial.coeff_eq_zero_of_natDegree_lt hpu_lt,
      Polynomial.coeff_eq_zero_of_natDegree_lt hpv_lt] at hc
  have hmk : AdjoinRoot.mk q g = 0 := by
    have hroot : (AdjoinRoot.root q) ^ e = AdjoinRoot.mk q (Polynomial.X ^ e) := by
      rw [← AdjoinRoot.mk_X, map_pow]
    change AdjoinRoot.mk q pu =
      (AdjoinRoot.root q) ^ e + AdjoinRoot.mk q pv at huv
    rw [hroot] at huv
    change AdjoinRoot.mk q pu =
      AdjoinRoot.mk q (Polynomial.X ^ e) + AdjoinRoot.mk q pv at huv
    change AdjoinRoot.mk q (Polynomial.X ^ e + pv + pu) = 0
    rw [map_add, map_add]
    rw [← huv]
    rw [← map_add, polynomial_add_self_eq_zero]
    rfl
  exact AdjoinRoot.mk_ne_zero_of_natDegree_lt hq hg0
    (lt_of_le_of_lt hgdeg heq) hmk

end
end
end PCP.BGHSV05
