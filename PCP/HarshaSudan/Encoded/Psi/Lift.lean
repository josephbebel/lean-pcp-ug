import PCP.HarshaSudan.Encoded.Psi.Circuit
import PCP.HarshaSudan.Encoded.Psi.FrontierCheck
import PCP.HarshaSudan.Encoded.Psi.FrontierCircuit
import PCP.HarshaSudan.Encoded.Psi.FrontierInterpolation
import PCP.HarshaSudan.Encoded.FrontierField.Eval
import PCP.HarshaSudan.Encoded.BinaryField.QuotientCoeffEquiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Eq

/-!
# Lifting the `ψ` circuit to the outer field

Given a root `β` (the word `beta`) of the inner modulus in `GF(2)[X]/(outer)`, the embedding
`GF(2)[X]/(inner) → GF(2)[X]/(outer)` sending the root to `β` is applied to a circuit by evaluating
each constant coefficient word at `β` (`ColorWordCircuit.liftConst`); variables and arithmetic
nodes are unchanged. `colorPsiOuterWordCircuit_poly` shows that the lifted `ψ` circuit computes the
image of `apPrimePsi` under this embedding.
-/

namespace PCP.HarshaSudan
section

open BinaryPolynomial

namespace ColorWordCircuit

/-- Replace every constant word `w` of a circuit by the coefficient word of `w(β)` modulo `outer`,
computed by `frontierEval`, where `β` is the word `beta`. -/
def liftConst {n : ℕ} (outer beta : List Bool) :
    ColorWordCircuit n → ColorWordCircuit n
  | .var i => .var i
  | .const w => .const (frontierEval outer beta w)
  | .add a b => .add (liftConst outer beta a) (liftConst outer beta b)
  | .mul a b => .mul (liftConst outer beta a) (liftConst outer beta b)

/-- If `beta` is a root of the inner modulus in `GF(2)[X]/(outer)`, the polynomial of the lifted
circuit is the image of the circuit's polynomial under the embedding
`GF(2)[X]/(inner) → GF(2)[X]/(outer)` sending the root to `beta`. -/
theorem liftConst_poly {n : ℕ} (inner outer beta : List Bool)
    (hroot : Polynomial.aeval
      (AdjoinRoot.mk (modulus outer) (decode beta))
      (modulus inner) = 0)
    (c : ColorWordCircuit n) :
    ((liftConst outer beta c).toField outer).poly =
      ((c.toField inner).poly).map
        ((AdjoinRoot.liftAlgHom (modulus inner)
          (Algebra.ofId (ZMod 2) (AdjoinRoot (modulus outer)))
          (AdjoinRoot.mk (modulus outer) (decode beta)) hroot).toRingHom) := by
  induction c with
  | var i =>
      simp [liftConst, toField, PCP.BGHSV05.AlgCircuit.poly,
        PCP.BGHSV05.AlgCircuit.toPoly]
  | const w =>
      simp only [liftConst, toField, PCP.BGHSV05.AlgCircuit.poly,
        PCP.BGHSV05.AlgCircuit.toPoly, MvPolynomial.map_C]
      congr 1
      change AdjoinRoot.mk (modulus outer)
        (decode (frontierEval outer beta w)) =
        Polynomial.aeval (AdjoinRoot.mk (modulus outer) (decode beta)) (decode w)
      exact frontierEval_reflect outer beta w
  | add a b iha ihb =>
      dsimp only [PCP.BGHSV05.AlgCircuit.poly] at iha ihb
      simp [liftConst, toField, PCP.BGHSV05.AlgCircuit.poly,
        PCP.BGHSV05.AlgCircuit.toPoly, iha, ihb]
  | mul a b iha ihb =>
      dsimp only [PCP.BGHSV05.AlgCircuit.poly] at iha ihb
      simp [liftConst, toField, PCP.BGHSV05.AlgCircuit.poly,
        PCP.BGHSV05.AlgCircuit.toPoly, iha, ihb]

open Cslib Cslib.AffineDisperser.Li PCP.BGHSV05 Polynomial in
theorem frontierEvalLifted_reflect {n : ℕ} (outer beta : List Bool) (values : List (List Bool))
    (c : ColorWordCircuit n) :
    AdjoinRoot.mk (modulus outer) (decode (c.frontierEvalLifted outer beta values)) =
      ((liftConst outer beta c).toField outer).eval
        (fun i => AdjoinRoot.mk (modulus outer) (decode (values[i.val]?.getD []))) := by
  induction c with
  | var i => simp only [frontierEvalLifted, liftConst, toField, AlgCircuit.eval]
  | const w =>
    simp only [frontierEvalLifted, liftConst, toField, AlgCircuit.eval]
  | add a b ha hb =>
    simp only [frontierEvalLifted, liftConst, toField, AlgCircuit.eval]
    rw [← frontierPolyOfBits_eq_decode, polyOfBits_polyAdd, frontierPolyOfBits_eq_decode,
      frontierPolyOfBits_eq_decode, map_add, ha, hb]
  | mul a b ha hb =>
    simp only [frontierEvalLifted, liftConst, toField, AlgCircuit.eval, frontierGraphModularMul]
    rw [frontierRemainder_decode, mk_mod, ← frontierPolyOfBits_eq_decode, polyOfBits_polyMul,
      frontierPolyOfBits_eq_decode, frontierPolyOfBits_eq_decode, map_mul, ha, hb]

end ColorWordCircuit

theorem frontierLiftedColor_reflect (inner outer beta : List Bool) (rank : ℕ) :
    AdjoinRoot.mk (modulus outer) (decode (frontierLiftedColor inner outer beta rank)) =
      Polynomial.aeval (AdjoinRoot.mk (modulus outer) (decode beta))
        (decode (encodedColorFieldWord (UniqueGames.DKKMS.wirePair inner (Cslib.BitString.lowBits 12 rank)))) := by
  unfold frontierLiftedColor
  rw [frontierEval_reflect]
  simp only [encodedColorFieldWord_pair]

open Cslib Cslib.AffineDisperser.Li Polynomial PCP.BGHSV05 in
theorem frontierColorProduct_reflect (inner outer beta : List Bool) (values : List (List Bool))
    (count omitRank : ℕ) (i : Fin 7) :
    AdjoinRoot.mk (modulus outer) (decode
      (frontierColorProduct inner outer beta (values[i.val]?.getD []) count omitRank)) =
      (ColorWordCircuit.toField outer (ColorWordCircuit.liftConst outer beta
        (ColorWordCircuit.listProduct (((List.range count).filter (· != omitRank)).map
          fun rank => colorMembershipFactor inner rank i)))).eval
        (fun j => AdjoinRoot.mk (modulus outer) (decode (values[j.val]?.getD []))) := by
  let φ := fun w => AdjoinRoot.mk (modulus outer) (decode w)
  let x := values[i.val]?.getD []
  let f := fun acc rank => frontierGraphModularMul outer acc
    (polyAdd x (frontierLiftedColor inner outer beta rank))
  let v := fun j : Fin 7 => φ (values[j.val]?.getD [])
  have hstep (acc : List Bool) (rank : ℕ) :
      φ (f acc rank) = φ acc *
        (((colorMembershipFactor inner rank i).liftConst outer beta).toField outer).eval v := by
    unfold f φ frontierGraphModularMul
    rw [frontierRemainder_decode, mk_mod, ← frontierPolyOfBits_eq_decode, polyOfBits_polyMul,
      frontierPolyOfBits_eq_decode, frontierPolyOfBits_eq_decode, map_mul]
    congr 1
    rw [← frontierPolyOfBits_eq_decode, polyOfBits_polyAdd, frontierPolyOfBits_eq_decode,
      frontierPolyOfBits_eq_decode, map_add, frontierLiftedColor_reflect]
    simp only [colorMembershipFactor, ColorWordCircuit.liftConst, ColorWordCircuit.toField,
      AlgCircuit.eval, v, φ, x, frontierEval_reflect]
  have hfold (ranks : List ℕ) (acc : List Bool) :
      φ (ranks.foldl f acc) = φ acc *
        (ColorWordCircuit.toField outer (ColorWordCircuit.liftConst outer beta
          (ColorWordCircuit.listProduct (ranks.map fun r => colorMembershipFactor inner r i)))).eval v := by
    induction ranks generalizing acc with
    | nil =>
      simp [ColorWordCircuit.listProduct, ColorWordCircuit.liftConst, ColorWordCircuit.toField,
        AlgCircuit.eval, frontierEval_reflect, decode, bit]
    | cons rank ranks ih =>
      simp only [List.foldl_cons, ih, hstep, List.map_cons, ColorWordCircuit.listProduct,
        ColorWordCircuit.liftConst, ColorWordCircuit.toField, AlgCircuit.eval, mul_assoc]
  change φ (((List.range count).filter (· != omitRank)).foldl f [true]) = _
  rw [hfold]
  have hone : φ [true] = 1 := by simp [φ, decode, bit]
  rw [hone, one_mul]

theorem frontierColorMembership_reflect (inner outer beta : List Bool) (values : List (List Bool))
    (count : ℕ) (i : Fin 7) :
    AdjoinRoot.mk (modulus outer) (decode
      (frontierColorMembership inner outer beta (values[i.val]?.getD []) count)) =
      (((colorMembershipCircuit inner count i).liftConst outer beta).toField outer).eval
        (fun j => AdjoinRoot.mk (modulus outer) (decode (values[j.val]?.getD []))) := by
  have hrange : (List.range count).filter (· != count) = List.range count := by
    apply List.filter_eq_self.mpr
    intro r hr
    exact bne_iff_ne.mpr (Nat.ne_of_lt (List.mem_range.mp hr))
  simpa only [hrange, frontierColorMembership, colorMembershipCircuit] using
    frontierColorProduct_reflect inner outer beta values count count i

open Cslib Cslib.AffineDisperser.Li Polynomial in
theorem frontierColorProduct_value (inner outer beta value : List Bool) (count rank : ℕ) :
    let φ := fun w => AdjoinRoot.mk (modulus outer) (decode w)
    φ (frontierColorProduct inner outer beta value count rank) =
      (((List.range count).filter (· != rank)).map fun j =>
        φ value + φ (frontierLiftedColor inner outer beta j)).prod := by
  dsimp only
  unfold frontierColorProduct
  let φ := fun w => AdjoinRoot.mk (modulus outer) (decode w)
  let f := fun acc j => frontierGraphModularMul outer acc
    (polyAdd value (frontierLiftedColor inner outer beta j))
  have hstep (acc : List Bool) (j : ℕ) :
      φ (f acc j) = φ acc * (φ value + φ (frontierLiftedColor inner outer beta j)) := by
    unfold φ f frontierGraphModularMul
    rw [frontierRemainder_decode, mk_mod, ← frontierPolyOfBits_eq_decode, polyOfBits_polyMul,
      frontierPolyOfBits_eq_decode, frontierPolyOfBits_eq_decode, map_mul]
    congr 1
    rw [← frontierPolyOfBits_eq_decode, polyOfBits_polyAdd, frontierPolyOfBits_eq_decode,
      frontierPolyOfBits_eq_decode, map_add]
  have hfold (ranks : List ℕ) (acc : List Bool) :
      φ (ranks.foldl f acc) =
        φ acc * (ranks.map fun j => φ value + φ (frontierLiftedColor inner outer beta j)).prod := by
    induction ranks generalizing acc with
    | nil => simp
    | cons j js ih => simp only [List.foldl_cons, List.map_cons, List.prod_cons, ih, hstep, mul_assoc]
  change φ (((List.range count).filter (· != rank)).foldl f [true]) = _
  rw [hfold, show φ [true] = 1 by simp [φ, decode, bit], one_mul]

theorem numericColorValue_fin_injective (inner : List Bool) (count : ℕ)
    (he : 12 ≤ inner.length) (hc : count ≤ 2 ^ 12) :
    Function.Injective (fun i : Fin count => numericColorValue inner i.val) := by
  let coeff := quotientCoeffEquiv (modulus inner) inner.length (modulus_monic inner)
    (Polynomial.natDegree_eq_of_degree_eq_some (modulus_degree inner))
  have hcap : count ≤ 2 ^ inner.length :=
    hc.trans (Nat.pow_le_pow_right (by decide : 0 < 2) he)
  have hvalue (i : Fin count) : numericColorValue inner i.val =
      coeff ((boolFunIndex inner.length).symm ⟨i.val, i.isLt.trans_le hcap⟩) := by
    have hv := Cslib.BitString.lsbValue_lowBits (i.isLt.trans_le hc)
    have hlt : Cslib.BitString.lsbValue (Cslib.BitString.lowBits 12 i.val) < 2 ^ inner.length :=
      hv.symm ▸ i.isLt.trans_le hcap
    have hw := frontierColorWord_index inner.length (Cslib.BitString.lowBits 12 i.val)
      (by simpa using he) hlt
    have hi : (⟨Cslib.BitString.lsbValue (Cslib.BitString.lowBits 12 i.val), hlt⟩ :
        Fin (2 ^ inner.length)) = ⟨i.val, i.isLt.trans_le hcap⟩ := Fin.ext hv
    rw [hi] at hw
    simp only [numericColorValue, encodedColorFieldWord_pair]
    change AdjoinRoot.mk (modulus inner) (decode _) =
      AdjoinRoot.mk (modulus inner) (decode (List.ofFn _))
    simpa only [Cslib.BitString.length_lowBits] using
      congrArg (fun w => AdjoinRoot.mk (modulus inner) (decode w)) hw
  intro i j hij
  have hh := (hvalue i).symm.trans (hij.trans (hvalue j))
  exact Fin.ext (congrArg (fun k : Fin (2 ^ inner.length) => k.val)
    ((boolFunIndex inner.length).symm.injective (coeff.injective hh)))

open Polynomial in
theorem frontierLiftedColor_eq_numeric (inner outer beta : List Bool) (rank : ℕ)
    (hroot : aeval (AdjoinRoot.mk (modulus outer) (decode beta)) (modulus inner) = 0) :
    AdjoinRoot.mk (modulus outer) (decode (frontierLiftedColor inner outer beta rank)) =
      (AdjoinRoot.liftAlgHom (modulus inner) (Algebra.ofId (ZMod 2) (AdjoinRoot (modulus outer)))
        (AdjoinRoot.mk (modulus outer) (decode beta)) hroot) (numericColorValue inner rank) := by
  rw [frontierLiftedColor_reflect, numericColorValue]
  erw [AdjoinRoot.liftAlgHom_mk]
  rfl

open Polynomial in
theorem frontierLiftedColor_fin_injective (inner outer beta : List Bool) (count : ℕ)
    [Fact (Irreducible (modulus inner))] [Fact (Irreducible (modulus outer))]
    (he : 12 ≤ inner.length) (hc : count ≤ 2 ^ 12)
    (hroot : aeval (AdjoinRoot.mk (modulus outer) (decode beta)) (modulus inner) = 0) :
    Function.Injective (fun i : Fin count =>
      AdjoinRoot.mk (modulus outer) (decode (frontierLiftedColor inner outer beta i.val))) := by
  intro i j hij
  have hi := frontierLiftedColor_eq_numeric inner outer beta i.val hroot
  have hj := frontierLiftedColor_eq_numeric inner outer beta j.val hroot
  let lift := AdjoinRoot.liftAlgHom (modulus inner) (Algebra.ofId (ZMod 2) (AdjoinRoot (modulus outer)))
    (AdjoinRoot.mk (modulus outer) (decode beta)) hroot
  exact numericColorValue_fin_injective inner count he hc
    (lift.injective (hi.symm.trans (hij.trans hj)))

theorem frontierColorProduct_at_node_ne_zero (inner outer beta : List Bool) (count rank : ℕ)
    [Fact (Irreducible (modulus outer))] [CharP (AdjoinRoot (modulus outer)) 2]
    (hrank : rank < count)
    (hinj : Function.Injective (fun j : Fin count =>
      AdjoinRoot.mk (modulus outer) (decode (frontierLiftedColor inner outer beta j.val)))) :
    let φ := fun w => AdjoinRoot.mk (modulus outer) (decode w)
    (((List.range count).filter (· != rank)).map fun j =>
      φ (frontierLiftedColor inner outer beta rank) +
        φ (frontierLiftedColor inner outer beta j)).prod ≠ 0 := by
  dsimp only
  apply List.prod_ne_zero
  intro hz
  obtain ⟨j, hj, he⟩ := List.mem_map.mp hz
  obtain ⟨hjlt, hjne⟩ := List.mem_filter.mp hj
  have h := (add_eq_zero_iff_eq_neg.mp he).trans (CharTwo.neg_eq _)
  exact (bne_iff_ne.mp hjne)
    (congrArg Fin.val (hinj (a₁ := ⟨rank, hrank⟩) (a₂ := ⟨j, List.mem_range.mp hjlt⟩) h)).symm

open Cslib Cslib.AffineDisperser.Li Polynomial in
theorem frontierColorLagrange_value (inner outer beta value : List Bool) (count rank : ℕ)
    [Fact (Irreducible (modulus outer))] (hdegree : 0 < outer.length)
    (hnz : let φ := fun w => AdjoinRoot.mk (modulus outer) (decode w)
      (((List.range count).filter (· != rank)).map fun j =>
        φ (frontierLiftedColor inner outer beta rank) +
          φ (frontierLiftedColor inner outer beta j)).prod ≠ 0) :
    let φ := fun w => AdjoinRoot.mk (modulus outer) (decode w)
    let product := fun w => (((List.range count).filter (· != rank)).map fun j =>
      φ w + φ (frontierLiftedColor inner outer beta j)).prod
    φ (frontierColorLagrange inner outer beta value count rank) =
      (product (frontierLiftedColor inner outer beta rank))⁻¹ * product value := by
  dsimp only at hnz ⊢
  unfold frontierColorLagrange frontierGraphModularMul
  dsimp only
  rw [frontierRemainder_decode, mk_mod, ← frontierPolyOfBits_eq_decode, polyOfBits_polyMul,
    frontierPolyOfBits_eq_decode, frontierPolyOfBits_eq_decode, map_mul]
  let den := frontierColorProduct inner outer beta (frontierLiftedColor inner outer beta rank) count rank
  have hd := frontierColorProduct_value inner outer beta (frontierLiftedColor inner outer beta rank) count rank
  have hdne : AdjoinRoot.mk (modulus outer) (decode den) ≠ 0 :=
    fun hz => hnz (hd.symm.trans hz)
  have hinv := frontierModularInverse_reflect outer den hdegree hdne
  change AdjoinRoot.mk (modulus outer) (decode (frontierModularInverse outer den)) * _ = _
  exact congrArg₂ (· * ·) (hinv.trans (congrArg Inv.inv hd))
    (frontierColorProduct_value inner outer beta value count rank)

open scoped BigOperators in
open Polynomial in
theorem frontierColorLagrange_eval (inner outer beta : List Bool) (count : ℕ)
    [Fact (Irreducible (modulus inner))] [Fact (Irreducible (modulus outer))]
    [DecidableEq (AdjoinRoot (modulus outer))] [CharP (AdjoinRoot (modulus outer)) 2]
    (he : 12 ≤ inner.length) (hc : count ≤ 2 ^ 12) (ho : 0 < outer.length)
    (hroot : aeval (AdjoinRoot.mk (modulus outer) (decode beta)) (modulus inner) = 0)
    (rank : Fin count) {n : ℕ} (i : Fin n) (values : Fin n → List Bool) :
    let φ := fun w => AdjoinRoot.mk (modulus outer) (decode w)
    let color := fun r : Fin count => φ (frontierLiftedColor inner outer beta r.val)
    φ (frontierColorLagrange inner outer beta (values i) count rank.val) =
      MvPolynomial.eval (fun j => φ (values j))
        (lagrangeDelta (Finset.univ.image color) (color rank) i) := by
  let φ := fun w => AdjoinRoot.mk (modulus outer) (decode w)
  let color := fun r : Fin count => φ (frontierLiftedColor inner outer beta r.val)
  have hinj : Function.Injective color :=
    frontierLiftedColor_fin_injective inner outer beta count he hc hroot
  have hn := frontierColorProduct_at_node_ne_zero inner outer beta count rank.val rank.isLt hinj
  have hval := frontierColorLagrange_value inner outer beta (values i) count rank.val ho hn
  change _ = MvPolynomial.eval (fun j => φ (values j))
    (lagrangeDelta (Finset.univ.image color) (color rank) i)
  have hprod (w : AdjoinRoot (modulus outer)) :
      (((List.range count).filter (· != rank.val)).map fun j =>
        w + φ (frontierLiftedColor inner outer beta j)).prod =
      ∏ y ∈ (Finset.univ.image color).erase (color rank), (w - y) := by
    let s := (List.finRange count).filter (· != rank)
    have hs : s.map Fin.val = (List.range count).filter (· != rank.val) := by
      have hr : (List.finRange count).map Fin.val = List.range count := by
        apply List.ext_getElem
        · simp
        · intro j hj hk
          simp
      rw [← hr, List.filter_map]
      unfold s
      congr 2
    have hset : s.toFinset = (Finset.univ : Finset (Fin count)).erase rank := by
      ext j
      simp [s]
    have hnd : s.Nodup := (List.nodup_finRange _).filter _
    rw [← hs, List.map_map]
    change (s.map (fun j => w + color j)).prod = _
    rw [← List.prod_toFinset (fun j => w + color j) hnd, hset,
      ← Finset.image_erase hinj, Finset.prod_image (fun _ _ _ _ h => hinj h)]
    simp [sub_eq_add_neg, CharTwo.neg_eq]
  refine hval.trans ?_
  dsimp only
  rw [hprod (color rank), hprod (φ (values i))]
  simp [lagrangeDelta]

open scoped BigOperators in
theorem lagrangeDelta_map_image {K F : Type*} [Field K] [Field F]
    [DecidableEq K] [DecidableEq F] (f : K →+* F) (S : Finset K) (s : K)
    {n : ℕ} (i : Fin n) :
    MvPolynomial.map f (lagrangeDelta S s i) =
      lagrangeDelta (S.image f) (f s) i := by
  unfold lagrangeDelta
  rw [← Finset.image_erase f.injective]
  simp only [map_mul, MvPolynomial.map_C, map_inv₀, map_prod,
    map_sub, MvPolynomial.map_X]
  rw [Finset.prod_image (fun _ _ _ _ h => f.injective h),
    Finset.prod_image (fun _ _ _ _ h => f.injective h)]

open Polynomial in
theorem frontierLiftedColor_grid_image {α : Type*} [Fintype α] (count : ℕ)
    (codes : α ≃ Fin count) (inner outer beta : List Bool)
    [DecidableEq (AdjoinRoot (modulus inner))] [DecidableEq (AdjoinRoot (modulus outer))]
    (hroot : aeval (AdjoinRoot.mk (modulus outer) (decode beta)) (modulus inner) = 0)
    (color : α → AdjoinRoot (modulus inner))
    (hc : ∀ a, numericColorValue inner (codes a).val = color a) :
    let f := (AdjoinRoot.liftAlgHom (modulus inner) (Algebra.ofId (ZMod 2) (AdjoinRoot (modulus outer)))
      (AdjoinRoot.mk (modulus outer) (decode beta)) hroot).toRingHom
    (Finset.univ.image color).image f =
      Finset.univ.image (fun j : Fin count =>
        AdjoinRoot.mk (modulus outer) (decode (frontierLiftedColor inner outer beta j.val))) := by
  dsimp only
  rw [Finset.image_image]
  ext y
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Function.comp_apply]
  constructor
  · rintro ⟨a, rfl⟩
    refine ⟨codes a, ?_⟩
    rw [frontierLiftedColor_eq_numeric inner outer beta _ hroot, hc]
    rfl
  · rintro ⟨j, rfl⟩
    refine ⟨codes.symm j, ?_⟩
    rw [frontierLiftedColor_eq_numeric inner outer beta _ hroot, ← hc,
      Equiv.apply_symm_apply]
    rfl

open Polynomial in
theorem frontierColorLagrange_eq_map {α : Type*} [Fintype α] (count : ℕ)
    (codes : α ≃ Fin count) (inner outer beta : List Bool)
    [Fact (Irreducible (modulus inner))] [Fact (Irreducible (modulus outer))]
    [DecidableEq (AdjoinRoot (modulus inner))] [DecidableEq (AdjoinRoot (modulus outer))]
    (hroot : aeval (AdjoinRoot.mk (modulus outer) (decode beta)) (modulus inner) = 0)
    (color : α → AdjoinRoot (modulus inner))
    (hc : ∀ a, numericColorValue inner (codes a).val = color a)
    (a : α) {n : ℕ} (i : Fin n) :
    let f := (AdjoinRoot.liftAlgHom (modulus inner) (Algebra.ofId (ZMod 2) (AdjoinRoot (modulus outer)))
      (AdjoinRoot.mk (modulus outer) (decode beta)) hroot).toRingHom
    let lifted := fun j : Fin count =>
      AdjoinRoot.mk (modulus outer) (decode (frontierLiftedColor inner outer beta j.val))
    MvPolynomial.map f (lagrangeDelta (Finset.univ.image color) (color a) i) =
      lagrangeDelta (Finset.univ.image lifted) (lifted (codes a)) i := by
  dsimp only
  have hg := frontierLiftedColor_grid_image count codes inner outer beta hroot color hc
  dsimp only at hg
  rw [lagrangeDelta_map_image, hg, frontierLiftedColor_eq_numeric inner outer beta _ hroot, hc]
  rfl

open Cslib Cslib.AffineDisperser.Li in
theorem frontierColorConstraint_value (inner outer beta : List Bool) (values : List (List Bool)) :
    AdjoinRoot.mk (modulus outer) (decode (frontierColorConstraint inner outer beta values)) =
      (frontierColorQuadTable.map fun q => AdjoinRoot.mk (modulus outer)
        (decode (frontierColorQuadTerm inner outer beta values q))).sum := by
  let φ := fun w => AdjoinRoot.mk (modulus outer) (decode w)
  let term := frontierColorQuadTerm inner outer beta values
  have step (acc : List Bool) (q : ℕ × ℕ × ℕ × ℕ × List Bool) :
      φ (frontierColorQuadStep inner outer beta values acc q) = φ acc + φ (term q) := by
    unfold φ term frontierColorQuadStep
    rw [← frontierPolyOfBits_eq_decode, polyOfBits_polyAdd, frontierPolyOfBits_eq_decode,
      frontierPolyOfBits_eq_decode, map_add]
  have fold (rows : List (ℕ × ℕ × ℕ × ℕ × List Bool)) (acc : List Bool) :
      φ (rows.foldl (frontierColorQuadStep inner outer beta values) acc) =
        φ acc + (rows.map fun q => φ (term q)).sum := by
    induction rows generalizing acc with
    | nil => simp
    | cons q rows ih => simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih, step, add_assoc]
  change φ (frontierColorQuadTable.foldl (frontierColorQuadStep inner outer beta values) []) = _
  rw [fold, show φ [] = 0 by simp [φ, decode], zero_add]

open Cslib Cslib.AffineDisperser.Li Polynomial in
theorem frontierColorQuadTerm_value (inner outer beta : List Bool) (values : List (List Bool))
    [Fact (Irreducible (modulus inner))] [Fact (Irreducible (modulus outer))]
    [DecidableEq (AdjoinRoot (modulus outer))] [CharP (AdjoinRoot (modulus outer)) 2]
    (he : 12 ≤ inner.length) (ho : 0 < outer.length)
    (hroot : aeval (AdjoinRoot.mk (modulus outer) (decode beta)) (modulus inner) = 0)
    (q : Fin 2049 × Fin 4 × Fin 4 × Fin 4) :
    let φ := fun w => AdjoinRoot.mk (modulus outer) (decode w)
    let factor := fun (count : ℕ) (rank : Fin count) (i : Fin 4) =>
      let color := fun j : Fin count => φ (frontierLiftedColor inner outer beta j.val)
      MvPolynomial.eval (fun j : Fin 4 => φ (values[j.val]?.getD []))
        (lagrangeDelta (Finset.univ.image color) (color rank) i)
    φ (frontierColorQuadTerm inner outer beta values
      (q.1.val, q.2.1.val, q.2.2.1.val, q.2.2.2.val,
        colorRuleIndicatorWord (colorQuadCodeEquiv.symm q))) =
      aeval (φ beta) (decode (colorRuleIndicatorWord (colorQuadCodeEquiv.symm q))) *
        (factor 2049 q.1 0 * factor 4 q.2.1 1 * factor 4 q.2.2.1 2 * factor 4 q.2.2.2 3) := by
  dsimp only
  have hmul (a b : List Bool) :
      AdjoinRoot.mk (modulus outer) (decode (frontierGraphModularMul outer a b)) =
        AdjoinRoot.mk (modulus outer) (decode a) * AdjoinRoot.mk (modulus outer) (decode b) := by
    unfold frontierGraphModularMul
    rw [frontierRemainder_decode, mk_mod, ← frontierPolyOfBits_eq_decode, polyOfBits_polyMul,
      frontierPolyOfBits_eq_decode, frontierPolyOfBits_eq_decode, map_mul]
  unfold frontierColorQuadTerm
  dsimp only
  simp only [hmul, frontierEval_reflect]
  have h (count : ℕ) (hc : count ≤ 2 ^ 12) (rank : Fin count) (i : Fin 4) :=
    frontierColorLagrange_eval inner outer beta count he hc ho hroot rank i
      (fun j : Fin 4 => values[j.val]?.getD [])
  exact congrArg (fun z => _ * z)
    (congrArg₂ (· * ·)
      (congrArg₂ (· * ·)
        (congrArg₂ (· * ·) (h 2049 (by decide) q.1 0) (h 4 (by decide) q.2.1 1))
        (h 4 (by decide) q.2.2.1 2))
      (h 4 (by decide) q.2.2.2 3))

open Polynomial PCP.BGHSV05 in
theorem frontierColorConstraint_reflect (inner outer beta : List Bool) (values : List (List Bool))
    [Fact (Irreducible (modulus inner))] [Fact (Irreducible (modulus outer))]
    [CharP (AdjoinRoot (modulus outer)) 2]
    (he : 12 ≤ inner.length) (hcap : 2049 ≤ 2 ^ inner.length) (ho : 0 < outer.length)
    (hroot : aeval (AdjoinRoot.mk (modulus outer) (decode beta)) (modulus inner) = 0) :
    AdjoinRoot.mk (modulus outer) (decode (frontierColorConstraint inner outer beta values)) =
      (((colorConstraintWordCircuit inner).liftConst outer beta).toField outer).eval
        (fun i => AdjoinRoot.mk (modulus outer) (decode (values[i.val]?.getD []))) := by
  classical
  let f := (AdjoinRoot.liftAlgHom (modulus inner) (Algebra.ofId (ZMod 2) (AdjoinRoot (modulus outer)))
    (AdjoinRoot.mk (modulus outer) (decode beta)) hroot).toRingHom
  have ht := frontierColorLagrange_eq_map 2049 theoremColorCodeEquiv inner outer beta hroot
    (booleanRuleTheoremFieldCode (modulus inner) inner.length hcap)
    (numericColorValue_theoremCode inner he hcap)
  have hp := frontierColorLagrange_eq_map 4 proofColorCodeEquiv inner outer beta hroot
    (booleanRuleProofFieldCode (modulus inner) inner.length hcap)
    (numericColorValue_proofCode inner he hcap)
  dsimp only at ht hp
  rw [frontierColorConstraint_value, ← AlgCircuit.eval_poly, ColorWordCircuit.liftConst_poly inner outer beta hroot]
  rw [colorConstraintWordCircuit, ColorWordCircuit.listSum_poly]
  simp only [map_list_sum, List.map_map, frontierColorQuadTable]
  apply congrArg List.sum
  apply List.map_congr_left
  intro q _
  have hrow := frontierColorQuadTerm_value inner outer beta values he ho hroot q
  refine hrow.trans ?_
  simp only [Function.comp_apply]
  rw [colorRuleSummandCircuit_poly inner he hcap (modulus_monic inner)
    (Polynomial.natDegree_eq_of_degree_eq_some (modulus_degree inner))]
  let w := colorQuadCodeEquiv.symm q
  have hq := colorQuadCodeEquiv.apply_symm_apply q
  have h0 : theoremColorCodeEquiv w.1 = q.1 := congrArg Prod.fst hq
  have h1 : proofColorCodeEquiv w.2.1 = q.2.1 := congrArg (fun t => t.2.1) hq
  have h2 : proofColorCodeEquiv w.2.2.1 = q.2.2.1 := congrArg (fun t => t.2.2.1) hq
  have h3 : proofColorCodeEquiv w.2.2.2 = q.2.2.2 := congrArg (fun t => t.2.2.2) hq
  have hi : aeval (AdjoinRoot.mk (modulus outer) (decode beta)) (decode (colorRuleIndicatorWord w)) =
      f (AdjoinRoot.mk (modulus inner) (decode (colorRuleIndicatorWord w))) := by
    dsimp only [f, AlgHom.toRingHom_eq_coe]
    erw [AdjoinRoot.liftAlgHom_mk] <;> first | rfl | exact hroot
  change _ = MvPolynomial.eval _ (MvPolynomial.map f (booleanRuleColorSummand inner hcap w))
  simp only [booleanRuleColorSummand, map_mul, MvPolynomial.map_C, MvPolynomial.eval_C]
  dsimp only [f]
  rw [ht w.1 0, hp w.2.1 1, hp w.2.2.1 2, hp w.2.2.2 3, h0, h1, h2, h3]
  rw [hi, colorRuleIndicatorWord_value]

/-- The `ψ` circuit `colorPsiWordCircuit inner` with its constants lifted to `GF(2)[X]/(outer)`
through the root `beta`. -/
def colorPsiOuterWordCircuit (inner outer beta : List Bool) : ColorWordCircuit 7 :=
  ColorWordCircuit.liftConst outer beta (colorPsiWordCircuit inner)

open Cslib Cslib.AffineDisperser.Li PCP.BGHSV05 Polynomial in
theorem frontierColorTagSelector_reflect (inner outer beta : List Bool)
    (values : List (List Bool)) (j : Fin 4)
    (hroot : aeval (AdjoinRoot.mk (modulus outer) (decode beta)) (modulus inner) = 0) :
    AdjoinRoot.mk (modulus outer) (decode (frontierColorTagSelector inner outer beta values j)) =
      (((colorTagSelectorCircuit inner j).liftConst outer beta).toField outer).eval
        (fun i => AdjoinRoot.mk (modulus outer) (decode (values[i.val]?.getD []))) := by
  unfold frontierColorTagSelector frontierGraphModularMul
  rw [frontierRemainder_decode, mk_mod, ← frontierPolyOfBits_eq_decode, polyOfBits_polyMul,
    frontierPolyOfBits_eq_decode, frontierPolyOfBits_eq_decode, map_mul,
    frontierEval_reflect, ColorWordCircuit.frontierEvalLifted_reflect]
  simp only [colorTagSelectorCircuit, ColorWordCircuit.liftConst, ColorWordCircuit.toField,
    AlgCircuit.eval, frontierEval_reflect]

/-- The lifted `ψ` circuit computes the image of `apPrimePsi` (tags `X^(i+1)`, arithmetization
`colorPsiCanonicalCA inner`) under the embedding sending the root of the inner modulus to `beta`. -/
theorem colorPsiOuterWordCircuit_poly (inner outer beta : List Bool)
    [Fact (Irreducible (modulus inner))]
    (he : 12 ≤ inner.length) (hcap : 2049 ≤ 2 ^ inner.length)
    (hmonic : (modulus inner).Monic)
    (hdegree : (modulus inner).natDegree = inner.length)
    (htag : Function.Injective (fun i : Fin 4 =>
      (AdjoinRoot.root (modulus inner)) ^ (i.val + 1)))
    (hroot : Polynomial.aeval
      (AdjoinRoot.mk (modulus outer) (decode beta))
      (modulus inner) = 0) :
    ((colorPsiOuterWordCircuit inner outer beta).toField outer).poly =
      (apPrimePsi
        (fun i : Fin 4 => (AdjoinRoot.root (modulus inner)) ^ (i.val + 1))
        (colorPsiCanonicalCA inner hcap hmonic hdegree)).map
        ((AdjoinRoot.liftAlgHom (modulus inner)
          (Algebra.ofId (ZMod 2) (AdjoinRoot (modulus outer)))
          (AdjoinRoot.mk (modulus outer) (decode beta)) hroot).toRingHom) := by
  rw [colorPsiOuterWordCircuit,
    ColorWordCircuit.liftConst_poly inner outer beta hroot,
    colorPsiWordCircuit_poly inner he hcap hmonic hdegree htag]

end
end PCP.HarshaSudan
