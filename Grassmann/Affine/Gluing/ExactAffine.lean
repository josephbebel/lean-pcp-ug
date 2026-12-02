import Grassmann.Affine.BLR.AffineExact
import Grassmann.Affine.Graph.Adjacency
import Grassmann.Affine.Gluing.LocalAgreement

/-!
# Exact affine gluing from adjacent affine-Grassmann agreement

The exact (zero-error) affine case of the Raz–Safra / Moshkovitz–Raz agreement argument. Each
affine `h`-flat `S` carries an affine function on its points (`S.carrier`). If any two flats
through a common point whose directions are adjacent in the Grassmann graph agree at that point
(`AdjacentPointAgreement`), then, since the Grassmann graph is connected, all flats through a
point assign it the same value (`evalAt_eq_of_common_point`). If moreover every parallelogram
lies in some `h`-flat (`QuadrilateralCover`), the resulting point function `gluedValue` satisfies
the parallelogram identity and commutes with scalars after subtracting its value at `0`
(`gluedValue_parallelogram`, `gluedValue_normalizedScalarLinear`), so the exact affine BLR
(Blum–Luby–Rubinfeld) theorem `AffineBLR.exists_linear_add_const_of_exact_affine_blr` makes it
affine.

The main theorem is `exists_global_affine_of_exact_adjacent_agreement`: under these two
hypotheses, all local affine functions are restrictions of one ambient affine function. `Grassmann.Affine.Flat.Quadrilateral`
proves `QuadrilateralCover` from `2 ≤ h ≤ finrank K V`.
-/

namespace Grassmann.Affine

noncomputable section

namespace CarrierAffFlat

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- The affine `h`-flat `x + W` with direction `W` through `x`. -/
def throughFlat (x : V) {h : ℕ} (W : LinFlat K V h) : CarrierAffFlat K V h :=
  ⟨W, Submodule.Quotient.mk x⟩

@[simp]
theorem mem_throughFlat_self (x : V) {h : ℕ} (W : LinFlat K V h) :
    x ∈ (throughFlat (K := K) (V := V) x W).carrier := rfl

@[simp]
theorem throughFlat_dir (x : V) {h : ℕ} (W : LinFlat K V h) :
    (throughFlat (K := K) (V := V) x W).dir = W := rfl

theorem eq_throughFlat_of_mem {h : ℕ} {S : CarrierAffFlat K V h}
    {x : V} (hx : x ∈ S.carrier) :
    S = throughFlat x S.dir := by
  cases S with
  | mk W c =>
      dsimp [carrier, throughFlat, dir, coset] at hx ⊢
      rw [hx]

namespace AffineFunctional

variable {h : ℕ} {S : CarrierAffFlat K V h}

/-- Evaluation of an affine function on the flat `S` at an ambient point `x ∈ S`. -/
def evalAt (A : AffineFunctional S) (x : V) (hx : x ∈ S.carrier) : K :=
  A.eval ⟨x, hx⟩

theorem evalAt_proof_irrel (A : AffineFunctional S)
    {x : V} (hx hx' : x ∈ S.carrier) :
    evalAt A x hx = evalAt A x hx' := by
  unfold evalAt
  congr

/-- An affine function on a flat satisfies `A x + A (x + a + b) = A (x + a) + A (x + b)` whenever
all four points lie in the flat. -/
theorem evalAt_parallelogram (A : AffineFunctional S)
    {x a b : V}
    (hx : x ∈ S.carrier) (hxa : x + a ∈ S.carrier)
    (hxb : x + b ∈ S.carrier) (hxab : x + a + b ∈ S.carrier) :
    evalAt A x hx + evalAt A (x + a + b) hxab =
      evalAt A (x + a) hxa + evalAt A (x + b) hxb := by
  let wx : S.dir.carrier := S.dirEquivPointSet.symm ⟨x, hx⟩
  let wxa : S.dir.carrier := S.dirEquivPointSet.symm ⟨x + a, hxa⟩
  let wxb : S.dir.carrier := S.dirEquivPointSet.symm ⟨x + b, hxb⟩
  let wxab : S.dir.carrier := S.dirEquivPointSet.symm ⟨x + a + b, hxab⟩
  have hcoord : wx + wxab = wxa + wxb := by
    apply Subtype.ext
    have hwx : S.rep + (wx : V) = x :=
      congrArg Subtype.val (S.dirEquivPointSet.apply_symm_apply ⟨x, hx⟩)
    have hwxa : S.rep + (wxa : V) = x + a :=
      congrArg Subtype.val (S.dirEquivPointSet.apply_symm_apply ⟨x + a, hxa⟩)
    have hwxb : S.rep + (wxb : V) = x + b :=
      congrArg Subtype.val (S.dirEquivPointSet.apply_symm_apply ⟨x + b, hxb⟩)
    have hwxab : S.rep + (wxab : V) = x + a + b :=
      congrArg Subtype.val (S.dirEquivPointSet.apply_symm_apply ⟨x + a + b, hxab⟩)
    have hwx' : (wx : V) = -S.rep + x := by
      rw [← hwx]
      abel
    have hwxa' : (wxa : V) = -S.rep + (x + a) := by
      rw [← hwxa]
      abel
    have hwxb' : (wxb : V) = -S.rep + (x + b) := by
      rw [← hwxb]
      abel
    have hwxab' : (wxab : V) = -S.rep + (x + a + b) := by
      rw [← hwxab]
      abel
    change (wx : V) + wxab = wxa + wxb
    rw [hwx', hwxa', hwxb', hwxab']
    abel
  have hlin := congrArg A.linear hcoord
  simp [map_add] at hlin
  unfold evalAt AffineFunctional.eval
  change A.const + A.linear wx + (A.const + A.linear wxab) =
    A.const + A.linear wxa + (A.const + A.linear wxb)
  linear_combination hlin

/--
For an affine function `A` on a flat containing `0`, `x` and `c • x`:
`A (c • x) - A 0 = c * (A x - A 0)`.
-/
theorem evalAt_normalized_smul (A : AffineFunctional S)
    (c : K) {x : V}
    (h0 : (0 : V) ∈ S.carrier) (hx : x ∈ S.carrier)
    (hcx : c • x ∈ S.carrier) :
    evalAt A (c • x) hcx - evalAt A 0 h0 =
      c * (evalAt A x hx - evalAt A 0 h0) := by
  let w0 : S.dir.carrier := S.dirEquivPointSet.symm ⟨0, h0⟩
  let wx : S.dir.carrier := S.dirEquivPointSet.symm ⟨x, hx⟩
  let wcx : S.dir.carrier := S.dirEquivPointSet.symm ⟨c • x, hcx⟩
  have hcoord : wcx - w0 = c • (wx - w0) := by
    apply Subtype.ext
    have hw0 : S.rep + (w0 : V) = 0 :=
      congrArg Subtype.val (S.dirEquivPointSet.apply_symm_apply ⟨0, h0⟩)
    have hwx : S.rep + (wx : V) = x :=
      congrArg Subtype.val (S.dirEquivPointSet.apply_symm_apply ⟨x, hx⟩)
    have hwcx : S.rep + (wcx : V) = c • x :=
      congrArg Subtype.val (S.dirEquivPointSet.apply_symm_apply ⟨c • x, hcx⟩)
    have hw0' : (w0 : V) = -S.rep := by
      apply add_left_cancel (a := S.rep)
      simp [hw0]
    have hwx' : (wx : V) = -S.rep + x := by
      rw [← hwx]
      abel
    have hwcx' : (wcx : V) = -S.rep + c • x := by
      rw [← hwcx]
      abel
    change (wcx : V) - w0 = c • ((wx : V) - w0)
    rw [hw0', hwx', hwcx']
    module
  have hlin := congrArg A.linear hcoord
  simp [map_sub, map_smul] at hlin
  unfold evalAt AffineFunctional.eval
  change (A.const + A.linear wcx) - (A.const + A.linear w0) =
    c * ((A.const + A.linear wx) - (A.const + A.linear w0))
  linear_combination hlin

end AffineFunctional

variable {h : ℕ}

/--
Exact adjacent point agreement for a family `P` of affine functions on the `h`-flats: whenever two
flats contain a common point `x` and their directions are adjacent in the Grassmann graph, their
functions agree at `x`. Exact agreement on the whole intersection of two such flats implies it.
-/
def AdjacentPointAgreement
    (P : ∀ S : CarrierAffFlat K V h, AffineFunctional S) : Prop :=
  ∀ (S T : CarrierAffFlat K V h) (x : V)
    (hxS : x ∈ S.carrier) (hxT : x ∈ T.carrier),
      LinFlat.Adjacent S.dir T.dir →
        (P S).evalAt x hxS = (P T).evalAt x hxT

/-- Every ambient parallelogram `x, x + a, x + b, x + a + b` lies in some `h`-flat. -/
def QuadrilateralCover (h : ℕ) : Prop :=
  ∀ x a b : V,
    ∃ S : CarrierAffFlat K V h,
      x ∈ S.carrier ∧
      x + a ∈ S.carrier ∧
      x + b ∈ S.carrier ∧
      x + a + b ∈ S.carrier

/--
Along a walk in the Grassmann graph from `A` to `B`, exact adjacent agreement gives equal values
at `x` on the flats `x + A` and `x + B`.
-/
theorem evalAt_throughFlat_eq_of_walk
    (P : ∀ S : CarrierAffFlat K V h, AffineFunctional S)
    (hagree : AdjacentPointAgreement P) (x : V)
    {A B : LinFlat K V h}
    (walk : FiniteGraph.Walk (fun W Z : LinFlat K V h => LinFlat.Adjacent W Z) A B) :
    (P (throughFlat x A)).evalAt x (mem_throughFlat_self x A) =
      (P (throughFlat x B)).evalAt x (mem_throughFlat_self x B) := by
  induction walk with
  | nil A =>
      rfl
  | cons hAB rest ih =>
      exact (hagree (throughFlat x _) (throughFlat x _) x
        (mem_throughFlat_self x _) (mem_throughFlat_self x _) hAB).trans ih

variable [FiniteDimensional K V]

/--
Under exact adjacent agreement, all `h`-flats through a point assign it the same value. The proof
joins the two directions by a walk in the connected Grassmann graph.
-/
theorem evalAt_eq_of_common_point
    (P : ∀ S : CarrierAffFlat K V h, AffineFunctional S)
    (hagree : AdjacentPointAgreement P)
    {S T : CarrierAffFlat K V h} {x : V}
    (hxS : x ∈ S.carrier) (hxT : x ∈ T.carrier) :
    (P S).evalAt x hxS = (P T).evalAt x hxT := by
  classical
  have hSval :
      (P S).evalAt x hxS =
        (P (throughFlat x S.dir)).evalAt x (mem_throughFlat_self x S.dir) := by
    cases S with
    | mk W c =>
        dsimp [carrier, throughFlat, dir, coset] at hxS ⊢
        subst c
        rfl
  have hTval :
      (P T).evalAt x hxT =
        (P (throughFlat x T.dir)).evalAt x (mem_throughFlat_self x T.dir) := by
    cases T with
    | mk W c =>
        dsimp [carrier, throughFlat, dir, coset] at hxT ⊢
        subst c
        rfl
  calc
    (P S).evalAt x hxS =
        (P (throughFlat x S.dir)).evalAt x (mem_throughFlat_self x S.dir) :=
      hSval
    _ = (P (throughFlat x _)).evalAt x (mem_throughFlat_self x _) :=
      evalAt_throughFlat_eq_of_walk P hagree x
        (LinFlat.walk_connected_adjacent _ _)
    _ = (P T).evalAt x hxT :=
      hTval.symm

/-- A fixed `h`-flat through `x`: the translate by `x` of a chosen `h`-dimensional subspace. -/
def arbitraryThrough [Nonempty (LinFlat K V h)] (x : V) :
    Through (K := K) (V := V) x h :=
  (throughEquivLinFlat (K := K) (V := V) x h).symm
    (Classical.choice (inferInstance : Nonempty (LinFlat K V h)))

/-- The glued point function: the value at `x` of the local function on `arbitraryThrough x`.
Under `AdjacentPointAgreement` it does not depend on the choice (`gluedValue_eq_evalAt`). -/
def gluedValue [Nonempty (LinFlat K V h)]
    (P : ∀ S : CarrierAffFlat K V h, AffineFunctional S) (x : V) : K :=
  (P (arbitraryThrough (K := K) (V := V) (h := h) x).1).evalAt x
    (arbitraryThrough (K := K) (V := V) (h := h) x).2

theorem gluedValue_eq_evalAt [Nonempty (LinFlat K V h)]
    (P : ∀ S : CarrierAffFlat K V h, AffineFunctional S)
    (hagree : AdjacentPointAgreement P)
    {S : CarrierAffFlat K V h} {x : V} (hx : x ∈ S.carrier) :
    gluedValue P x = (P S).evalAt x hx := by
  exact evalAt_eq_of_common_point P hagree
    (arbitraryThrough (K := K) (V := V) (h := h) x).2 hx

theorem gluedValue_parallelogram [Nonempty (LinFlat K V h)]
    (P : ∀ S : CarrierAffFlat K V h, AffineFunctional S)
    (hagree : AdjacentPointAgreement P)
    (hquad : QuadrilateralCover (K := K) (V := V) h) :
    AffineBLR.ParallelogramIdentity (gluedValue P) := by
  intro x a b
  rcases hquad x a b with ⟨S, hx, hxa, hxb, hxab⟩
  calc
    gluedValue P x + gluedValue P (x + a + b) =
        (P S).evalAt x hx + (P S).evalAt (x + a + b) hxab := by
      rw [gluedValue_eq_evalAt P hagree hx, gluedValue_eq_evalAt P hagree hxab]
    _ = (P S).evalAt (x + a) hxa + (P S).evalAt (x + b) hxb :=
      AffineFunctional.evalAt_parallelogram (P S) hx hxa hxb hxab
    _ = gluedValue P (x + a) + gluedValue P (x + b) := by
      rw [gluedValue_eq_evalAt P hagree hxa, gluedValue_eq_evalAt P hagree hxb]

theorem gluedValue_normalizedScalarLinear [Nonempty (LinFlat K V h)]
    (P : ∀ S : CarrierAffFlat K V h, AffineFunctional S)
    (hagree : AdjacentPointAgreement P)
    (hquad : QuadrilateralCover (K := K) (V := V) h) :
    AffineBLR.NormalizedScalarLinear (gluedValue P) := by
  intro c x
  rcases hquad 0 x (c • x) with ⟨S, h0, hx_raw, hcx_raw, _hadd⟩
  have hx : x ∈ S.carrier := by
    simpa using hx_raw
  have hcx : c • x ∈ S.carrier := by
    simpa using hcx_raw
  unfold AffineBLR.normalized
  calc
    gluedValue P (c • x) - gluedValue P 0 =
        (P S).evalAt (c • x) hcx - (P S).evalAt 0 h0 := by
      rw [gluedValue_eq_evalAt P hagree hcx, gluedValue_eq_evalAt P hagree h0]
    _ = c * ((P S).evalAt x hx - (P S).evalAt 0 h0) :=
      AffineFunctional.evalAt_normalized_smul (P S) c h0 hx hcx
    _ = c * (gluedValue P x - gluedValue P 0) := by
      rw [gluedValue_eq_evalAt P hagree hx, gluedValue_eq_evalAt P hagree h0]

/--
Exact affine agreement glues globally: if adjacent local affine views agree pointwise and every
parallelogram lies in an `h`-flat (`QuadrilateralCover`), then all local views are restrictions
of one ambient affine function.
-/
theorem exists_global_affine_of_exact_adjacent_agreement
    [Nonempty (LinFlat K V h)]
    (P : ∀ S : CarrierAffFlat K V h, AffineFunctional S)
    (hagree : AdjacentPointAgreement P)
    (hquad : QuadrilateralCover (K := K) (V := V) h) :
    ∃ L : V →ₗ[K] K, ∃ c : K,
      ∀ (S : CarrierAffFlat K V h) (x : V) (hx : x ∈ S.carrier),
        (P S).evalAt x hx = L x + c := by
  rcases AffineBLR.exists_linear_add_const_of_exact_affine_blr
      (gluedValue P)
      (gluedValue_parallelogram P hagree hquad)
      (gluedValue_normalizedScalarLinear P hagree hquad) with
    ⟨L, c, hF⟩
  refine ⟨L, c, ?_⟩
  intro S x hx
  rw [← gluedValue_eq_evalAt P hagree hx]
  exact hF x

end CarrierAffFlat

end

end Grassmann.Affine
