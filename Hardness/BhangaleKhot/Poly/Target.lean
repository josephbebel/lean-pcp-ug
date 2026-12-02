import UniqueGames.DKKMS.Weighted.Encoding
import Hardness.BhangaleKhot.AKS.IndependentSet
import Hardness.BhangaleKhot.GMR.MaxAcyclic

/-!
# A finitely-presented weighted tuple instance: the common target of §§4–6

The three applications of Bhangale–Khot output, respectively, a vertex- and edge-weighted graph
(the Austrin–Khot–Safra (AKS) independent-set reduction, `IndependentSet.WGraph`), an
edge-weighted digraph (the Guruswami–Manokaran–Raghavendra (GMR) Maximum Acyclic Subgraph
reduction, `MaxAcyclic.WDigraph`) and a weighted `k`-ary `P`-CSP (Austrin–Mossel (AM)).  All three
are presented by one encodable structure, `WeightedTupleInstance`:

* `nV` vertices with natural multiplicities `vmult` (normalized: `vw v = vmult v / Σ vmult`);
* `nC` constraints, each a `k`-tuple of vertex indices `tup c : Fin k → ℕ` (with `< nV`), a
  per-slot natural offset `lab c : Fin k → ℕ` (the literal shift of a folded CSP; `0` where unused),
  and a natural multiplicity `cmult c` (normalized: `cw c = cmult c / Σ cmult`);
* both totals positive.

`weightedTupleEncoding` encodes it in the unary/`pair` style of `UniqueGames.DKKMS.multWeightedGameEncoding`
(round trip `WeightedTupleInstance.decode?_encode`).

The translations to the abstract target types:

* `toWGraph` (`k = 2`): `ew a b = Σ_{c : (tup c 0, tup c 1) = (a, b)} cw c`, with
  `toWGraph_vertexWeight`, `toWGraph_edgeWeightWithin`, `toWGraph_isIndependent_iff`;
* `toWDigraph` (`k = 2`): edge type `Fin nC`, weight `cw`, `src`/`tgt` the two slots, so
  `fwdMass`/`masValue` are the abstract ones verbatim (`toWDigraph_fwdMass`);
* `cspValue P g` for `P : (Fin k → Fin q) → Bool` and `g : Fin nV → Fin q`:
  `Σ_c cw c · [P (j ↦ g (tup c j) + lab c j)]`, with `cspValue_nonneg`, `cspValue_le_one`.

**Unary multiplicities.**  As for `MultWeightedGame`, multiplicities are written in unary, so an
`FP` map may only emit multiplicities polynomial in its input length.  An application whose
weights are conditional (`w(e₁) w(e₂) / marg(u)`: the `pairWeight` of AKS and GMR, the
`tupleWeight` of AM) has to emit integer multiplicities proportional to these weights that stay
polynomially bounded.  Only the normalized quantities matter: scaling every `cmult` (or every
`vmult`) by a common positive factor changes nothing (`cw_smul`).
-/

noncomputable section

namespace Hardness.BhangaleKhot.Poly.Apps

open UniqueGames.DKKMS

open scoped BigOperators

/-- **A finitely-presented weighted tuple instance**: `nV` vertices and `nC` constraints of arity
`k`, each constraint a tuple of vertex indices with per-slot offsets, all weights given by natural
multiplicities with positive totals. -/
structure WeightedTupleInstance where
  /-- number of vertices -/
  nV : ℕ
  /-- vertex multiplicities -/
  vmult : Fin nV → ℕ
  /-- number of constraints -/
  nC : ℕ
  /-- arity -/
  k : ℕ
  /-- the vertex tuple of each constraint, as indices -/
  tup : Fin nC → Fin k → ℕ
  /-- a per-slot natural offset of each constraint (literal shift; `0` when unused) -/
  lab : Fin nC → Fin k → ℕ
  /-- constraint multiplicities -/
  cmult : Fin nC → ℕ
  /-- tuple entries are in range -/
  tup_lt : ∀ c j, tup c j < nV
  /-- positive total vertex mass -/
  vtotal_pos : 0 < ∑ v, vmult v
  /-- positive total constraint mass -/
  ctotal_pos : 0 < ∑ c, cmult c

namespace WeightedTupleInstance

variable (T : WeightedTupleInstance)

theorem nV_pos : 0 < T.nV := by
  by_contra h
  have h0 : T.nV = 0 := by omega
  have : (∑ v, T.vmult v) = 0 := by
    have : IsEmpty (Fin T.nV) := by rw [h0]; infer_instance
    rw [Finset.univ_eq_empty, Finset.sum_empty]
  have := T.vtotal_pos
  omega

theorem vtotal_cast_pos : (0 : ℝ) < ((∑ v, T.vmult v : ℕ) : ℝ) := by
  exact_mod_cast T.vtotal_pos

theorem ctotal_cast_pos : (0 : ℝ) < ((∑ c, T.cmult c : ℕ) : ℝ) := by
  exact_mod_cast T.ctotal_pos

/-! ## Normalized views -/

/-- The normalized vertex weight `vmult v / Σ vmult`. -/
def vw (v : Fin T.nV) : ℝ := (T.vmult v : ℝ) / ((∑ v', T.vmult v' : ℕ) : ℝ)

/-- The normalized constraint weight `cmult c / Σ cmult`. -/
def cw (c : Fin T.nC) : ℝ := (T.cmult c : ℝ) / ((∑ c', T.cmult c' : ℕ) : ℝ)

/-- The vertex in slot `j` of constraint `c`. -/
def vtx (c : Fin T.nC) (j : Fin T.k) : Fin T.nV := ⟨T.tup c j, T.tup_lt c j⟩

theorem vw_nonneg (v : Fin T.nV) : 0 ≤ T.vw v := by unfold vw; positivity

theorem cw_nonneg (c : Fin T.nC) : 0 ≤ T.cw c := by unfold cw; positivity

theorem sum_vw : ∑ v, T.vw v = 1 := by
  unfold vw
  rw [← Finset.sum_div, ← Nat.cast_sum]
  exact div_self T.vtotal_cast_pos.ne'

theorem sum_cw : ∑ c, T.cw c = 1 := by
  unfold cw
  rw [← Finset.sum_div, ← Nat.cast_sum]
  exact div_self T.ctotal_cast_pos.ne'

theorem cw_pos_iff (c : Fin T.nC) : 0 < T.cw c ↔ 0 < T.cmult c := by
  unfold cw
  constructor
  · intro h
    by_contra h0
    have : T.cmult c = 0 := by omega
    rw [this] at h
    simp at h
  · intro h
    exact div_pos (by exact_mod_cast h) T.ctotal_cast_pos

theorem cw_eq_zero_iff (c : Fin T.nC) : T.cw c = 0 ↔ T.cmult c = 0 := by
  have := T.cw_pos_iff c
  have := T.cw_nonneg c
  constructor
  · intro h; by_contra h'; have : 0 < T.cmult c := Nat.pos_of_ne_zero h'; linarith [‹_ ↔ _›.2 this]
  · intro h; by_contra h'
    have hp : 0 < T.cw c := lt_of_le_of_ne (T.cw_nonneg c) (Ne.symm h')
    have := (T.cw_pos_iff c).1 hp
    omega

/-- Scaling every constraint multiplicity by a common positive factor leaves `cw` unchanged. -/
theorem cw_smul {nC : ℕ} (m : Fin nC → ℕ) (r : ℕ) (hr : 0 < r) (c : Fin nC) :
    ((r * m c : ℕ) : ℝ) / ((∑ c', r * m c' : ℕ) : ℝ) = (m c : ℝ) / ((∑ c', m c' : ℕ) : ℝ) := by
  rw [← Finset.mul_sum]
  push_cast
  have : (r : ℝ) ≠ 0 := by exact_mod_cast hr.ne'
  rw [mul_div_mul_left _ _ this]

/-! ## `k = 2`: the weighted graph of §4 -/

section Graph

variable {T}

/-- Slot `0` of a binary instance. -/
def slot0 (hk : T.k = 2) : Fin T.k := ⟨0, by omega⟩

/-- Slot `1` of a binary instance. -/
def slot1 (hk : T.k = 2) : Fin T.k := ⟨1, by omega⟩

/-- The edge weight on ordered pairs: the mass of constraints `(a, b)`. -/
def ew (hk : T.k = 2) (a b : Fin T.nV) : ℝ :=
  ∑ c, if T.vtx c (slot0 hk) = a ∧ T.vtx c (slot1 hk) = b then T.cw c else 0

theorem ew_nonneg (hk : T.k = 2) (a b : Fin T.nV) : 0 ≤ ew hk a b :=
  Finset.sum_nonneg fun c _ => by split_ifs <;> simp [T.cw_nonneg c]

/-- Summing an indicator of `(vtx c 0, vtx c 1)` over ordered pairs. -/
theorem sum_pairs_ite (hk : T.k = 2) (S : Finset (Fin T.nV)) (F : Fin T.nC → ℝ) :
    ∑ a ∈ S, ∑ b ∈ S, (∑ c, if T.vtx c (slot0 hk) = a ∧ T.vtx c (slot1 hk) = b then F c else 0)
      = ∑ c, if T.vtx c (slot0 hk) ∈ S ∧ T.vtx c (slot1 hk) ∈ S then F c else 0 := by
  classical
  rw [Finset.sum_congr rfl (fun a _ => Finset.sum_comm), Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  by_cases h0 : T.vtx c (slot0 hk) ∈ S <;> by_cases h1 : T.vtx c (slot1 hk) ∈ S <;>
    simp [ite_and, Finset.sum_ite_eq', h0, h1, eq_comm]

/-- **The AKS-style weighted graph of a binary instance.** -/
def toWGraph (T : WeightedTupleInstance) (hk : T.k = 2) : IndependentSet.WGraph (Fin T.nV) where
  vw := T.vw
  ew := ew hk
  vw_nonneg := T.vw_nonneg
  ew_nonneg := ew_nonneg hk
  vw_total := T.sum_vw
  ew_total := by
    have h := sum_pairs_ite hk Finset.univ T.cw
    simp only [Finset.mem_univ, and_self, ↓reduceIte] at h
    rw [show (∑ a, ∑ b, ew hk a b) = _ from h, T.sum_cw]

theorem toWGraph_vertexWeight (hk : T.k = 2) (S : Finset (Fin T.nV)) :
    (T.toWGraph hk).vertexWeight S = (∑ v ∈ S, T.vmult v : ℕ) / ((∑ v, T.vmult v : ℕ) : ℝ) := by
  show ∑ v ∈ S, T.vw v = _
  unfold vw
  rw [← Finset.sum_div, Nat.cast_sum]
  push_cast
  rfl

theorem toWGraph_edgeWeightWithin (hk : T.k = 2) (S : Finset (Fin T.nV)) :
    (T.toWGraph hk).edgeWeightWithin S
      = ∑ c, if T.vtx c (slot0 hk) ∈ S ∧ T.vtx c (slot1 hk) ∈ S then T.cw c else 0 :=
  sum_pairs_ite hk S T.cw

theorem toWGraph_isIndependent_iff (hk : T.k = 2) (S : Finset (Fin T.nV)) :
    (T.toWGraph hk).IsIndependent S ↔
      ∀ c, 0 < T.cmult c → ¬ (T.vtx c (slot0 hk) ∈ S ∧ T.vtx c (slot1 hk) ∈ S) := by
  constructor
  · intro h c hc hS
    have h0 := h _ hS.1 _ hS.2
    have hle : T.cw c ≤ ew hk (T.vtx c (slot0 hk)) (T.vtx c (slot1 hk)) := by
      unfold ew
      have := Finset.single_le_sum (f := fun c' => if T.vtx c' (slot0 hk) = T.vtx c (slot0 hk) ∧
          T.vtx c' (slot1 hk) = T.vtx c (slot1 hk) then T.cw c' else 0)
        (fun c' _ => by split_ifs <;> simp [T.cw_nonneg c']) (Finset.mem_univ c)
      simpa using this
    have : (0 : ℝ) < T.cw c := (T.cw_pos_iff c).2 hc
    change ew hk _ _ = 0 at h0
    linarith
  · intro h a ha b hb
    change ew hk a b = 0
    refine Finset.sum_eq_zero fun c _ => ?_
    split_ifs with hab
    · rw [T.cw_eq_zero_iff]
      by_contra h0
      exact h c (Nat.pos_of_ne_zero h0) ⟨hab.1 ▸ ha, hab.2 ▸ hb⟩
    · rfl

end Graph

/-! ## `k = 2`: the weighted digraph of §5 -/

/-- **The GMR-style weighted digraph of a binary instance**: edges are the constraints. -/
def toWDigraph (hk : T.k = 2) : MaxAcyclic.WDigraph (Fin T.nV) (Fin T.nC) where
  weight := T.cw
  src c := T.vtx c (slot0 hk)
  tgt c := T.vtx c (slot1 hk)
  weight_nonneg := T.cw_nonneg
  weight_total := T.sum_cw

theorem toWDigraph_fwdMass (hk : T.k = 2) {α : Type*} [LinearOrder α] (O : Fin T.nV → α) :
    (T.toWDigraph hk).fwdMass O
      = ∑ c, T.cw c * if O (T.vtx c (slot0 hk)) < O (T.vtx c (slot1 hk)) then 1 else 0 := rfl

theorem toWDigraph_masValue (hk : T.k = 2) :
    (T.toWDigraph hk).masValue
      = ⨆ O : Fin T.nV → ℕ,
          ∑ c, T.cw c * if O (T.vtx c (slot0 hk)) < O (T.vtx c (slot1 hk)) then 1 else 0 := rfl

/-! ## `k`-ary CSP value (§6) -/

/-- **The value of an assignment `g : Fin nV → Fin q` to the `P`-CSP of an instance of arity
`k`**: the `cw`-mass of constraints whose literal tuple `j ↦ g (tup c j) + lab c j` satisfies
`P`. -/
def cspValue {k q : ℕ} [NeZero q] (hk : T.k = k) (P : (Fin k → Fin q) → Bool)
    (g : Fin T.nV → Fin q) : ℝ :=
  ∑ c, T.cw c *
    if P (fun j => g (T.vtx c (Fin.cast hk.symm j)) + Fin.ofNat q (T.lab c (Fin.cast hk.symm j)))
    then 1 else 0

theorem cspValue_nonneg {k q : ℕ} [NeZero q] (hk : T.k = k) (P : (Fin k → Fin q) → Bool)
    (g : Fin T.nV → Fin q) : 0 ≤ T.cspValue hk P g :=
  Finset.sum_nonneg fun c _ => mul_nonneg (T.cw_nonneg c) (by split_ifs <;> norm_num)

theorem cspValue_le_one {k q : ℕ} [NeZero q] (hk : T.k = k) (P : (Fin k → Fin q) → Bool)
    (g : Fin T.nV → Fin q) : T.cspValue hk P g ≤ 1 := by
  rw [← T.sum_cw]
  refine Finset.sum_le_sum fun c _ => ?_
  have := T.cw_nonneg c
  split_ifs <;> simp [this]

/-! ## The encoding -/

/-- Flatten a `nC × k` table along `finProdFinEquiv`. -/
def flat {nC k : ℕ} (f : Fin nC → Fin k → ℕ) : Fin (nC * k) → ℕ :=
  fun i => f (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2

/-- Read a flattened table back. -/
def unflat {nC k : ℕ} (g : Fin (nC * k) → ℕ) : Fin nC → Fin k → ℕ :=
  fun c j => g (finProdFinEquiv (c, j))

theorem unflat_flat {nC k : ℕ} (f : Fin nC → Fin k → ℕ) : unflat (flat f) = f := by
  funext c j
  simp [unflat, flat]

/-- The bit-string encoding:
`pair (unary nV) (pair (unaryVec vmult) (pair (unary nC) (pair (unary k)
  (pair (unaryVec (flat tup)) (pair (unaryVec (flat lab)) (unaryVec cmult))))))`. -/
def encode (T : WeightedTupleInstance) : List Bool :=
  wirePair (unary T.nV) (wirePair (unaryVec T.vmult) (wirePair (unary T.nC) (wirePair (unary T.k)
    (wirePair (unaryVec (flat T.tup)) (wirePair (unaryVec (flat T.lab)) (unaryVec T.cmult))))))

/-- Reassemble an instance from decoded sizes and tables. -/
def build (nV : ℕ) (vm : List Bool) (nC k : ℕ) (tv lv cm : List Bool) :
    Option WeightedTupleInstance :=
  if h : 0 < nV ∧ 0 < ∑ v : Fin nV, decodeVec nV vm v ∧ 0 < ∑ c : Fin nC, decodeVec nC cm c then
    some
      { nV := nV, vmult := decodeVec nV vm, nC := nC, k := k
        tup := fun c j => unflat (decodeVec (nC * k) tv) c j % nV
        lab := unflat (decodeVec (nC * k) lv)
        cmult := decodeVec nC cm
        tup_lt := fun _ _ => Nat.mod_lt _ h.1
        vtotal_pos := h.2.1
        ctotal_pos := h.2.2 }
  else none

/-- The decoder: parse the six `pair`s, then `build`. -/
def decode? (l : List Bool) : Option WeightedTupleInstance :=
  match decodeWirePair? l with
  | none => none
  | some (a, r₁) =>
    match decodeWirePair? r₁ with
    | none => none
    | some (vm, r₂) =>
      match decodeWirePair? r₂ with
      | none => none
      | some (c, r₃) =>
        match decodeWirePair? r₃ with
        | none => none
        | some (kk, r₄) =>
          match decodeWirePair? r₄ with
          | none => none
          | some (tv, r₅) =>
            match decodeWirePair? r₅ with
            | none => none
            | some (lv, cm) => build a.length vm c.length kk.length tv lv cm

theorem ext' {nV nC k : ℕ} {v₁ v₂ : Fin nV → ℕ} {t₁ t₂ l₁ l₂ : Fin nC → Fin k → ℕ}
    {m₁ m₂ : Fin nC → ℕ} {ht₁ : ∀ c j, t₁ c j < nV} {hv₁ : 0 < ∑ v, v₁ v}
    {hc₁ : 0 < ∑ c, m₁ c} {ht₂ : ∀ c j, t₂ c j < nV} {hv₂ : 0 < ∑ v, v₂ v}
    {hc₂ : 0 < ∑ c, m₂ c}
    (hv : v₁ = v₂) (ht : t₁ = t₂) (hl : l₁ = l₂) (hm : m₁ = m₂) :
    (⟨nV, v₁, nC, k, t₁, l₁, m₁, ht₁, hv₁, hc₁⟩ : WeightedTupleInstance)
      = ⟨nV, v₂, nC, k, t₂, l₂, m₂, ht₂, hv₂, hc₂⟩ := by
  subst hv; subst ht; subst hl; subst hm; rfl

theorem build_encode :
    build T.nV (unaryVec T.vmult) T.nC T.k (unaryVec (flat T.tup)) (unaryVec (flat T.lab))
      (unaryVec T.cmult) = some T := by
  have hv : decodeVec T.nV (unaryVec T.vmult) = T.vmult := decodeVec_unaryVec _
  have hc : decodeVec T.nC (unaryVec T.cmult) = T.cmult := decodeVec_unaryVec _
  have ht : (fun c j => unflat (decodeVec (T.nC * T.k) (unaryVec (flat T.tup))) c j % T.nV)
      = T.tup := by
    funext c j
    rw [decodeVec_unaryVec, unflat_flat]
    exact Nat.mod_eq_of_lt (T.tup_lt c j)
  have hl : unflat (decodeVec (T.nC * T.k) (unaryVec (flat T.lab))) = T.lab := by
    rw [decodeVec_unaryVec, unflat_flat]
  have hcond : 0 < T.nV ∧ 0 < ∑ v : Fin T.nV, decodeVec T.nV (unaryVec T.vmult) v ∧
      0 < ∑ c : Fin T.nC, decodeVec T.nC (unaryVec T.cmult) c := by
    rw [hv, hc]
    exact ⟨T.nV_pos, T.vtotal_pos, T.ctotal_pos⟩
  rw [build, dite_eq_left hcond]
  exact congrArg some (ext' hv ht hl hc)

/-- **Round trip**: `decode?` inverts `encode`. -/
theorem decode?_encode : decode? T.encode = some T := by
  have h : decode? T.encode
      = build T.nV (unaryVec T.vmult) T.nC T.k (unaryVec (flat T.tup)) (unaryVec (flat T.lab))
          (unaryVec T.cmult) := by
    simp [decode?, encode]
  rw [h, build_encode]

/-- A one-vertex, one-constraint instance of arity `k` (a fallback for total maps). -/
def trivial (k : ℕ) : WeightedTupleInstance where
  nV := 1
  vmult := fun _ => 1
  nC := 1
  k := k
  tup := fun _ _ => 0
  lab := fun _ _ => 0
  cmult := fun _ => 1
  tup_lt := fun _ _ => Nat.zero_lt_one
  vtotal_pos := by simp
  ctotal_pos := by simp

instance : Nonempty WeightedTupleInstance := ⟨trivial 0⟩

end WeightedTupleInstance

/-- **The instance encoding of `WeightedTupleInstance`.** -/
def weightedTupleEncoding : InstanceEncoding WeightedTupleInstance where
  encode := WeightedTupleInstance.encode
  decode? := WeightedTupleInstance.decode?
  decode?_encode := WeightedTupleInstance.decode?_encode

end Hardness.BhangaleKhot.Poly.Apps
