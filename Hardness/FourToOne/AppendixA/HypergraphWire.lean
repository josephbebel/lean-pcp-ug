import Hardness.FourToOne.AppendixA.RepeatedWire
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Eq

open scoped BigOperators

namespace Hardness.FourToOne.TableFill

/-- The bit `edgeBody` computes.  Vacuously `1` outside the window, and inside it unless `v`'s
digit is a left entry and `v'`'s a right one. -/
def edgeVal (p q i j : ℕ) (cellV cellW cellE : ℕ → ℕ) (k : ℕ) : ℕ :=
  if i ≤ k + 1 then
    (if k + 1 < j then
      (if cellV k < p then
        (if p ≤ cellW k then cellE (cellV k * q + (cellW k - p)) else 1)
      else 1)
    else 1)
  else 1

end Hardness.FourToOne.TableFill

namespace Hardness.FourToOne.HypergraphEncoder

open Turing.MultiTapeTM RepeatedEncoder UniqueGames.DKKMS
open Turing.MultiTapeTM.ComputableInPolyTime

/-- Bit `a * nB + b` of the edge table of the encoded game `w`, where `nB = header 1 w`: whether
`(a, b)` is an edge (`edgeAt_encode`). -/
def edgeAt (w : List Bool) (a b : ℕ) : Prop :=
  (edgeTable w).getD (a * header 1 w + b) false = true

/-- The bit of the constraint table of the encoded game `w` at edge `(a, b)` and label pair
`(α, β)`: whether `(α, β)` satisfies the constraint on `(a, b)` (`constraintAt_encode`). -/
def constraintAt (w : List Bool) (a b α β : ℕ) : Prop :=
  (constraintTable w).getD
    ((a * header 1 w + b) * (header 2 w * header 3 w) + (α * header 3 w + β)) false = true

instance (w : List Bool) (a b : ℕ) : Decidable (edgeAt w a b) := inferInstanceAs (Decidable (_ = _))
instance (w : List Bool) (a b α β : ℕ) : Decidable (constraintAt w a b α β) :=
  inferInstanceAs (Decidable (_ = _))

/-- The number of vertices of `H` on input `source`, `ℓ · (nA + nB)^(ℓ-1) · 2^((a+b)^(ℓ-1))`,
with `nA`, `nB` read from the header (`vertexCount_encode`). -/
def vertexCount (a b ℓ : ℕ) (source : List Bool) : ℕ :=
  ℓ * ((header 0 source + header 1 source) ^ (ℓ - 1) * 2 ^ ((a + b) ^ (ℓ - 1)))


theorem vertexCount_computableInPolyTime (a b ℓ : ℕ) :
    ComputableInPolyTime (vertexCount a b ℓ) encBits encUnary := by
  unfold vertexCount
  exact ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const ℓ)
    (ComputableInPolyTime.unary_mul'
      ((ComputableInPolyTime.unary_pow (ℓ - 1)).comp
        (ComputableInPolyTime.unary_add' (header_computableInPolyTime 0)
          (header_computableInPolyTime 1)))
      (ComputableInPolyTime.const (2 ^ ((a + b) ^ (ℓ - 1)))))

theorem edgeAt_computableInPolyTime {X : Type} {enc : X ↪ List Bool}
    {source : X → List Bool} {a b : X → ℕ}
    (hs : ComputableInPolyTime source enc encBits)
    (ha : ComputableInPolyTime a enc encUnary)
    (hb : ComputableInPolyTime b enc encUnary) :
    ComputableInPolyTime (fun x => decide (edgeAt (source x) (a x) (b x))) enc encBool :=
  repeatedTableBit_computableInPolyTime (edgeTable_computableInPolyTime.comp hs)
    (ComputableInPolyTime.unary_add'
      (ComputableInPolyTime.unary_mul' ha ((header_computableInPolyTime 1).comp hs)) hb)

theorem constraintAt_computableInPolyTime {X : Type} {enc : X ↪ List Bool}
    {source : X → List Bool} {a b α β : X → ℕ}
    (hs : ComputableInPolyTime source enc encBits)
    (ha : ComputableInPolyTime a enc encUnary)
    (hb : ComputableInPolyTime b enc encUnary)
    (hα : ComputableInPolyTime α enc encUnary)
    (hβ : ComputableInPolyTime β enc encUnary) :
    ComputableInPolyTime (fun x => decide (constraintAt (source x) (a x) (b x) (α x) (β x)))
      enc encBool := by
  have hnB := (header_computableInPolyTime 1).comp hs
  have hsA := (header_computableInPolyTime 2).comp hs
  have hsB := (header_computableInPolyTime 3).comp hs
  have hedge := ComputableInPolyTime.unary_add' (ComputableInPolyTime.unary_mul' ha hnB) hb
  have hlabels := ComputableInPolyTime.unary_mul' hsA hsB
  have hlabel := ComputableInPolyTime.unary_add' (ComputableInPolyTime.unary_mul' hα hsB) hβ
  exact repeatedTableBit_computableInPolyTime (constraintTable_computableInPolyTime.comp hs)
    (ComputableInPolyTime.unary_add' (ComputableInPolyTime.unary_mul' hedge hlabels) hlabel)

/-- The digit form of the agreement condition of `LayerEdge`: the base-`(p + q)` codes `v` and `w`
have equal digits at every coordinate `k` outside the window, i.e. with `k + 1 < i` or
`j ≤ k + 1` (`agreeAccept_iff`). -/
def agreeAccept (p q d i j v w : ℕ) : Prop :=
  ∀ k : Fin d, k.val + 1 < i ∨ j ≤ k.val + 1 → digit (p + q) v k = digit (p + q) w k

instance (p q d i j v w : ℕ) : Decidable (agreeAccept p q d i j v w) :=
  inferInstanceAs (Decidable (∀ _ : Fin d, _))

/-- The digit form of the window condition of `LayerEdge`, read from the edge table of `source`:
the indicator `TableFill.edgeVal`, which is `1` outside the window and inside it tests that a left
entry of `v` and a right entry of `w` form an edge, sums to `d` over the `d` coordinates
(`windowAccept_iff`). -/
def windowAccept (d : ℕ) (source : List Bool) (p q i j v w : ℕ) : Prop :=
  (∑ k : Fin d, TableFill.edgeVal p q i j (digit (p + q) v) (digit (p + q) w)
    (fun index => if (edgeTable source).getD index false then 1 else 0) k) = d

instance (d : ℕ) (source : List Bool) (p q i j v w : ℕ) :
    Decidable (windowAccept d source p q i j v w) := inferInstanceAs (Decidable (_ = _))

theorem agreeAccept_computableInPolyTime {X : Type} {enc : X ↪ List Bool}
    (d : ℕ) {p q i j v w : X → ℕ}
    (hp : ComputableInPolyTime p enc encUnary) (hq : ComputableInPolyTime q enc encUnary)
    (hi : ComputableInPolyTime i enc encUnary) (hj : ComputableInPolyTime j enc encUnary)
    (hv : ComputableInPolyTime v enc encUnary) (hw : ComputableInPolyTime w enc encUnary) :
    ComputableInPolyTime (fun x => decide (agreeAccept (p x) (q x) d (i x) (j x) (v x) (w x)))
      enc encBool := by
  unfold agreeAccept
  refine decide_forall_fin_computableInPolyTime
    (p := fun (k : Fin d) x => k.val + 1 < i x ∨ j x ≤ k.val + 1 →
      digit (p x + q x) (v x) k = digit (p x + q x) (w x) k) ?_
  intro k
  have hk : ComputableInPolyTime (fun _ : X => k.val + 1) enc encUnary := const _
  have hout := bool_or' (unary_lt' hk hi) (unary_le' hj hk)
  have hbase := unary_add' hp hq
  have heq := unary_eq' (digit_computableInPolyTime k hbase hv)
    (digit_computableInPolyTime k hbase hw)
  have h := bool_or.comp ((bool_not.comp hout).prod heq)
  apply h.of_enc_eq
  intro x
  by_cases hlo : k.val + 1 < i x <;> by_cases hhi : j x ≤ k.val + 1 <;> simp [hlo, hhi]

theorem unarySumFin_computableInPolyTime {X : Type} {enc : X ↪ List Bool}
    {d : ℕ} {f : Fin d → X → ℕ} (hf : ∀ k, ComputableInPolyTime (f k) enc encUnary) :
    ComputableInPolyTime (fun x => ∑ k, f k x) enc encUnary := by
  induction d with
  | zero =>
    simpa only [Fin.sum_univ_zero] using (ComputableInPolyTime.const 0 :
      ComputableInPolyTime (fun _ : X => (0 : ℕ)) enc encUnary)
  | succ d ih =>
    simpa only [Fin.sum_univ_succ] using
      ComputableInPolyTime.unary_add' (hf 0) (ih (fun k => hf k.succ))

theorem windowAccept_computableInPolyTime {X : Type} {enc : X ↪ List Bool}
    (d : ℕ) {source : X → List Bool} {p q i j v w : X → ℕ}
    (hs : ComputableInPolyTime source enc encBits)
    (hp : ComputableInPolyTime p enc encUnary) (hq : ComputableInPolyTime q enc encUnary)
    (hi : ComputableInPolyTime i enc encUnary) (hj : ComputableInPolyTime j enc encUnary)
    (hv : ComputableInPolyTime v enc encUnary) (hw : ComputableInPolyTime w enc encUnary) :
    ComputableInPolyTime
      (fun x => decide (windowAccept d (source x) (p x) (q x) (i x) (j x) (v x) (w x)))
      enc encBool := by
  unfold windowAccept
  apply unary_eq' _ (const d)
  apply unarySumFin_computableInPolyTime
  intro k
  have hk : ComputableInPolyTime (fun _ : X => k.val + 1) enc encUnary := const _
  have hbase := unary_add' hp hq
  have hl := digit_computableInPolyTime k hbase hv
  have hr := digit_computableInPolyTime k hbase hw
  have hbit := repeatedTableBit_computableInPolyTime (edgeTable_computableInPolyTime.comp hs)
    (unary_add' (unary_mul' hl hq) (unary_sub' hr hp))
  have hvalue : ComputableInPolyTime
      (fun x => if (edgeTable (source x)).getD
        (digit (p x + q x) (v x) k * q x + (digit (p x + q x) (w x) k - p x)) false
        then 1 else 0) enc encUnary :=
    ite_decide hbit (const 1) (const 0)
  unfold TableFill.edgeVal
  exact ite_decide (unary_le' hi hk)
    (ite_decide (unary_lt' hk hj)
      (ite_decide (unary_lt' hl hp)
        (ite_decide (unary_le' hp hr) hvalue (const 1)) (const 1)) (const 1)) (const 1)

/-- The digit form of `InLayer`: in base `p + q`, digit `k` of `code` is a right entry (at least
`p`) when `k + 1 < layer` and a left entry (below `p`) otherwise (`inLayerAccept_iff`). -/
def inLayerAccept (p q d layer code : ℕ) : Prop :=
  ∀ k : Fin d, if k.val + 1 < layer then p ≤ digit (p + q) code k else
    digit (p + q) code k < p

instance (p q d layer code : ℕ) : Decidable (inLayerAccept p q d layer code) :=
  inferInstanceAs (Decidable (∀ _ : Fin d, _))

/-- The number of ones among the first `(a + b)^d` binary digits of `code`: the size of the label
set whose indicator `code` is (`subsetSize_eq`). -/
def subsetSize (a b d code : ℕ) : ℕ :=
  ∑ t : Fin ((a + b) ^ d), digit 2 code t

/-- The number of label codes below `(a + b)^d` that pass `inLayerAccept a b d layer`: the size
`|Rᵢ|` of the alphabet of layer `i = layer` (`layerSize_eq`). -/
def layerSize (a b d layer : ℕ) : ℕ :=
  ∑ t : Fin ((a + b) ^ d), if inLayerAccept a b d layer t then 1 else 0

/-- Every label whose indicator bit is set in `code` lies in layer `layer`: the digit form of
`S ⊆ Rᵢ` (`subsetAccept_iff`). -/
def subsetAccept (a b d layer code : ℕ) : Prop :=
  ∀ t : Fin ((a + b) ^ d), digit 2 code t = 1 → inLayerAccept a b d layer t

instance (a b d layer code : ℕ) : Decidable (subsetAccept a b d layer code) :=
  inferInstanceAs (Decidable (∀ _ : Fin ((a + b) ^ d), _))

/-- The layer index `i ∈ [ℓ]` (paper indexing) of a vertex code of `hVertexNumbering`, where `p`,
`q` are the vertex counts and `a`, `b` the alphabet sizes: the top mixed-radix field, plus one. -/
def layerField (p q a b ℓ code : ℕ) : ℕ :=
  code / ((p + q) ^ (ℓ - 1) * 2 ^ ((a + b) ^ (ℓ - 1))) + 1

/-- The blown-up-vertex field of a vertex code: the middle block of digits, which is the
`Numbering.sumVecEquiv` code of the vertex vector (`vectorField_numbering`). -/
def vectorField (p q a b ℓ code : ℕ) : ℕ :=
  code % ((p + q) ^ (ℓ - 1) * 2 ^ ((a + b) ^ (ℓ - 1))) /
    2 ^ ((a + b) ^ (ℓ - 1))

/-- The subset field of a vertex code: its low `(a + b)^(ℓ - 1)` binary digits, which are the
`Numbering.sumVecFinsetEquiv` code of the label subset (`subsetField_numbering`). -/
def subsetField (p q a b ℓ code : ℕ) : ℕ :=
  code % ((p + q) ^ (ℓ - 1) * 2 ^ ((a + b) ^ (ℓ - 1))) %
    2 ^ ((a + b) ^ (ℓ - 1))

/-- The arithmetic form of `IsHVertex c ℓ`: the vector field lies in the code's layer, the subset
field is contained in that layer's alphabet, and its size is `rᵢ = (|Rᵢ| - c + 1) / 2`. -/
def vertexAccept (c a b ℓ p q code : ℕ) : Prop :=
  inLayerAccept p q (ℓ - 1) (layerField p q a b ℓ code) (vectorField p q a b ℓ code) ∧
  subsetAccept a b (ℓ - 1) (layerField p q a b ℓ code) (subsetField p q a b ℓ code) ∧
  subsetSize a b (ℓ - 1) (subsetField p q a b ℓ code) =
    (layerSize a b (ℓ - 1) (layerField p q a b ℓ code) - c + 1) / 2

instance (c a b ℓ p q code : ℕ) : Decidable (vertexAccept c a b ℓ p q code) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))

theorem inLayerAccept_computableInPolyTime {X : Type} {enc : X ↪ List Bool} (d : ℕ)
    {p q layer code : X → ℕ}
    (hp : ComputableInPolyTime p enc encUnary) (hq : ComputableInPolyTime q enc encUnary)
    (hl : ComputableInPolyTime layer enc encUnary) (hc : ComputableInPolyTime code enc encUnary) :
    ComputableInPolyTime (fun x => decide (inLayerAccept (p x) (q x) d (layer x) (code x)))
      enc encBool := by
  unfold inLayerAccept
  refine decide_forall_fin_computableInPolyTime
    (p := fun (k : Fin d) x => if k.val + 1 < layer x then p x ≤ digit (p x + q x) (code x) k
      else digit (p x + q x) (code x) k < p x) ?_
  intro k
  have hd := digit_computableInPolyTime k (unary_add' hp hq) hc
  have h := ite_decide (unary_lt' (const (k.val + 1)) hl) (unary_le' hp hd) (unary_lt' hd hp)
  exact h.of_enc_eq fun x => by
    by_cases hx : k.val + 1 < layer x <;> simp [hx]

theorem subsetSize_computableInPolyTime {X : Type} {enc : X ↪ List Bool} (a b d : ℕ)
    {code : X → ℕ} (hc : ComputableInPolyTime code enc encUnary) :
    ComputableInPolyTime (fun x => subsetSize a b d (code x)) enc encUnary :=
  unarySumFin_computableInPolyTime fun k => digit_computableInPolyTime k (const 2) hc

theorem layerSize_computableInPolyTime {X : Type} {enc : X ↪ List Bool} (a b d : ℕ)
    {layer : X → ℕ} (hl : ComputableInPolyTime layer enc encUnary) :
    ComputableInPolyTime (fun x => layerSize a b d (layer x)) enc encUnary :=
  unarySumFin_computableInPolyTime fun k =>
    ite_decide (inLayerAccept_computableInPolyTime d (const a) (const b) hl (const k.val))
      (const 1) (const 0)

theorem subsetAccept_computableInPolyTime {X : Type} {enc : X ↪ List Bool} (a b d : ℕ)
    {layer code : X → ℕ} (hl : ComputableInPolyTime layer enc encUnary)
    (hc : ComputableInPolyTime code enc encUnary) :
    ComputableInPolyTime (fun x => decide (subsetAccept a b d (layer x) (code x))) enc encBool := by
  unfold subsetAccept
  refine decide_forall_fin_computableInPolyTime
    (p := fun (k : Fin ((a + b) ^ d)) x =>
      digit 2 (code x) k = 1 → inLayerAccept a b d (layer x) k) ?_
  intro k
  have hbit := unary_eq' (digit_computableInPolyTime k (const 2) hc) (const 1)
  have hlayer := inLayerAccept_computableInPolyTime d (const a) (const b) hl (const k.val)
  have h := bool_or.comp ((bool_not.comp hbit).prod hlayer)
  exact h.of_enc_eq fun x => by
    by_cases hx : digit 2 (code x) k = 1 <;> simp [hx]

theorem vertexFields_computableInPolyTime {X : Type} {enc : X ↪ List Bool} (a b ℓ : ℕ)
    {p q code : X → ℕ}
    (hp : ComputableInPolyTime p enc encUnary) (hq : ComputableInPolyTime q enc encUnary)
    (hc : ComputableInPolyTime code enc encUnary) :
    ComputableInPolyTime (fun x => layerField (p x) (q x) a b ℓ (code x)) enc encUnary ∧
    ComputableInPolyTime (fun x => vectorField (p x) (q x) a b ℓ (code x)) enc encUnary ∧
    ComputableInPolyTime (fun x => subsetField (p x) (q x) a b ℓ (code x)) enc encUnary := by
  have hsub : ComputableInPolyTime (fun _ : X => 2 ^ ((a + b) ^ (ℓ - 1))) enc encUnary := const _
  have hradix := unary_mul' ((unary_pow (ℓ - 1)).comp (unary_add' hp hq)) hsub
  exact ⟨unary_add' (unary_div' hc hradix) (const 1),
    unary_div' (unary_mod' hc hradix) hsub, unary_mod' (unary_mod' hc hradix) hsub⟩

theorem vertexAccept_computableInPolyTime {X : Type} {enc : X ↪ List Bool} (c a b ℓ : ℕ)
    {p q code : X → ℕ}
    (hp : ComputableInPolyTime p enc encUnary) (hq : ComputableInPolyTime q enc encUnary)
    (hc : ComputableInPolyTime code enc encUnary) :
    ComputableInPolyTime (fun x => decide (vertexAccept c a b ℓ (p x) (q x) (code x)))
      enc encBool := by
  obtain ⟨hl, hv, hs⟩ := vertexFields_computableInPolyTime a b ℓ hp hq hc
  exact bool_and' (inLayerAccept_computableInPolyTime (ℓ - 1) hp hq hl hv)
    (bool_and' (subsetAccept_computableInPolyTime a b (ℓ - 1) hl hs)
      (unary_eq' (subsetSize_computableInPolyTime a b (ℓ - 1) hs)
        (unary_div' (unary_add'
          (unary_sub' (layerSize_computableInPolyTime a b (ℓ - 1) hl) (const c)) (const 1))
          (const 2))))

/-- The digit form of `layerProj Ψ ℓ i j v w σ = τ`, with constraints read from the encoded game
`source`. Inside the window `{i, …, j-1}`, digit `k` of `t` is a right label and the label pair
`(s_k, t_k - a)` satisfies the constraint on the edge `(v_k, w_k - p)`; outside the window `s` and
`t` have the same digit. -/
def projectAccept (a b d : ℕ) (source : List Bool) (p q i j v w s t : ℕ) : Prop :=
  ∀ k : Fin d,
    if i ≤ k.val + 1 ∧ k.val + 1 < j then
      a ≤ digit (a + b) t k ∧
      constraintAt source (digit (p + q) v k) (digit (p + q) w k - p)
        (digit (a + b) s k) (digit (a + b) t k - a)
    else digit (a + b) s k = digit (a + b) t k

instance (a b d : ℕ) (source : List Bool) (p q i j v w s t : ℕ) :
    Decidable (projectAccept a b d source p q i j v w s t) :=
  inferInstanceAs (Decidable (∀ _ : Fin d, _))

theorem projectAccept_computableInPolyTime {X : Type} {enc : X ↪ List Bool} (a b d : ℕ)
    {source : X → List Bool} {p q i j v w s t : X → ℕ}
    (hsource : ComputableInPolyTime source enc encBits)
    (hp : ComputableInPolyTime p enc encUnary) (hq : ComputableInPolyTime q enc encUnary)
    (hi : ComputableInPolyTime i enc encUnary) (hj : ComputableInPolyTime j enc encUnary)
    (hv : ComputableInPolyTime v enc encUnary) (hw : ComputableInPolyTime w enc encUnary)
    (hs : ComputableInPolyTime s enc encUnary) (ht : ComputableInPolyTime t enc encUnary) :
    ComputableInPolyTime (fun x =>
      decide (projectAccept a b d (source x) (p x) (q x) (i x) (j x)
        (v x) (w x) (s x) (t x))) enc encBool := by
  unfold projectAccept
  refine decide_forall_fin_computableInPolyTime
    (p := fun (k : Fin d) x =>
      if i x ≤ k.val + 1 ∧ k.val + 1 < j x then
        a ≤ digit (a + b) (t x) k ∧
        constraintAt (source x) (digit (p x + q x) (v x) k)
          (digit (p x + q x) (w x) k - p x)
          (digit (a + b) (s x) k) (digit (a + b) (t x) k - a)
      else digit (a + b) (s x) k = digit (a + b) (t x) k) ?_
  intro k
  have hk : ComputableInPolyTime (fun _ : X => k.val + 1) enc encUnary := const _
  have hwindow := bool_and' (unary_le' hi hk) (unary_lt' hk hj)
  have hbase := unary_add' hp hq
  have hl := digit_computableInPolyTime k (const (a + b)) hs
  have hr := digit_computableInPolyTime k (const (a + b)) ht
  have hinside := bool_and' (unary_le' (const a) hr)
    (constraintAt_computableInPolyTime hsource (digit_computableInPolyTime k hbase hv)
      (unary_sub' (digit_computableInPolyTime k hbase hw) hp) hl (unary_sub' hr (const a)))
  have h := ite hwindow hinside (unary_eq' hl hr)
  exact h.of_enc_eq fun x => by
    by_cases hlo : i x ≤ k.val + 1 <;> by_cases hhi : k.val + 1 < j x <;> simp [hlo, hhi]

/-- No binary digit position below `(a + b)^d` is set in both `s` and `t`: the digit form of
`Disjoint` for codes of label subsets (`disjointAccept_iff`). -/
def disjointAccept (a b d s t : ℕ) : Prop :=
  ∀ k : Fin ((a + b) ^ d), digit 2 s k = 1 → digit 2 t k ≠ 1

instance (a b d s t : ℕ) : Decidable (disjointAccept a b d s t) :=
  inferInstanceAs (Decidable (∀ _ : Fin ((a + b) ^ d), _))

/-- The digit form of the cover condition of `IsHEdge`: every layer-`i` label code `σ` whose bit is
set in neither `s` nor `t` has some `τ` with its bit set in `r` and `projectAccept … σ τ`, that is,
`π_{(v,w)}(σ) ∈ S₃` (`coverAccept_iff`). -/
def coverAccept (a b d : ℕ) (source : List Bool) (p q i j v w s t r : ℕ) : Prop :=
  ∀ σ : Fin ((a + b) ^ d), inLayerAccept a b d i σ →
    digit 2 s σ ≠ 1 → digit 2 t σ ≠ 1 →
      ∃ τ : Fin ((a + b) ^ d), digit 2 r τ = 1 ∧
        projectAccept a b d source p q i j v w σ τ

instance (a b d : ℕ) (source : List Bool) (p q i j v w s t r : ℕ) :
    Decidable (coverAccept a b d source p q i j v w s t r) :=
  inferInstanceAs (Decidable (∀ _ : Fin ((a + b) ^ d), _))

/-- The arithmetic form of `IsHEdge` on the vertex codes `x`, `y`, `z`, with the vertex counts
`p`, `q` read from the header of the encoded game `source`: all three are vertices, `x` and `y`
share a layer and a vector, `z` lies in a later layer, the vectors of `x` and `z` form a layered
edge, the subsets of `x` and `y` are disjoint and distinct, and the cover condition holds. -/
def orderedAccept (c a b ℓ : ℕ) (source : List Bool) (x y z : ℕ) : Prop :=
  let p := header 0 source
  let q := header 1 source
  vertexAccept c a b ℓ p q x ∧ vertexAccept c a b ℓ p q y ∧ vertexAccept c a b ℓ p q z ∧
  layerField p q a b ℓ x = layerField p q a b ℓ y ∧
  layerField p q a b ℓ x < layerField p q a b ℓ z ∧
  vectorField p q a b ℓ x = vectorField p q a b ℓ y ∧
  agreeAccept p q (ℓ - 1) (layerField p q a b ℓ x) (layerField p q a b ℓ z)
    (vectorField p q a b ℓ x) (vectorField p q a b ℓ z) ∧
  windowAccept (ℓ - 1) source p q (layerField p q a b ℓ x) (layerField p q a b ℓ z)
    (vectorField p q a b ℓ x) (vectorField p q a b ℓ z) ∧
  disjointAccept a b (ℓ - 1) (subsetField p q a b ℓ x) (subsetField p q a b ℓ y) ∧
  subsetField p q a b ℓ x ≠ subsetField p q a b ℓ y ∧
  coverAccept a b (ℓ - 1) source p q (layerField p q a b ℓ x) (layerField p q a b ℓ z)
    (vectorField p q a b ℓ x) (vectorField p q a b ℓ z)
    (subsetField p q a b ℓ x) (subsetField p q a b ℓ y) (subsetField p q a b ℓ z)

instance (c a b ℓ : ℕ) (source : List Bool) (x y z : ℕ) :
    Decidable (orderedAccept c a b ℓ source x y z) :=
  inferInstanceAs (Decidable (_ ∧ _))

theorem decide_imp_computableInPolyTime {X : Type} {enc : X ↪ List Bool}
    {p q : X → Prop} [∀ x, Decidable (p x)] [∀ x, Decidable (q x)]
    (hp : ComputableInPolyTime (fun x => decide (p x)) enc encBool)
    (hq : ComputableInPolyTime (fun x => decide (q x)) enc encBool) :
    ComputableInPolyTime (fun x => decide (p x → q x)) enc encBool :=
  (bool_or.comp ((bool_not.comp hp).prod hq)).of_enc_eq fun x => by
    by_cases hx : p x <;> simp [hx]

theorem decide_exists_fin_computableInPolyTime {X : Type} {enc : X ↪ List Bool}
    {n : ℕ} {p : Fin n → X → Prop} [∀ k x, Decidable (p k x)]
    (hp : ∀ k, ComputableInPolyTime (fun x => decide (p k x)) enc encBool) :
    ComputableInPolyTime (fun x => decide (∃ k, p k x)) enc encBool := by
  induction n with
  | zero =>
    have h : ComputableInPolyTime (fun _ : X => false) enc encBool := const false
    exact h.of_enc_eq fun _ => by simp
  | succ n ih =>
    exact (bool_or' (hp 0) (ih (fun k => hp k.succ))).of_enc_eq fun _ => by
      simp only [Fin.exists_fin_succ, Bool.decide_or]

theorem disjointAccept_computableInPolyTime {X : Type} {enc : X ↪ List Bool}
    (a b d : ℕ) {s t : X → ℕ}
    (hs : ComputableInPolyTime s enc encUnary) (ht : ComputableInPolyTime t enc encUnary) :
    ComputableInPolyTime (fun x => decide (disjointAccept a b d (s x) (t x))) enc encBool := by
  refine decide_forall_fin_computableInPolyTime
    (p := fun (k : Fin ((a + b) ^ d)) x => digit 2 (s x) k = 1 → digit 2 (t x) k ≠ 1) ?_
  intro k
  exact decide_imp_computableInPolyTime
    (unary_eq' (digit_computableInPolyTime k (const 2) hs) (const 1))
    ((bool_not.comp (unary_eq' (digit_computableInPolyTime k (const 2) ht) (const 1))).of_enc_eq
      fun x => by simp)

theorem coverAccept_computableInPolyTime {X : Type} {enc : X ↪ List Bool} (a b d : ℕ)
    {source : X → List Bool} {p q i j v w s t r : X → ℕ}
    (hsource : ComputableInPolyTime source enc encBits)
    (hp : ComputableInPolyTime p enc encUnary) (hq : ComputableInPolyTime q enc encUnary)
    (hi : ComputableInPolyTime i enc encUnary) (hj : ComputableInPolyTime j enc encUnary)
    (hv : ComputableInPolyTime v enc encUnary) (hw : ComputableInPolyTime w enc encUnary)
    (hs : ComputableInPolyTime s enc encUnary) (ht : ComputableInPolyTime t enc encUnary)
    (hr : ComputableInPolyTime r enc encUnary) :
    ComputableInPolyTime (fun x =>
      decide (coverAccept a b d (source x) (p x) (q x) (i x) (j x) (v x) (w x)
        (s x) (t x) (r x))) enc encBool := by
  refine decide_forall_fin_computableInPolyTime
    (p := fun (σ : Fin ((a + b) ^ d)) x => inLayerAccept a b d (i x) σ →
      digit 2 (s x) σ ≠ 1 → digit 2 (t x) σ ≠ 1 →
        ∃ τ : Fin ((a + b) ^ d), digit 2 (r x) τ = 1 ∧
          projectAccept a b d (source x) (p x) (q x) (i x) (j x) (v x) (w x) σ τ) ?_
  intro σ
  have hzero {f : X → ℕ} (hf : ComputableInPolyTime f enc encUnary) :
      ComputableInPolyTime (fun x => decide (digit 2 (f x) σ ≠ 1)) enc encBool :=
    (bool_not.comp (unary_eq' (digit_computableInPolyTime σ (const 2) hf) (const 1))).of_enc_eq
      fun x => by simp
  refine decide_imp_computableInPolyTime
    (inLayerAccept_computableInPolyTime d (const a) (const b) hi (const σ.val))
    (decide_imp_computableInPolyTime (hzero hs) (decide_imp_computableInPolyTime (hzero ht) ?_))
  refine decide_exists_fin_computableInPolyTime
    (p := fun (τ : Fin ((a + b) ^ d)) x => digit 2 (r x) τ = 1 ∧
      projectAccept a b d (source x) (p x) (q x) (i x) (j x) (v x) (w x) σ τ) ?_
  intro τ
  exact bool_and' (unary_eq' (digit_computableInPolyTime τ (const 2) hr) (const 1))
    (projectAccept_computableInPolyTime a b d hsource hp hq hi hj hv hw
      (const σ.val) (const τ.val))

theorem orderedAccept_computableInPolyTime {X : Type} {enc : X ↪ List Bool}
    (c a b ℓ : ℕ) {source : X → List Bool} {x y z : X → ℕ}
    (hs : ComputableInPolyTime source enc encBits)
    (hx : ComputableInPolyTime x enc encUnary) (hy : ComputableInPolyTime y enc encUnary)
    (hz : ComputableInPolyTime z enc encUnary) :
    ComputableInPolyTime (fun w => decide (orderedAccept c a b ℓ (source w) (x w) (y w) (z w)))
      enc encBool := by
  have hp := (header_computableInPolyTime 0).comp hs
  have hq := (header_computableInPolyTime 1).comp hs
  obtain ⟨hix, hvx, hsx⟩ := vertexFields_computableInPolyTime a b ℓ hp hq hx
  obtain ⟨hiy, hvy, hsy⟩ := vertexFields_computableInPolyTime a b ℓ hp hq hy
  obtain ⟨hiz, hvz, hsz⟩ := vertexFields_computableInPolyTime a b ℓ hp hq hz
  have hdistinct := bool_not.comp (unary_eq' hsx hsy)
  unfold orderedAccept
  refine bool_and' (vertexAccept_computableInPolyTime c a b ℓ hp hq hx)
    (bool_and' (vertexAccept_computableInPolyTime c a b ℓ hp hq hy)
      (bool_and' (vertexAccept_computableInPolyTime c a b ℓ hp hq hz)
        (bool_and' (unary_eq' hix hiy)
          (bool_and' (unary_lt' hix hiz)
            (bool_and' (unary_eq' hvx hvy) ?_)))))
  exact bool_and' (agreeAccept_computableInPolyTime (ℓ - 1) hp hq hix hiz hvx hvz)
    (bool_and' (windowAccept_computableInPolyTime (ℓ - 1) hs hp hq hix hiz hvx hvz)
      (bool_and' (disjointAccept_computableInPolyTime a b (ℓ - 1) hsx hsy)
        (bool_and' (hdistinct.of_enc_eq fun w => by simp)
          (coverAccept_computableInPolyTime a b (ℓ - 1) hs hp hq hix hiz hvx hvz hsx hsy hsz))))

/-- Some ordering of the vertex codes `x`, `y`, `z` passes `orderedAccept`: the test that
`{x, y, z}` is a hyperedge. -/
def tripleAccept (c a b ℓ : ℕ) (source : List Bool) (x y z : ℕ) : Prop :=
  orderedAccept c a b ℓ source x y z ∨ orderedAccept c a b ℓ source x z y ∨
  orderedAccept c a b ℓ source y x z ∨ orderedAccept c a b ℓ source y z x ∨
  orderedAccept c a b ℓ source z x y ∨ orderedAccept c a b ℓ source z y x

instance (c a b ℓ : ℕ) (source : List Bool) (x y z : ℕ) :
    Decidable (tripleAccept c a b ℓ source x y z) := inferInstanceAs (Decidable (_ ∨ _))

/-- The `n³`-bit triple table, `n = vertexCount a b ℓ source`: bit `k` is `tripleAccept` on the
three base-`n` digits of `k`, most significant first. -/
def table (c a b ℓ : ℕ) (source : List Bool) : List Bool :=
  let n := vertexCount a b ℓ source
  (List.range (n * (n * n))).map fun k =>
    decide (tripleAccept c a b ℓ source (k / (n * n)) (k % (n * n) / n) (k % (n * n) % n))

/-- The reduction's output on `source`: the vertex count in unary paired with the triple table, for
`ℓ = 2c²` layers and alphabet sizes `7^u` and `2^u`. -/
def encode (c u : ℕ) (source : List Bool) : List Bool :=
  wirePair (List.replicate (vertexCount (7 ^ u) (2 ^ u) (2 * c ^ 2) source) true)
    (table c (7 ^ u) (2 ^ u) (2 * c ^ 2) source)

theorem tripleAccept_computableInPolyTime {X : Type} {enc : X ↪ List Bool}
    (c a b ℓ : ℕ) {source : X → List Bool} {x y z : X → ℕ}
    (hs : ComputableInPolyTime source enc encBits)
    (hx : ComputableInPolyTime x enc encUnary) (hy : ComputableInPolyTime y enc encUnary)
    (hz : ComputableInPolyTime z enc encUnary) :
    ComputableInPolyTime (fun w => decide (tripleAccept c a b ℓ (source w) (x w) (y w) (z w)))
      enc encBool :=
  bool_or' (orderedAccept_computableInPolyTime c a b ℓ hs hx hy hz)
    (bool_or' (orderedAccept_computableInPolyTime c a b ℓ hs hx hz hy)
      (bool_or' (orderedAccept_computableInPolyTime c a b ℓ hs hy hx hz)
        (bool_or' (orderedAccept_computableInPolyTime c a b ℓ hs hy hz hx)
          (bool_or' (orderedAccept_computableInPolyTime c a b ℓ hs hz hx hy)
            (orderedAccept_computableInPolyTime c a b ℓ hs hz hy hx)))))

theorem table_computableInPolyTime (c a b ℓ : ℕ) :
    ComputableInPolyTime (table c a b ℓ) encBits encBits := by
  have hn := vertexCount_computableInPolyTime a b ℓ
  unfold table
  apply mapToBitsWithInput (range.comp (unary_mul' hn (unary_mul' hn hn)))
  have hw := fst encBits encUnary
  have hk := snd encBits encUnary
  have hn := hn.comp hw
  have hn₂ := unary_mul' hn hn
  have hrem := unary_mod' hk hn₂
  exact tripleAccept_computableInPolyTime c a b ℓ hw (unary_div' hk hn₂)
    (unary_div' hrem hn) (unary_mod' hrem hn)

theorem writeTable_computableInPolyTime (c a b ℓ : ℕ) :
    ComputableInPolyTime
      (fun w => wirePair (List.replicate (vertexCount a b ℓ w) true) (table c a b ℓ w))
      encBits encBits := by
  have hheader : ComputableInPolyTime
      (fun w => List.replicate (vertexCount a b ℓ w) true)
      encBits encBits :=
    (bitsReplicate true).comp (vertexCount_computableInPolyTime a b ℓ)
  exact wirePair_computableInPolyTime.comp (hheader.prod (table_computableInPolyTime c a b ℓ))

theorem encode_computableInPolyTime (c u : ℕ) :
    ComputableInPolyTime (encode c u) encBits encBits :=
  writeTable_computableInPolyTime c (7 ^ u) (2 ^ u) (2 * c ^ 2)

end Hardness.FourToOne.HypergraphEncoder
