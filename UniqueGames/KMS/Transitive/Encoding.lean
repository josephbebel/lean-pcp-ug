import UniqueGames.KMS.Transitive.Bundled
import UniqueGames.DKKMS.GameEncoding

/-!
# An instance encoding for the transitive 2-to-2 games

`Hardness.IndependentSetPoly` states the Independent Set and Vertex Cover consequences in terms of
`GapReducesPoly`, which needs an `InstanceEncoding` of the target. The Khot–Minzer–Safra reduction
`UniqueGames.KMS.Reduction.kms_main_hardness_of_regularGap3Lin` produces games of type
`UniqueGames.KMS.TransitiveGame.BundledGame`, which differs from `UniqueGames.DKKMS.BundledGame`.
This file defines an injective bit-string encoder `TransitiveGame.encode` (the three sizes in
unary, then the table of edge constraints) and the resulting encoding `transitiveGameEncoding`.

## Implementation notes

A `TransitiveGame.Game` has five fields: `edge`, and the proof fields `valid_edge`, `diagonal`,
`symmetric` and `transitive`. A decoder rebuilding a game from bits would have to decide all four
laws. `InstanceEncoding` only asks for a decoder with `decode? (encode s) = some s`, not a
computable one, and `GapReducesPoly` places its polynomial-time requirement on the reduction map
`f : List Bool → List Bool`, not on decoding. So `transitiveGameEncoding` is built from the
injective encoder by `UniqueGames.DKKMS.InstanceEncoding.ofInjective`, which defines the decoder
by classical choice; the encoder itself is an explicit bit layout.
-/

namespace UniqueGames.KMS

open DKKMS

noncomputable section

/-! ## Injective encoders for lists

Both are the same fold: cons a `wirePair`-wrapped item onto the encoding of the tail.  `wirePair x y` has
length `2 * x.length + 2 + y.length ≥ 2`, so it is never `[]`, which is what separates the empty
list from a nonempty one. -/

/-- Encode a list of bit strings by right-folding `wirePair`. -/
def encodeBlobs : List (List Bool) → List Bool
  | [] => []
  | x :: xs => wirePair x (encodeBlobs xs)

theorem pair_ne_nil (x y : List Bool) : wirePair x y ≠ [] := by
  intro h
  have := congrArg List.length h
  simp [wirePair_length] at this

theorem encodeBlobs_injective : Function.Injective encodeBlobs := by
  intro l₁
  induction l₁ with
  | nil =>
      intro l₂ h
      cases l₂ with
      | nil => rfl
      | cons y ys => exact absurd h.symm (pair_ne_nil y (encodeBlobs ys))
  | cons x xs ih =>
      intro l₂ h
      cases l₂ with
      | nil => exact absurd h (pair_ne_nil x (encodeBlobs xs))
      | cons y ys =>
          obtain ⟨hx, htail⟩ := wirePair_inj h
          rw [hx, ih htail]

/-- Encode a list of naturals in unary, joined by `wirePair`. -/
def encodeNats (l : List ℕ) : List Bool :=
  encodeBlobs (l.map DKKMS.unary)

theorem unary_injective : Function.Injective DKKMS.unary := by
  intro a b h
  have := congrArg List.length h
  simpa [DKKMS.length_unary] using this

theorem encodeNats_injective : Function.Injective encodeNats := by
  intro l₁ l₂ h
  have hmap := encodeBlobs_injective h
  exact List.map_injective_iff.mpr unary_injective hmap

/-- Encode a function between finite types by its value table. -/
def encodeFinFun {n m : ℕ} (f : Fin n → Fin m) : List Bool :=
  encodeNats (List.ofFn fun i => (f i).val)

theorem encodeFinFun_injective {n m : ℕ} :
    Function.Injective (encodeFinFun (n := n) (m := m)) := by
  intro f g h
  have hlist := encodeNats_injective h
  have := List.ofFn_injective hlist
  funext i
  exact Fin.ext (congrFun this i)

namespace TransitiveGame

/-- Two games with the same edge map are equal, since the other four fields are proofs. -/
theorem Game.ext' {α : Type*} {n t : ℕ} {G₁ G₂ : Game α n t}
    (h : G₁.edge = G₂.edge) : G₁ = G₂ := by
  obtain ⟨e₁, v₁, d₁, s₁, t₁⟩ := G₁
  obtain ⟨e₂, v₂, d₂, s₂, t₂⟩ := G₂
  simp only at h
  subst h
  rfl

/-! ## Encoding one constraint

The tag distinguishes the three cases and is recovered by `pair_inj`; the payload is a value
table, injective by `encodeFinFun_injective`.  A permutation is encoded by its underlying
function, which determines it by `Equiv.ext`. -/

/-- Encode an optional constraint: tag `[]` for absent, `[true]` for a `1`-to-`1` permutation,
`[true, true]` for a `2`-to-`2` pair of projections. -/
def encodeOptConstraint {n t : ℕ} : Option (Constraint n t) → List Bool
  | none => wirePair [] []
  | some (.oneToOne σ) => wirePair [true] (encodeFinFun (fun i => σ i))
  | some (.twoToTwo π₁ π₂) => wirePair [true, true] (wirePair (encodeFinFun π₁) (encodeFinFun π₂))

theorem encodeOptConstraint_injective {n t : ℕ} :
    Function.Injective (encodeOptConstraint (n := n) (t := t)) := by
  intro c₁ c₂ h
  match c₁, c₂ with
  | none, none => rfl
  | none, some (.oneToOne _) => simp [encodeOptConstraint] at h; exact absurd (wirePair_inj h).1 (by simp)
  | none, some (.twoToTwo _ _) => exact absurd (wirePair_inj h).1 (by simp)
  | some (.oneToOne _), none => exact absurd (wirePair_inj h).1 (by simp)
  | some (.twoToTwo _ _), none => exact absurd (wirePair_inj h).1 (by simp)
  | some (.oneToOne _), some (.twoToTwo _ _) =>
      exact absurd (wirePair_inj h).1 (by simp)
  | some (.twoToTwo _ _), some (.oneToOne _) =>
      exact absurd (wirePair_inj h).1 (by simp)
  | some (.oneToOne σ₁), some (.oneToOne σ₂) =>
      have hfun := encodeFinFun_injective (wirePair_inj h).2
      exact congrArg _ (congrArg Constraint.oneToOne (Equiv.ext (congrFun hfun)))
  | some (.twoToTwo a₁ b₁), some (.twoToTwo a₂ b₂) =>
      obtain ⟨ha, hb⟩ := wirePair_inj (wirePair_inj h).2
      rw [encodeFinFun_injective ha, encodeFinFun_injective hb]

/-! ## Encoding the whole instance -/

/-- The `V * V` entry table of the edge map, laid out along `finProdFinEquiv`. -/
def edgeTableBits (G : BundledGame) : List Bool :=
  encodeBlobs (List.ofFn fun i : Fin (G.vertexCard * G.vertexCard) =>
    encodeOptConstraint (G.game.edge (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2))

/-- The bit-string encoding: the three sizes in unary, then the edge table. -/
def encode (G : BundledGame) : List Bool :=
  wirePair (DKKMS.unary G.vertexCard)
    (wirePair (DKKMS.unary G.alphabetCard)
      (wirePair (DKKMS.unary G.quotientCard) (edgeTableBits G)))

/-- The edge table determines the edge map. -/
theorem edge_eq_of_edgeTableBits {G₁ G₂ : BundledGame}
    (hV : G₁.vertexCard = G₂.vertexCard) (hn : G₁.alphabetCard = G₂.alphabetCard)
    (ht : G₁.quotientCard = G₂.quotientCard)
    (h : edgeTableBits G₁ = edgeTableBits G₂) : HEq G₁.game.edge G₂.game.edge := by
  obtain ⟨V₁, n₁, t₁, g₁⟩ := G₁
  obtain ⟨V₂, n₂, t₂, g₂⟩ := G₂
  simp only at hV hn ht h
  subst hV; subst hn; subst ht
  simp only [heq_eq_eq]
  have hlist := encodeBlobs_injective h
  have hfn := List.ofFn_injective hlist
  funext u v
  have := congrFun hfn (finProdFinEquiv (u, v))
  simp only [Equiv.symm_apply_apply] at this
  exact encodeOptConstraint_injective this

/-- The encoding of bundled transitive games is injective. -/
theorem encode_injective : Function.Injective encode := by
  intro G₁ G₂ h
  obtain ⟨hV, h₁⟩ := wirePair_inj h
  obtain ⟨hn, h₂⟩ := wirePair_inj h₁
  obtain ⟨ht, htable⟩ := wirePair_inj h₂
  have hV' : G₁.vertexCard = G₂.vertexCard := unary_injective hV
  have hn' : G₁.alphabetCard = G₂.alphabetCard := unary_injective hn
  have ht' : G₁.quotientCard = G₂.quotientCard := unary_injective ht
  have hedge := edge_eq_of_edgeTableBits hV' hn' ht' htable
  obtain ⟨V₁, n₁, t₁, g₁⟩ := G₁
  obtain ⟨V₂, n₂, t₂, g₂⟩ := G₂
  simp only at hV' hn' ht' hedge
  subst hV'; subst hn'; subst ht'
  simp only [heq_eq_eq] at hedge
  exact congrArg _ (Game.ext' hedge)

end TransitiveGame

/-- The instance encoding of `TransitiveGame.BundledGame` obtained from the injective encoder
`TransitiveGame.encode`. -/
def transitiveGameEncoding : InstanceEncoding TransitiveGame.BundledGame :=
  InstanceEncoding.ofInjective TransitiveGame.encode TransitiveGame.encode_injective

/-- The one-vertex, one-label game, bundled. It shows that `TransitiveGame.BundledGame` is
nonempty, which `GapReducesPoly.gapReduces` needs to produce a total map into it. -/
def trivialBundledGame : TransitiveGame.BundledGame where
  vertexCard := 1
  alphabetCard := 1
  quotientCard := 1
  game := TransitiveGame.trivialGame

instance : Nonempty TransitiveGame.BundledGame := ⟨trivialBundledGame⟩

end

end UniqueGames.KMS
