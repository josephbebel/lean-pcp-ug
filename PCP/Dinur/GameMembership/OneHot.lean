import PCP.Dinur.GameMembership.Codec

/-!
# Semantics of one-hot labeling tables

A dense bit table with exactly one selected label per row is the table of a unique labeling; a
certificate of two such tables is exactly an encoded assignment of a bundled game.
-/

namespace PCP.Dinur
section

/-- `bits` is an `n × s` bit table (row-major, length `n * s`) with exactly one `true` entry in
each row. -/
def OneHotRows (n s : ℕ) (bits : List Bool) : Prop :=
  bits.length = n * s ∧
    ∀ a : Fin n, ∃! α : Fin s,
      UniqueGames.DKKMS.bitAt bits (finProdFinEquiv (a, α)) = true

/-- The table of a labeling selects exactly its prescribed label in each row. -/
theorem oneHotRows_of_label (n s : ℕ) (f : Fin n → Fin s) :
    OneHotRows n s
      (List.ofFn fun i : Fin (n * s) =>
        decide ((finProdFinEquiv.symm i).2 = f (finProdFinEquiv.symm i).1)) := by
  let bits := List.ofFn fun i : Fin (n * s) =>
    decide ((finProdFinEquiv.symm i).2 = f (finProdFinEquiv.symm i).1)
  have hread (a : Fin n) (α : Fin s) :
      UniqueGames.DKKMS.bitAt bits (finProdFinEquiv (a, α)) = decide (α = f a) := by
    simp only [bits, UniqueGames.DKKMS.bitAt_ofFn, Equiv.symm_apply_apply]
  constructor
  · simp
  · intro a
    refine ⟨f a, ?_, ?_⟩
    · change UniqueGames.DKKMS.bitAt bits (finProdFinEquiv (a, f a)) = true
      rw [hread]
      simp
    · intro α hα
      change UniqueGames.DKKMS.bitAt bits (finProdFinEquiv (a, α)) = true at hα
      rw [hread] at hα
      exact of_decide_eq_true hα

/-- A full-length one-hot table is exactly the table of a unique row labeling. -/
theorem oneHotRows_iff_label (n s : ℕ) (bits : List Bool) :
    OneHotRows n s bits ↔
      ∃ f : Fin n → Fin s,
        bits = List.ofFn (fun i : Fin (n * s) =>
          decide ((finProdFinEquiv.symm i).2 = f (finProdFinEquiv.symm i).1)) := by
  classical
  constructor
  · rintro ⟨hlen, hrows⟩
    let f : Fin n → Fin s := fun a => (hrows a).choose
    refine ⟨f, ?_⟩
    apply List.ext_getElem
    · simp [hlen]
    · intro i hi hj
      let p : Fin n × Fin s := finProdFinEquiv.symm ⟨i, by omega⟩
      have hidx : (finProdFinEquiv p).val = i := by
        simp [p, Nat.mod_add_div]
      have hselected : UniqueGames.DKKMS.bitAt bits (finProdFinEquiv (p.1, f p.1)) = true :=
        (hrows p.1).choose_spec.1
      have hiff : UniqueGames.DKKMS.bitAt bits i = true ↔ p.2 = f p.1 := by
        constructor
        · intro hbit
          apply (hrows p.1).choose_spec.2
          rwa [← hidx] at hbit
        · intro heq
          rw [← hidx]
          have hp : p = (p.1, f p.1) := Prod.ext rfl heq
          rw [hp]
          exact hselected
      simp only [List.getElem_ofFn]
      change bits[i] = decide (p.2 = f p.1)
      have hbit : UniqueGames.DKKMS.bitAt bits i = bits[i] := by
        exact List.getD_eq_getElem bits false hi
      rw [hbit] at hiff
      cases hb : bits[i] with
      | false =>
        have hne : p.2 ≠ f p.1 := by
          intro he
          have htrue := hiff.mpr he
          simp [hb] at htrue
        simp [hne]
      | true =>
        have he := hiff.mp hb
        simp [he]
  · rintro ⟨f, rfl⟩
    exact oneHotRows_of_label n s f

/-- `y` is a well-formed certificate for `G`: of length `nA·sA + nB·sB`, made of an `nA × sA`
one-hot table followed by an `nB × sB` one-hot table. -/
def ValidBundledGameWitness (G : UniqueGames.DKKMS.BundledGame) (y : List Bool) : Prop :=
  y.length = G.nA * G.sA + G.nB * G.sB ∧
    OneHotRows G.nA G.sA (y.take (G.nA * G.sA)) ∧
    OneHotRows G.nB G.sB (y.drop (G.nA * G.sA))

/-- The local one-hot checks recover exactly the encoded finite assignments. -/
theorem validBundledGameWitness_iff (G : UniqueGames.DKKMS.BundledGame) (y : List Bool) :
    ValidBundledGameWitness G y ↔
      ∃ c : Games.LabelCover.Assignment G.game, bundledGameWitness G c = y := by
  constructor
  · rintro ⟨hlen, hleft, hright⟩
    obtain ⟨fA, hfA⟩ := (oneHotRows_iff_label G.nA G.sA _).mp hleft
    obtain ⟨fB, hfB⟩ := (oneHotRows_iff_label G.nB G.sB _).mp hright
    let c : Games.LabelCover.Assignment G.game := ⟨fA, fB⟩
    refine ⟨c, ?_⟩
    have hA : y.take (G.nA * G.sA) = bundledGameLeftWitness G c := by
      exact hfA
    have hB : y.drop (G.nA * G.sA) = bundledGameRightWitness G c := by
      exact hfB
    calc
      bundledGameWitness G c =
          bundledGameLeftWitness G c ++ bundledGameRightWitness G c := rfl
      _ = y.take (G.nA * G.sA) ++ y.drop (G.nA * G.sA) := by rw [hA, hB]
      _ = y := List.take_append_drop _ _
  · rintro ⟨c, rfl⟩
    refine ⟨bundledGameWitness_length G c, ?_, ?_⟩
    · have hlen : (bundledGameLeftWitness G c).length = G.nA * G.sA := by
        simp [bundledGameLeftWitness]
      change OneHotRows G.nA G.sA
        ((bundledGameLeftWitness G c ++ bundledGameRightWitness G c).take
          (G.nA * G.sA))
      rw [← hlen, List.take_append_of_le_length (by omega)]
      simp only [List.take_length]
      exact oneHotRows_of_label G.nA G.sA c.labelA
    · have hlen : (bundledGameLeftWitness G c).length = G.nA * G.sA := by
        simp [bundledGameLeftWitness]
      change OneHotRows G.nB G.sB
        ((bundledGameLeftWitness G c ++ bundledGameRightWitness G c).drop
          (G.nA * G.sA))
      rw [← hlen, List.drop_append]
      simp only [Nat.sub_self, List.drop_zero, List.drop_length, List.nil_append]
      exact oneHotRows_of_label G.nB G.sB c.labelB

/-- For every question wirePair `e` present in the edge table `eb` and every label wirePair `q`, if the
certificate `y` selects `q.1` at `e.1` (left table) and `q.2` at `e.2` (right table), then `q`
is allowed at `e` in the constraint table `cb`. -/
def GameEdgeWitnessAccepted (nA nB sA sB : ℕ)
    (eb cb y : List Bool) : Prop :=
  ∀ e : Fin nA × Fin nB, ∀ q : Fin sA × Fin sB,
    UniqueGames.DKKMS.bitAt eb (finProdFinEquiv e) = true →
    UniqueGames.DKKMS.bitAt (y.take (nA * sA)) (finProdFinEquiv (e.1, q.1)) = true →
    UniqueGames.DKKMS.bitAt (y.drop (nA * sA)) (finProdFinEquiv (e.2, q.2)) = true →
    UniqueGames.DKKMS.bitAt cb
      (finProdFinEquiv (finProdFinEquiv e, finProdFinEquiv q)) = true

/-- On an encoded assignment, the local bit implication is exactly satisfaction. -/
theorem gameEdgeWitnessAccepted_iff_satisfies (G : UniqueGames.DKKMS.BundledGame)
    (c : Games.LabelCover.Assignment G.game) :
    GameEdgeWitnessAccepted G.nA G.nB G.sA G.sB
      G.edgeBits G.constraintBits (bundledGameWitness G c) ↔
      ∀ e ∈ G.game.edges, G.game.satisfies c e := by
  have hleft : (bundledGameWitness G c).take (G.nA * G.sA) =
      bundledGameLeftWitness G c := by
    simp [bundledGameWitness, bundledGameLeftWitness]
  have hright : (bundledGameWitness G c).drop (G.nA * G.sA) =
      bundledGameRightWitness G c := by
    simp [bundledGameWitness, bundledGameLeftWitness]
  have hedge (e : Fin G.nA × Fin G.nB) :
      UniqueGames.DKKMS.bitAt G.edgeBits (finProdFinEquiv e) = true ↔
        e ∈ G.game.edges := by
    simp only [UniqueGames.DKKMS.BundledGame.edgeBits, UniqueGames.DKKMS.bitAt_ofFn,
      Equiv.symm_apply_apply, decide_eq_true_eq]
  have hA (a : Fin G.nA) (α : Fin G.sA) :
      UniqueGames.DKKMS.bitAt (bundledGameLeftWitness G c) (finProdFinEquiv (a, α)) = true ↔
        α = c.labelA a := by
    simp only [bundledGameLeftWitness, UniqueGames.DKKMS.bitAt_ofFn,
      Equiv.symm_apply_apply, decide_eq_true_eq]
  have hB (b : Fin G.nB) (β : Fin G.sB) :
      UniqueGames.DKKMS.bitAt (bundledGameRightWitness G c) (finProdFinEquiv (b, β)) = true ↔
        β = c.labelB b := by
    simp only [bundledGameRightWitness, UniqueGames.DKKMS.bitAt_ofFn,
      Equiv.symm_apply_apply, decide_eq_true_eq]
  have hconstraint (e : Fin G.nA × Fin G.nB)
      (q : Fin G.sA × Fin G.sB) :
      UniqueGames.DKKMS.bitAt G.constraintBits
        (finProdFinEquiv (finProdFinEquiv e, finProdFinEquiv q)) = true ↔
        q ∈ G.game.constraint e := by
    simp only [UniqueGames.DKKMS.BundledGame.constraintBits, UniqueGames.DKKMS.bitAt_ofFn,
      Equiv.symm_apply_apply, decide_eq_true_eq]
  simp only [GameEdgeWitnessAccepted, hleft, hright]
  constructor
  · intro h e he
    have hchosen := h e (c.labelA e.1, c.labelB e.2)
      ((hedge e).2 he)
      ((hA e.1 (c.labelA e.1)).2 rfl)
      ((hB e.2 (c.labelB e.2)).2 rfl)
    exact (hconstraint e _).1 hchosen
  · intro h e q he ha hb
    have hqa := (hA e.1 q.1).1 ha
    have hqb := (hB e.2 q.2).1 hb
    apply (hconstraint e q).2
    rcases q with ⟨α, β⟩
    dsimp at hqa hqb ⊢
    rw [hqa, hqb]
    exact h e ((hedge e).1 he)

end
end PCP.Dinur
