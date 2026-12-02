import Mathlib.Data.Prod.Basic

/-!
# Deterministic two-prover strategies

This file defines `Strategy X Y A B`, the type of deterministic strategies for a two-prover game
with question sets `X`, `Y` and answer sets `A`, `B`.  It depends on no particular game model.
-/

namespace Games

/-- A deterministic two-prover strategy: Alice's answer function `X → A` paired with Bob's
answer function `Y → B`. -/
abbrev Strategy (X Y A B : Type*) :=
  Prod (X → A) (Y → B)

end Games
