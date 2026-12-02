import PCP.Verifier.Query

/-!
# Preprocessing the input of a query PCP verifier

Pullback precomposes the input to the query map, the local decision predicate,
and the proof validity relation. The proof and random tape types are shared.
-/

namespace PCP.QueryPCPVerifier

variable {X Y Rand : Type*} {p a q : ℕ} [Fintype Rand]

/-- Run a verifier on the image of its input under `f`. -/
def comap (V : QueryPCPVerifier Y p a q Rand) (f : X → Y) :
    QueryPCPVerifier X p a q Rand where
  query x := V.query (f x)
  acceptLocal x := V.acceptLocal (f x)
  validProof x := V.validProof (f x)

@[simp]
theorem comap_hasValidProof (V : QueryPCPVerifier Y p a q Rand) (f : X → Y) (x : X) :
    (V.comap f).HasValidProof x ↔ V.HasValidProof (f x) :=
  Iff.rfl

theorem CompletenessOne.comap {V : QueryPCPVerifier Y p a q Rand} (hV : V.CompletenessOne)
    (f : X → Y) : (V.comap f).CompletenessOne :=
  fun x hx => hV (f x) hx

theorem Soundness.comap {V : QueryPCPVerifier Y p a q Rand} {s : ℝ} (hV : V.Soundness s)
    (f : X → Y) : (V.comap f).Soundness s :=
  fun x hx proof => hV (f x) hx proof

end PCP.QueryPCPVerifier
