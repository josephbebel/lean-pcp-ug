import UniqueGames.KhotMoshkovitz.BoundaryBound
import UniqueGames.KhotMoshkovitz.Consistency.AmbientRejection
import UniqueGames.KhotMoshkovitz.Consistency.BlockSampling
import UniqueGames.KhotMoshkovitz.Consistency.Boundary
import UniqueGames.KhotMoshkovitz.Consistency.FixedProtected
import UniqueGames.KhotMoshkovitz.Consistency.MaskRecombination
import UniqueGames.KhotMoshkovitz.Consistency.Moments
import UniqueGames.KhotMoshkovitz.Consistency.PrivateMatching
import UniqueGames.KhotMoshkovitz.Consistency.QueryLaw
import UniqueGames.KhotMoshkovitz.Consistency.QueryMarginals
import UniqueGames.KhotMoshkovitz.Consistency.Rejection
import UniqueGames.KhotMoshkovitz.Consistency.Sampling
import UniqueGames.KhotMoshkovitz.Consistency.Symmetry
import UniqueGames.KhotMoshkovitz.Constraint.Completion
import UniqueGames.KhotMoshkovitz.Constraint.GeneralBoundary
import UniqueGames.KhotMoshkovitz.Constraint.JointLaw
import UniqueGames.KhotMoshkovitz.Constraint.Test
import UniqueGames.KhotMoshkovitz.Extractor.Obstruction
import UniqueGames.KhotMoshkovitz.Extractor.Probabilistic
import UniqueGames.KhotMoshkovitz.Information.Increment
import UniqueGames.KhotMoshkovitz.Information.Pinsker
import UniqueGames.KhotMoshkovitz.Information.Posterior
import UniqueGames.KhotMoshkovitz.Information.Subsets
import UniqueGames.KhotMoshkovitz.RealCode
import UniqueGames.KhotMoshkovitz.Reduction
import UniqueGames.KhotMoshkovitz.RejectionEvent
import UniqueGames.KhotMoshkovitz.Tests

/-!
# Khot–Moshkovitz, candidate hard unique game (2015)

This file imports every module of the `UniqueGames/KhotMoshkovitz` component, the formalization of
parts of Khot–Moshkovitz, *Candidate Hard Unique Game*: the real code and its folding identities,
the soundness estimates for its local tests (Lemma 4.1 for the low boundary test, Lemmas 5.1 and
5.2 for the constraint and general low boundary tests, Lemma 6.1 for the two-block consistency
test), the information-theoretic Lemmas 8.4–8.6, and a finite obstruction showing that Lemma 8.1
fails at the parameters of the construction
(`UniqueGames/KhotMoshkovitz/ERRATA.md` E238). The paper's main theorem is not formalized.
-/
