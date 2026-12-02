import UniqueGames.AKKSTV.Basic
import UniqueGames.AKKSTV.Coordinates
import UniqueGames.AKKSTV.FeigeLovasz.Duality
import UniqueGames.AKKSTV.FeigeLovasz.Relaxation
import UniqueGames.AKKSTV.FeigeLovasz.Repetition
import UniqueGames.AKKSTV.FeigeLovasz.StrongDuality
import UniqueGames.AKKSTV.Section2.Claim27
import UniqueGames.AKKSTV.Section2.Lemma21
import UniqueGames.AKKSTV.Section2.Lemma22
import UniqueGames.AKKSTV.Section2.LogarithmicRounding
import UniqueGames.AKKSTV.Section2.Main
import UniqueGames.AKKSTV.Section2.Matching
import UniqueGames.AKKSTV.Section3.HigherOrderRounding
import UniqueGames.AKKSTV.Section3.MomentExtension
import UniqueGames.AKKSTV.Section3.MomentSymmetrization
import UniqueGames.AKKSTV.Section3.ShiftInvariantEmbedding
import UniqueGames.AKKSTV.Section3.ShiftInvariantRounding
import UniqueGames.AKKSTV.Section3.ShiftSymmetrization
import UniqueGames.AKKSTV.Section4.OrthogonalizingCorrection
import UniqueGames.AKKSTV.Section4.RelaxationConversion
import UniqueGames.AKKSTV.Section4.RelaxationGap
import UniqueGames.AKKSTV.Section4.VertexOrthogonalization

/-!
# Arora–Khot–Kolla–Steurer–Tulsiani–Vishnoi, unique games on expanding constraint graphs

Imports every module of the `UniqueGames/AKKSTV` component, the formalization of Arora, Khot,
Kolla, Steurer, Tulsiani, Vishnoi, *Unique Games on Expanding Constraint Graphs are Easy*
(STOC 2008): the rounding guarantee `1 − O((η/λ) log(λ/η))` for unique games on expanders
(Theorem 2.4), its shift-invariant variant (Section 3), the Feige–Lovász bound and the relaxation
conversion of Section 4, and parallel repetition for expanding unique games (Theorem 4.3).
-/
