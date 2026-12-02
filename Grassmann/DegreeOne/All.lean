import Grassmann.DegreeOne.Abelian
import Grassmann.DegreeOne.Basic
import Grassmann.DegreeOne.BinaryClassification
import Grassmann.DegreeOne.CoordinateEquiv
import Grassmann.DegreeOne.Duality
import Grassmann.DegreeOne.GrassmannGraph
import Grassmann.DegreeOne.Johnson
import Grassmann.DegreeOne.Multislice
import Grassmann.DegreeOne.MultisliceClassification
import Grassmann.DegreeOne.Polar
import Grassmann.DegreeOne.Polar.Classification
import Grassmann.DegreeOne.Polar.Complement
import Grassmann.DegreeOne.Polar.CoordinateClassification
import Grassmann.DegreeOne.Polar.MixedReductionOverlap
import Grassmann.DegreeOne.Polar.PointFibres
import Grassmann.DegreeOne.Polar.PointReductionOverlap
import Grassmann.DegreeOne.Polar.PointTransport
import Grassmann.DegreeOne.Polar.RankThree.Classification
import Grassmann.DegreeOne.Polar.RankThree.PackedBytes
import Grassmann.DegreeOne.Polar.RankThree.PackedSearch
import Grassmann.DegreeOne.Polar.RankThree.VerifiedBlocks
import Grassmann.DegreeOne.Polar.RankThree.WitnessBlocks
import Grassmann.DegreeOne.Polar.RankThreeCounterexample
import Grassmann.DegreeOne.Polar.RankThreeCounts
import Grassmann.DegreeOne.Polar.RankThreeForms
import Grassmann.DegreeOne.Polar.RankThreeGeometry
import Grassmann.DegreeOne.Polar.RankThreeIncidence
import Grassmann.DegreeOne.Polar.RankThreeReconstruction
import Grassmann.DegreeOne.Polar.RankThreeSearch
import Grassmann.DegreeOne.Polar.RankThreeSectionCodes
import Grassmann.DegreeOne.Polar.RankThreeWitnesses
import Grassmann.DegreeOne.Polar.RankTwoClassification
import Grassmann.DegreeOne.Polar.RankTwoGeometry
import Grassmann.DegreeOne.Polar.ReducedClassification
import Grassmann.DegreeOne.Polar.ReducedSections
import Grassmann.DegreeOne.Polar.Reductions
import Grassmann.DegreeOne.Polar.ReverseReduction
import Grassmann.DegreeOne.Polar.SectionClassification
import Grassmann.DegreeOne.Polar.SplitCoordinates
import Grassmann.DegreeOne.RankTwoReduction
import Grassmann.DegreeOne.SemilinearTransport
import Grassmann.DegreeOne.SmallSymmetricGroups
import Grassmann.DegreeOne.SymmetricGroup

/-!
# Boolean degree-one functions on association schemes

The release includes the Johnson and abelian classifications, the binary
Grassmann classification, and the symmetric-group and multislice
classifications. The symmetric-group proof uses Birkhoff's theorem to
find a 1-coset in the support and removes these cosets successively.
The multislice proof lifts colourings to permutations and descends the
row and column alternatives along the colour blocks.
Grassmann duality exchanges the rank and codimension, so quotient induction
reduces classification to one rank-two coordinate case.
For polar spaces the finite two-phase reduction records each eligible point
addition or subtraction. The transport and reduction theorems use the ambient
binary Grassmann classification at all ranks and codimensions at least two.
Complementary maximal isotropic flats give an ambient linear extension of
functions that restrict to linear functionals on every maximal isotropic flat.
The finite reduction sequence reaches a constant or a hyperplane indicator
up to complement. Reversing the point operations recovers the five forms
in Filmus–Ihringer Theorem 5.2 for `2 ≤ k ≤ n - 2`.
The exceptional rank-two case follows from a matching between the two
families of maximal planes.
In rank three, the checked finite geometry gives a 30-space counterexample
to the original five forms. The corrected classification allows disjoint
unions of basic sections and their complements. Checked incidence relations
reconstruct all rank-three values from 35 selected planes, and the kernel
verifies a section witness for every code returned by the finite search.
-/
