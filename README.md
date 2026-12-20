# PCPs, Unique Games, and Related Mathematics in Lean

This project formalizes selected results from the literature on probabilistically
checkable proofs (PCPs), Unique Games, and hardness of approximation in Lean 4.
It includes reusable libraries for Boolean and slice Fourier analysis, Grassmann
geometry, Gaussian analysis, finite probability, error-correcting codes, and
expanders. The [proof scope](#proof-scope) describes the results and their
assumptions.

## Browse the libraries

- **Gaussian analysis.** Ornstein–Uhlenbeck operators, Hermite expansions,
  Gaussian integration by parts, and Bobkov's functional inequality for
  Lipschitz functions. [Gaussian library](Gaussian) ·
  [Bobkov's inequality](Gaussian/Isoperimetry/LipschitzEndpoint.lean)
- **Slices and multislices.** Sharp transposition spectral gaps, edge
  expansion, and the classification of maximum independent sets on the
  balanced three-color multislice. [Spectral library](Slice/FKN/Spectrum) ·
  [Independent-set classification](Slice/BKM/Gap/Uniqueness.lean)
- **Grassmann and matrix geometry.** Boolean degree-one classifications
  and the exact spectrum of rank-one adjacency over finite fields.
  [Degree-one classifications](Grassmann/DegreeOne) ·
  [Rank-one graph spectrum](ForMathlib/LinearAlgebra/Matrix/RankOneAdjacency.lean)
- **Invariance principles.** Quantitative comparisons of low-influence
  functions on the slice with their Boolean cube and Gaussian extensions.
  [Invariance library](Invariance) ·
  [Both endpoints of the FKMW comparison](Invariance/FKMW/Theorem/Both.lean)

## Building

Install Lean `leanprover/lean4:v4.37.0` with elan. This export uses mathlib `v4.37.0`.

Run `python3 scripts/frontier_compat.py` to prepare the pinned CSLib Frontier
and Representation Theory checkouts for this toolchain and register them with Lake.

Run `lake exe cache get` and `lake build`. Keep the checked-in `lake-manifest.json` to preserve the dependency revisions.

Dependencies besides mathlib:

- `cslib`: CSLib's stable release for the repository's Lean toolchain.
- `cslib-frontier`: CSLib Frontier's computability and complexity libraries.
- `grassmann-degree-one`: Yuval Filmus's formalization, pinned to the
  Lean 4.37-compatible fork. Its restriction theorem extends the binary
  rank-four base case.
  [Compatibility release](https://github.com/josephbebel/grassmann-degree-one/tree/v4.37.0)
- `RepresentationTheoryFormalization`: the Apache-2.0 formalization of
  Etingof's representation theory used for Young's rule and Specht
  branching. This repository ships a Lean 4.37 compatibility patch.
  [Pinned source](https://github.com/mathlib-initiative/EtingofRepresentationTheory/tree/f2a70d2fc4095b97b76c176f2353b8e5e8545f45)

## Proof scope

The release contains selected theorem statements and the modules needed to
prove them. Some finite verifications use `native_decide`, which uses Lean's
compiler. Check the statement and `#print axioms` for the declarations you use.

- The corrected ABSSW verifier gives a finite 251-query binary PCP for
  graph 3-colourability at every input size, with perfect completeness,
  a uniform soundness gap of `10⁻²¹`, polynomial proof length, and
  logarithmic random-tape length. Below `2^2047`, the construction pads
  the input graph with isolated vertices. Each ZERO decision depends only
  on its deduplicated binary proof query trace. The two ZERO
  calls admit a common self-correction shift with a bound on their combined
  error and on the fraction of shifts below any positive error budget.
  [Section 7 theorem](PCP/ABSSW/Section7/AllSizes.lean) ·
  [Validity trace](PCP/ABSSW/Algorithm8/Corrected/ValidityTrace.lean) ·
  [Properness trace](PCP/ABSSW/Algorithm8/Corrected/PropernessTrace.lean) ·
  [Common shift](PCP/ABSSW/Endgame/SharedShift.lean)
- BGHSV05 Theorem 2.5 covers the verifier family and query, randomness, and
  proof-length bounds. The running-time field is nominal in this model.
  [Verifier definition](PCP/BGHSV05/Theorem25/Parameters.lean#L74)
- The multislice fourth-moment estimate uses the degree-one symmetric-group
  theorem and accounts for the small dimensions. [Fourth-moment theorem](Slice/FKN/FOW18.lean#L596)
- For the Rich Games hypercontractivity theorem on the symmetric group, the
  degree-two case covers every `n ≥ 4`. [Degree-two theorem](Slice/SymmetricGroup/DegreeTwo/Endpoint.lean)
- The Rich Games fourth-moment bound also holds for degrees `3 ≤ d ≤ 6`
  throughout the domain `d ≤ n`.
  [Degrees three through five](Slice/SymmetricGroup/ThreeToFive.lean) ·
  [Degree six](Slice/SymmetricGroup/DegreeSix.lean)
- For two-to-one maps, the fourth-moment bound of Theorem 2.13 holds
  when `2d ≤ n` and either `d ≤ 3` or `2n ≤ 2^(38d)`. This gives
  Lemmas 3.1 and 3.2 for cutoff `d ≤ 1` in every dimension and for larger
  cutoffs when `2(n - 1) ≤ 2^(76d)`.
  [Two-to-one fourth moment](Slice/SymmetricGroup/TwoToOneFourthMoment.lean) ·
  [Analytic lemmas](UniqueGames/RichGames/Section4/AnalyticRange.lean)
- The Rich Games weighted long-code test has permutation constraints and
  satisfies the completeness bound of Section 5.1. Its two sampling
  presentations give the same game. The soundness proof of Section 5.2
  decodes an accepting assignment on a rich source instance whenever the
  chosen cutoff and source size satisfy the analytic range above.
  The reduction theorem covers every positive source dimension given the
  eventual two-to-one fourth-moment bound at each fixed even degree.
  Appendix B supplies the Rich 2-to-1 construction and its pointwise
  value bounds.
  [Weighted test](UniqueGames/RichGames/LongCodeTest.lean) ·
  [Influential edges](UniqueGames/RichGames/InfluentialEdges.lean) ·
  [Soundness in the verified range](UniqueGames/RichGames/LongCodeSoundnessRange.lean) ·
  [Reduction from the fourth-moment bound](UniqueGames/RichGames/WeightedReduction.lean) ·
  [Appendix B](UniqueGames/RichGames/Conjectures.lean)
- For binary bilinear forms graphs, the degree-one Boolean functions are
  precisely the generalized crosses. The stability theorem bounds the
  distance to this class by a modulus of the high-rank Fourier tail at each fixed width.
  [Classification](Grassmann/BilinearForms/Paper/DegreeOne.lean) ·
  [Stability](Grassmann/BilinearForms/Paper/Stability.lean)
- Dinur's encoded binary CSP and Label Cover gap promises are promise-NP-complete.
  The Label Cover promise has completeness `1` and soundness `1−2⁻⁶²`.
  [Frontier endpoints](PCP/Dinur/Encoded/FrontierMembership.lean)
- DKKMS Theorem B gives NP-hardness of a fixed-alphabet weighted Unique Games
  gap with completeness `1/2` and any fixed soundness in `(0,1/2)`. The same
  regular ThreeLin source gives the separated small-gain Max-Cut promise.
  [Hardness endpoints](UniqueGames/DKKMS/TheoremB/FrontierHardness.lean)
- For the unrestricted Khot–O'Donnell graph map, satisfiable one-edge
  games with alphabet size `t + 1` have input length
  `(t + 1)^2 + 4*t + 42` and at least `4^(t + 1)` output bits.
  This rules out a polynomial-time writer for that explicit encoding,
  even when it is required to agree only on YES instances.
  [Output-size proof](UniqueGames/KhotODonnell/Computable/OutputSize.lean) ·
  [Polynomial output bounds](ForMathlib/Complexity/ExponentialOutput.lean)
- The MRY obstruction rules out robust embeddings for explicit-edge
  repetition with the stated finite size, density, and marginal conditions.
  [Main theorem](Games/MRY/NoGo.lean)
- Harsha–Sudan's construction gives a 16-query PCP with eventual
  randomness `(6+ε) log₂ n`. The circuit-size-aware Goldreich–Sudan
  composition proves the corrected quadratic form of the Stage III size bound.
  The iterated MIP construction records the resource bounds and terminal
  decision certificate, including for the nine- and twelve-prover stages.
  [Harsha–Sudan Theorem 2](PCP/HarshaSudan/Theorem2.lean) ·
  [Iterated MIP composition](PCP/GoldreichSudan/IteratedMIPComposition.lean) ·
  [Goldreich–Sudan Theorem 4.15](PCP/GoldreichSudan/PCPComposition.lean)
- The folded Håstad verifier on a repeated constraint-graph game has an
  explicit 3LIN equation list over Frontier's selected source alphabet.
  The proofs give its exact length and identify its optimum with the
  folded verifier's value. With the repetition count and noise denominator
  fixed, a Frontier writer emits the exact equation encoding in polynomial
  time from Frontier's encoded graphs. Composing with Frontier's CNF
  reduction proves NP-hardness for raw 3LIN with completeness `1 - ε`
  and soundness `1/2 + δ` for positive `ε` and `δ` in the separated range.
  The three-quarter soundness specialization feeds the arithmetic
  expander regularizer.
  [Equation enumeration](Hardness/ThreeLin/FoldedEnumeration/Defs.lean) ·
  [Encoded graph writer](Hardness/ThreeLin/FoldedEnumeration/EncodedSource.lean) ·
  [CNF reduction](Hardness/ThreeLin/FoldedEnumeration/FrontierHardness.lean) ·
  [Optimum preservation](Hardness/ThreeLin/FoldedEnumeration/Value.lean)
- The Moshkovitz–Raz development gives promise-NP-completeness for succinct
  projection games at inverse-polylogarithmic soundness in the encoded instance size.
  [Encoded hardness theorem](PCP/MRTwoQuery/Reduction/SubconstantReduction.lean)
- The affine projection-graph construction proves alphabet and vertex-size
  bounds, regularity, and completeness from polynomial interpolation.
  The Label Cover assembly covers error schedules outside the intermediate band.
  [Affine construction](PCP/MRTwoQuery/LowRegime/Boundary.lean) ·
  [Label Cover assembly](PCP/MRTwoQuery/Theorem10/Assembly.lean)
- Bobkov's Gaussian functional inequality holds for Lipschitz functions
  into `[0,1]`, with the Euclidean gradient on Gaussian space.
  [Lipschitz endpoint](Gaussian/Isoperimetry/LipschitzEndpoint.lean)
- The FKMW slice invariance comparison treats the cube and Gaussian
  endpoints with explicit constants.
  [Both endpoints](Invariance/FKMW/Theorem/Both.lean)
- The balanced-multislice triangle operator has the degree-one space as
  its kernel for `n ≥ 2`. The graph has independence density `1/3` for
  `n ≥ 1`, and every independent set of that density is a dictator class.
  The uniqueness proof at `n = 1` uses the existing exact-cover certificate
  checked by `native_decide` and `bv_decide`. The spectral gap above the
  degree-one space is uniform for `n ≥ 2`.
  [Triangle identity and independence](Slice/BKM/Gap/Triangle.lean) ·
  [Uniqueness](Slice/BKM/Gap/Uniqueness.lean) ·
  [Uniform spectral gap](Slice/BKM/Gap/MainTheorem.lean)

## Reusable libraries

- **Semilinear coordinate changes.** Equivalences over isomorphic fields
  preserve the dimensions of subspaces and intersections, incidence of
  linear and affine flats, and Grassmann adjacency. They transport
  Boolean degree one and the trivial forms of the Grassmann classification.
  For the polar-space restriction step, the ambient binary classification
  can be proved on the single coordinate space `𝔽₂ⁿ`.
  [Coordinates and rank](ForMathlib/LinearAlgebra/SemilinearCoordinates.lean) ·
  [Linear flats](Grassmann/Affine/Flat/Semilinear.lean) ·
  [Affine flats](Grassmann/Affine/Flat/AffineTransport.lean) ·
  [Coordinate classification](Grassmann/DegreeOne/Polar/CoordinateClassification.lean)
- **Finite moment bounds.** Root-free interpolation relates the first,
  second, and fourth moments and gives a fourth-moment bound with an
  additive error. A finite Markov bound controls the probability of
  reaching a positive threshold using any natural moment.
  [Interpolation](Probability/Average/MomentInterpolation.lean) ·
  [Moment tail](Probability/Events/MomentTail.lean)
- **Finite average selection.** An average bound gives a sample within its
  budget. Nonnegative costs also admit lower bounds on the fraction of
  samples that satisfy several budgets on the same sample space.
  [Selection](Probability/Average/Selection.lean) ·
  [Density bounds](Probability/Events/BudgetTail.lean)
- **Symmetric-group and multislice degree one.** A Boolean degree-one
  function of a permutation depends on one image or one preimage. The
  proof uses a finite assignment support lemma based on Birkhoff's theorem.
  On a multislice with at least one color and positive multiplicities,
  a Boolean degree-one function depends on the color of one coordinate
  or the position of a color that occurs exactly once. The direct swap
  proof covers the FKN setting where each color occurs at least twice.
  [Assignment support](ForMathlib/LinearAlgebra/AssignmentSupport.lean) ·
  [Permutation classification](Grassmann/DegreeOne/SymmetricGroup.lean) ·
  [Multislice classification](Grassmann/DegreeOne/MultisliceClassification.lean) ·
  [Swap argument](Grassmann/DegreeOne/MultisliceCoordinates.lean) ·
  [FKN classification](Slice/FKN/ExactDictators.lean)
- **Uniform multislice sampling.** A multislice word is equivalent to the
  positions of its last color and a word on the remaining colors. Under
  the uniform distribution these two choices are uniform and independent.
  [Color peeling](Slice/FKN/Peeling/Core.lean) ·
  [Sampling law](Slice/FKN/Peeling/Sampling.lean)
- **Long-code linear forms.** The prime-alphabet noise kernel has an exact
  acceptance formula for a linear form on distinct coordinates with
  nonzero coefficients. The form is folded when its coefficients sum to one.
  [Acceptance formula](UniqueGames/ConstantRegime/LongCode/LinearFormAcceptance.lean)

- **Grassmann Fourier transport.** Linear changes of coordinates on the
  Fourier characters, and exact mass identities for the first and third
  sources in the four-row correlation estimate. The physical bases for the
  first three rows preserve the paper row spaces. The block-ordered first
  row gives an explicit Fourier frequency formula and preserves the averaged
  first/third square mass. The Gamma and GammaBar blocks identify individual
  vectors of the projection range basis and its complement basis. The
  fourth-row results include the adapted ambient basis and the signed diagonal sum in
  equation (30). The fourth-row basis theorem assembles the Appendix A.2
  blocks and the residual basis of Lemma 5.4. The fourth-row live map
  recovers all `K4` coordinates and has the static block as its kernel.
  Any shear from the static block to `K4` matching those live readouts
  is zero.
  [Shear action](Grassmann/Pseudorandom/Lemma72/Shear/Action.lean) ·
  [Joint fibre averages](Grassmann/Pseudorandom/Eq30/FirstThird/ShearMass.lean) ·
  [Basis transport lemma](Grassmann/HGraph/BasisPresentation.lean) ·
  [Row spaces](Grassmann/Pseudorandom/NormalForm/CoordinateBases/FirstThreeRows.lean) ·
  [Ordered first-row frequencies and mass](Grassmann/Pseudorandom/Lemma72/Frequency/OrderedFirstMass.lean) ·
  [Gamma basis readouts](Grassmann/Pseudorandom/Basis26/CoordinateTransport/PureLeftGammaReadout.lean) ·
  [Adapted ambient basis](Grassmann/Pseudorandom/Basis26/CoordinateTransport/FourthKernelAmbientBasis.lean) ·
  [Fourth-row basis](Grassmann/Pseudorandom/NormalForm/FourthCoordinate/CompleteFourthBasis.lean) ·
  [Shear rigidity](Grassmann/Pseudorandom/Eq30/FourthSource/LiveInjectivity.lean) ·
  [Signed diagonal sum](Grassmann/Pseudorandom/Eq30/FourthCoordinate/Step1JointRDiagonalAggregate.lean)
- **Grassmann switching counts.** The two switching index sets are
  complements in a subspace and in a quotient. Counting these sets exactly
  gives a fourth-moment coefficient that uses the actual dimensions and
  rank of the switching data.
  [Finite-field complement count](ForMathlib/LinearAlgebra/ComplementCount.lean) ·
  [Switching counts](Grassmann/EKL/Switching/ComplementCount.lean) ·
  [Fourth-moment estimate](Grassmann/EKL/Switching/FourthMoment.lean)
- **Affine fibers of rank-lowering row updates.** The rank after replacing
  one row is the rank of the fixed row span plus the contribution of the
  new row. Over a finite field, the nonempty set of parameters lowering the
  rank below a threshold is an affine fiber with an exact cardinality.
  Its size also controls sums over affine fibers by Cauchy–Schwarz.
  [Affine fibers](ForMathlib/LinearAlgebra/AffineFibers.lean) ·
  [Row rank](ForMathlib/LinearAlgebra/MatrixRowUpdate.lean) ·
  [Fiber sums](ForMathlib/LinearAlgebra/AffineFiberSums.lean)
- **Matrix rank counts over finite fields.** Grouping row tuples by their
  span gives the exact number of rectangular matrices of each rank.
  The same count gives the Gaussian binomial product for subspaces
  of prescribed dimension.
  [Spanning tuples](ForMathlib/LinearAlgebra/SpanningTuples.lean) ·
  [Subspace counts](ForMathlib/LinearAlgebra/SubspaceCount.lean) ·
  [Matrix rank counts](ForMathlib/LinearAlgebra/Matrix/RankCount.lean)
- **Rank factorizations over finite fields.** A full rank factorization
  corresponds to a choice of coordinates for the column space. This
  gives the exact number of ordered decompositions of a rank-r matrix
  into r rank-one summands. In rank two the count is q(q+1) over a field
  of size q. The binary Grassmann fourth-moment bound uses the resulting
  six-decomposition count.
  [Rank factorizations](ForMathlib/LinearAlgebra/Matrix/RankFactorization.lean) ·
  [Rank-one sums](ForMathlib/LinearAlgebra/Matrix/RankOneSum.lean) ·
  [Binary convolution bound](Grassmann/BilinearForms/Fiber/RankTwoCount.lean)
- **Addition of two rank-one matrices.** For a rank-one output, the
  summands share its row or column line. Over a field of size q this
  gives exactly qᵐ + qⁿ − q − 2 ordered decompositions of an m-by-n
  rank-one matrix. The same library computes the fibers at zero, at
  rank two, and at higher ranks.
  [Factor-line classification](ForMathlib/LinearAlgebra/Matrix/RankOnePair.lean) ·
  [Exact addition counts](ForMathlib/LinearAlgebra/Matrix/RankOnePairCount.lean) ·
  [Binary convolution](Grassmann/BilinearForms/Fiber/RankOneConvolution.lean)
- **Squared norms of finite fiber sums.** A weighted Cauchy–Schwarz
  estimate retains the size of each selected output fiber. Applying it
  to rank-one matrix convolutions gives rank-dependent bounds for real
  or complex coefficients. The binary Grassmann rank-two fourth-moment
  estimate uses the same finite-fiber inequality.
  [Weighted fiber sums](ForMathlib/Algebra/BigOperators/FiberSquares.lean) ·
  [Rank-one convolutions](ForMathlib/LinearAlgebra/Matrix/RankOneConvolution.lean) ·
  [Binary rank-two bound](Grassmann/BilinearForms/Fiber/RankTwoCount.lean)
- **Linear spaces of rank-at-most-one matrices.** Over any field, a
  nonzero space of such matrices shares a column line or a row line.
  Its dimension is at most the larger matrix dimension. The library
  characterizes equality and proves that the bound is attained when
  both dimensions are positive. The binary tensor-walk proof uses
  this classification.
  [Common-factor spaces](ForMathlib/LinearAlgebra/Matrix/RankOneSubspaces.lean) ·
  [Binary tensor-walk bound](Grassmann/BilinearForms/PartitionRank/Spectrum.lean)
- **Spectrum of the outer-product walk.** The walk adds the outer
  product of two independently uniform vectors over a field of size q.
  Matrix characters give a Fourier basis with eigenvalue q⁻ʳ at
  frequency rank r. The characteristic polynomial groups these
  eigenvalues by the exact number of matrices of each rank.
  [Matrix characters](ForMathlib/LinearAlgebra/Matrix/FrobeniusCharacter.lean) ·
  [Walk spectrum](ForMathlib/LinearAlgebra/Matrix/RankOneWalk.lean) ·
  [Rank multiplicities](ForMathlib/LinearAlgebra/Matrix/RankCount.lean)
- **Bilinear-forms graph adjacency.** Edges join matrices whose
  difference has rank one. Over any finite field the code gives the
  regular degree, the exact adjacency and uniform-neighbor eigenvalues,
  and the adjacency characteristic polynomial grouped by frequency rank.
  The binary graph proof uses the general character sum.
  [Bilinear-forms graph](ForMathlib/LinearAlgebra/Matrix/RankOneAdjacency.lean) ·
  [Binary specialization](Grassmann/BilinearForms/Graph/Spectrum.lean)
- **Weighted fourth moments.** Finite Hölder bounds for real and complex
  functions give the EKL level-\(d\) inequality for restriction-global
  inputs valued in \([0,1]\), with their mean on the right-hand side.
  The indicator case recovers EKL Corollary 68.
  [Finite averages](Probability/Average/WeightedFourthMoment.lean) ·
  [Rank projections](Grassmann/EKL/ProjectionHolder.lean) ·
  [Level inequality](Grassmann/EKL/LevelDAssembly.lean)
- **KMS finite encodings and weights.** Canonical relation-table words, exact
  output agreement for the decoded finite runtime, and polynomial bounds
  on output length and transition count in that runtime. The fixed
  clone-count construction also gives a size-bounded loopless
  independent-set gap reduction at fixed alphabet size. The exact
  row-major and variable-major wires both have Frontier polynomial-time
  machines on the full input domain. The variable-major gap reduction
  uses that certificate under its stated mathematical hypotheses. The
  source-row materializer has a Frontier polynomial-time certificate
  for the same tagged binary row tape consumed by the source checkers.
  A fixed copy of those rows streams in linear time and constant workspace.
  Its cell layout agrees with the variable-major materializer.
  The thinness pair writer emits the archived record order, and a
  finite-state reader checks the resulting stream in linear time and
  constant workspace. Row-cardinality and variable-degree streams
  have the same bounds for their readers. The combined checker
  composes the writers and readers in polynomial time and agrees with
  the source validator on every input word.
  [Decoded output](UniqueGames/KMS/Raw/Transport/DecodedOutput.lean) ·
  [Output length](UniqueGames/KMS/Raw/Bounds/Output.lean) ·
  [Transition count](UniqueGames/KMS/Raw/Bounds/TotalCount.lean) ·
  [Weight table](UniqueGames/KMS/ExplicitGame/Weights/CloudTable.lean) ·
  [Sized reduction](UniqueGames/KMS/ExplicitGame/Weights/SizedReduction.lean) ·
  [Frontier wire certificates](UniqueGames/KMS/Encoding/FrontierWires.lean) ·
  [Row materialization](UniqueGames/KMS/SourceCheck/FrontierMaterialization.lean) ·
  [Source-copy stream](UniqueGames/KMS/SourceCheck/FrontierCopyStream.lean) ·
  [Thinness pair stream](UniqueGames/KMS/SourceCheck/Thinness/FrontierPairStream.lean) ·
  [Combined source validation](UniqueGames/KMS/SourceCheck/FrontierValidation.lean) ·
  [Tuple marker schedule](UniqueGames/KMS/SourceCheck/TupleSchedule.lean) ·
  [Radix decoding](ForMathlib/Complexity/RadixDigits.lean) ·
  [Catalogue headers](UniqueGames/KMS/Encoding/FrontierHeaders.lean) ·
  [Variable-major reduction](UniqueGames/KMS/Encoding/VariableMajorReduction.lean)
- **Optional-word streams.** A self-delimiting binary codec with a parser
  that returns the exact unread suffix, a prefix-free record encoding,
  and an order-preserving filter for present words. The filter and
  conversion to Frontier framing have linear-time, zero-workspace
  machines. Polynomial-time deduplication keeps each word's last
  occurrence and gives the exact KMS terminal output on a framed stream.
  Finite-alphabet substitutions with fixed-width input codes also have
  linear-time, constant-workspace machines when a finite reader identifies
  the tokens. Delimited bit-stream readers reuse the same finite parser
  across arbitrarily many records.
  [Delimited records](ForMathlib/Complexity/DelimitedBitStream.lean) ·
  [Fixed-width substitutions](ForMathlib/Complexity/FixedWidthStream.lean) ·
  [Codec](Codes/Framing/OptionalWords.lean) ·
  [Machine bounds](Codes/Framing/StreamComplexity.lean) ·
  [KMS terminal output](UniqueGames/KMS/Raw/Transport/FramedTerminal.lean)
- **Circuit composition and synthesis.** Compile several Boolean outputs
  with one shared minterm table. A separate construction runs a family of
  circuits on selected, possibly overlapping inputs. It proves exact
  evaluation and additive weighted gate cost. The Harsha–Sudan and
  Arora–Sudan verifier circuits use these constructions.
  [Boolean tables](ForMathlib/Complexity/BooleanTableCircuit.lean) ·
  [Selected circuit blocks](ForMathlib/Complexity/SelectedCircuitBlocks.lean)
- **Binary linear maps.** A basis over `ZMod 2` identifies vectors with
  Boolean words and addition with pointwise XOR. The circuit compiler
  evaluates a linear map from an `m`-dimensional space to an
  `n`-dimensional space using at most `n * m` XOR gates. The BGHSV
  additive FFT uses the same compiler for XOR homomorphisms.
  [Basis coordinates](ForMathlib/LinearAlgebra/BinaryBasis.lean) ·
  [XOR homomorphisms](Codes/Spielman/Circuit/XorHom.lean) ·
  [Linear map circuits](Codes/Spielman/Circuit/BinaryLinearMap.lean)
- **Finite first-match scans.** A shared invariant identifies the first
  match in every scanned prefix. The fixed-width counter library proves
  the corresponding word search, including wraparound at the end of
  a full cycle. Harsha–Sudan uses these proofs for its modulus, field-root,
  and graph searches.
  [First-match invariant](ForMathlib/Combinatorics/FirstMatchScan.lean) ·
  [Binary counters](ForMathlib/Complexity/BigEndianCounter.lean)
- **Finite equation lists.** The ordered enumeration library counts accepted
  outputs with their multiplicities. The radix library bounds Horner
  accumulators and recovers every digit at a fixed width. The folded Håstad
  construction uses both libraries. Any exact uniform cover of weighted
  MAX-3LIN also gives a 3LIN list that preserves the optimum under an
  injective numbering of variables.
  [Finite enumeration](ForMathlib/Combinatorics/FiniteEnumeration.lean) ·
  [Horner digits](ForMathlib/Data/Nat/HornerDigits.lean) ·
  [Uniform cover to 3LIN](Hardness/ThreeLin/UniformCover.lean)
- **Weighted list lookup.** A scan finds the index in a list with
  multiplicities by subtracting whole block lengths. The Frontier
  certificate applies to computed lists and weights. The Khot–O'Donnell
  reader uses the scan to select regularized edges directly, with exact
  agreement with the expanded list for every input.
  [Lookup and counting](ForMathlib/Combinatorics/WeightedListIndex.lean) ·
  [Frontier certificate](ForMathlib/Complexity/WeightedListIndex.lean) ·
  [Regularized edge reader](UniqueGames/KhotODonnell/Computable/OuterTableReader.lean)
- **PCP rows and finite margins.** Barycentric cancellation for coordinate
  slices of multivariate polynomials, honest-row identities for the ALMSS
  verifier, and transfer of finite rejection bounds to fixed shifts in the
  corrected ABSSW verifier.
  [Barycentric cancellation](PCP/ABSSW/LDT/BarycentricCancellation.lean) ·
  [Honest rows](PCP/GoldreichSudan/ALMSS/HonestRows.lean) ·
  [Fixed shifts](PCP/ABSSW/Algorithm8/Bounds/FixedShiftWitnesses.lean)
- **Balanced BGHSV query counts.** Count proof and input reads separately
  after weighting, with the remainder assigned to the first slot's
  category. Within any nonempty category, the change in relative
  frequency is at most the fraction of that category's reads in the
  remainder.
  [Count and frequency bounds](PCP/BGHSV04/Verifier/BalancedCounts.lean) ·
  [Physical verifier](PCP/BGHSV04/General/Balanced/WeightedShares.lean)
- **Serialized circuit binding.** A polynomial-time transformation
  hardwires the fixed inputs of a unary gate stream. The existing
  Tseitin reader finds the relocated gates and their shifted wires.
  The Harsha–Sudan cube-context adapter accepts serialized circuit
  generators and certifies the exact added gate count.
  [Unary reference shifter](ForMathlib/Complexity/UnaryGateShift.lean) ·
  [Stream binding and gate reading](PCP/HarshaSudan/Encoded/Circuit/StreamBinding.lean) ·
  [Cube-context adapter](PCP/HarshaSudan/Encoded/Composition/SerializedCubeContext.lean)
- **Basis-encoded verifier replies.** A child decision circuit checks the
  selected answer tags and reindexes the binary-basis payloads into the
  child predicate circuit. Its overhead is at most two plus the number of
  selected slots. The positive-input local CSP circuit combines both child
  checks with the constraint equation and input condition, preserving the
  Boolean answer bit and its tag. Fixing the public field sample costs at
  most one gate per basis coordinate.
  [Child decision circuit](PCP/BGHSV05/FieldCircuit/ChildBasisDecision.lean) ·
  [Local CSP circuit](PCP/BGHSV05/FieldCircuit/CSPBasisDecision.lean) ·
  [Fixed-sample circuits](PCP/BGHSV05/FieldCircuit/FixedFieldDecision.lean)
- **Raw verifier replies.** A shared lookup circuit converts enumerated field
  symbols to basis coordinates and signals unused words. The combined CSP
  decision preserves the Boolean input bit and its tag. The field-only child
  decision uses one tag bit per slot and shares the lookup between the
  validity and payload checks. The native Frontier version uses the same
  raw encoding and a generic tagged-block decision circuit. Its gate
  bound scales with the field size and the number of decoded slots.
  [Word lookup](Codes/Spielman/Circuit/TableLookup.lean) ·
  [Frontier sparse lookup](ForMathlib/Complexity/SparseWordLookup.lean) ·
  [Frontier tagged blocks](ForMathlib/Complexity/TaggedCircuitBlocks.lean) ·
  [Compact child circuit](PCP/BGHSV05/FieldCircuit/ChildCompactRaw.lean) ·
  [Frontier child circuit](PCP/BGHSV05/FieldCircuit/FrontierChildRaw.lean) ·
  [Raw local CSP circuit](PCP/BGHSV05/FieldCircuit/CSPRawDecision.lean)
- **Independent tensor tails.** For a separated binary tensor core with
  independent generators and tails, the dimension of the slice kernel
  equals the number of generators killed by the prefix pairing. Its
  cardinality is the corresponding power of two. A unitriangular witness
  matrix outside a reserve set bounds the extra dimension by the size of
  the reserve. If the other tails are independent modulo the reserve
  span, the extra dimension is exactly the nullity of the reserved tails.
  Both reserve criteria give finite spanning sets for the slice kernels.
  [Slice-kernel formulas](UniqueGames/ConstantRegime/Pinning/CoverSeparated/BasisTails.lean) ·
  [Reserve bound](UniqueGames/ConstantRegime/Pinning/CoverSeparated/ReserveDimension.lean) ·
  [Exact quotient formula](UniqueGames/ConstantRegime/Pinning/CoverSeparated/ReserveQuotient.lean) ·
  [Finite spanning sets](UniqueGames/ConstantRegime/Pinning/CoverSeparated/ReserveCover.lean) ·
  [Linear relations in a quotient](ForMathlib/LinearAlgebra/QuotientRelations.lean)
- **Repeated tensor tails.** When surviving tails repeat linearly
  independent block values, the slice kernel is spanned by the killed
  generators and the differences with one representative in each block.
  The generating set has at most one extra element per nonrepresentative
  survivor. When the core generators are independent, these choices give
  free linear coordinates indexed by the killed generators and the
  nonrepresentative survivors. The fiber-sum kernel equivalence also applies
  to coefficient families over an arbitrary ring.
  [Block-difference generators](UniqueGames/ConstantRegime/Pinning/CoverSeparated/BlockDeltaCover.lean) ·
  [Slice-kernel coordinates](UniqueGames/ConstantRegime/Pinning/CoverSeparated/BlockCoordinates.lean) ·
  [Fiber-sum kernel](ForMathlib/LinearAlgebra/FiberKernel.lean)
- **Long-code block third moments.** If each contributing low-degree
  Fourier mode of a function uses at most one coordinate, its last-coordinate
  Gaussian block is a linear functional. The Gaussian and smoothed discrete
  third moments then satisfy a joint influence bound. The support condition
  holds for every function at degree cutoffs zero and one.
  [Gaussian block](UniqueGames/ConstantRegime/MixedPrefix/OneCoord/GaussianThirdMoment.lean) ·
  [Joint moment bound](UniqueGames/ConstantRegime/MixedPrefix/OneCoord/BlockThirdMoment.lean)
- **Divisibility and Gaussian approximation.** A resultant-based
  bivariate divisibility criterion for the Polishchuk–Spielman tester,
  and a bound on the Gaussian measure of the symmetric difference between
  a set and the threshold of an approximation to its indicator.
  [Divisibility](PCP/RSPCPP/Reduction/ResultantDivisibility.lean) ·
  [Threshold bound](Gaussian/RobustBorell/PerLevel/SmoothThreshold.lean)
- **Finite Gaussian perimeter.** Boundary functionals converge when the
  underlying sets converge in Gaussian symmetric difference. The integrated
  squared deviation of the outward normal from its mean has an exact
  second-moment formula and an upper bound in terms of the perimeter measure.
  [Boundary functional limits](Gaussian/Perimeter/Boundary/FunctionalLimit.lean) ·
  [Normal energy](Gaussian/Perimeter/Boundary/NormalEnergy.lean) ·
  [Calibration identity](Gaussian/Perimeter/Boundary/NormalEnergyCalibration.lean)
- **Smooth Gaussian approximants.** Hermite coefficient identities for
  derivatives of halfspace and superlevel approximants, with mean matching
  and per-level distance bounds.
  [Halfspace coefficients](Gaussian/Hermite/Approximants/HalfspaceGradient.lean) ·
  [Superlevel coefficients](Gaussian/Hermite/Approximants/SuperlevelGradient.lean) ·
  [Mean matching](Gaussian/RobustBorell/PerLevel/Approximation/MeanMatching.lean)
- **Quadratic hypercontractivity.** Exact Rademacher moments and a sequence
  of complete-graph quadratic functions whose normalized fourth moment
  tends to 15. [Sharpness example](Boolean/Hypercontractivity/DegreeTwoSharpness.lean)
- **Binary matrix and tensor fibres.** Bounds for outer-product fibres
  and counts of rank-one summands. For an indicator with substantial
  rank-one Fourier energy, the inverse estimates give a dense whole space
  or a dense readout fibre. The tensor estimates include the signed
  product convolution and the Fourier energy of cylinder unions.
  [Outer-product fibres](Grassmann/BilinearForms/Fiber/BinaryOuterProduct.lean) ·
  [Matrix inverse](Grassmann/BilinearForms/Fiber/Fourier/RankOneInverse.lean) ·
  [Tensor inverse](Grassmann/BilinearForms/Fiber/Fourier/TensorRankOneInverse.lean) ·
  [Cylinder energy](Grassmann/BilinearForms/Fiber/Cylinder/CylinderEnergyComparison.lean)
- **Basis lifts and Fourier restrictions.** Extend a lifted range basis by a
  basis of the kernel, and recover Fourier coefficients after fixing one
  block of source coordinates.
  [Canonical basis](Grassmann/Pseudorandom/NormalForm/Pullback/CanonicalBasis.lean) ·
  [Fourier restriction](Grassmann/Pseudorandom/Eq30/FourthCoordinate/FourthKernelFourwiseFold.lean) ·
  [Final fourth-row basis readout](Grassmann/Pseudorandom/Basis26/FourthRow/FinalKernelReadout.lean)
- **PCP constructions.** Harsha–Sudan's local polynomial system under an
  injection of finite sets, with exact satisfaction and degree bounds.
  Dinur's powering estimates, finite assignment-tester constructions, and
  self-looped amplification after adjoining an edge-disjoint expander.
  [Set-injection construction](PCP/HarshaSudan/AP/SetInjectionGapPCS.lean) ·
  [Powering](PCP/Dinur/Powering/LazyAmplification.lean) ·
  [Edge-disjoint amplification](PCP/Dinur/Powering/DisjointAmplification.lean) ·
  [Dart decomposition](ForMathlib/Combinatorics/SimpleGraph/DisjointDarts.lean) ·
  [Assignment testers](PCP/Dinur/Tester/Construction.lean)
- **Agreement testing and weighted games.** Plurality decoding on the Johnson
  slice, Poincaré bounds for disagreement on a graph, and a weighted Unique Games
  value bound from local acceptance and endpoint decoding error.
  [Agreement bound](Slice/UniqueTester/Agreement/InnerSoundness.lean) ·
  [Spectral bound](Slice/UniqueTester/Agreement/Spectral.lean) ·
  [Weighted value](Slice/UniqueTester/Agreement/UniqueGameValue.lean)
- **Finite probability and covering.** Uniform products, a second-moment
  bound with the exact diagonal contribution, and greedy hitting bounds for
  weighted families of dense sets. In the degree-zero plane-point test, a
  local acceptance rate of at least `δ` gives a global constant with
  agreement at least `δ² / (1 + 1/|F|)`.
  [Uniform products](Probability/FDist/UniformProduct.lean) ·
  [Pairwise agreement](Probability/Events/PairwiseAgreement.lean) ·
  [Plane-point test](PCP/HarshaSudan/PlanePointTest.lean) ·
  [Greedy covering](UniqueGames/ConstantRegime/CompressedQary/Core/GreedyCover.lean)
- **Finite counting and spanning.** A multinomial count and a fibre decomposition
  for functions with prescribed fibre sizes. Independent-row counts give an exact
  spanning probability for uniform tuples pushed through a surjective linear map.
  [Prescribed fibres](ForMathlib/Combinatorics/FiberFunctions.lean) ·
  [Independent rows](ForMathlib/LinearAlgebra/IndependentRows.lean) ·
  [Spanning probabilities](Probability/FDist/SpanningTuple.lean)
- **Executable binary row reduction.** Gaussian elimination on Boolean
  rows produces a basis and computes its rank over `ZMod 2`. The library
  verifies span membership, rank tests for containment and trivial
  intersection, and a width-based bound on row-cell work. KMS uses the
  reducer for characteristic tables and verifies its Frontier machine against it.
  [Row operations](ForMathlib/LinearAlgebra/BinaryRowReduction/Basic.lean) ·
  [Correctness and cost](ForMathlib/LinearAlgebra/BinaryRowReduction.lean)
- **Graph counts with prescribed edges.** Adding the required edges and
  removing them are inverse operations. The optional edges give exact
  counts by size and the joint probability of any compatible prescription
  for a uniform spanning subgraph. The same equivalence reindexes the
  McKay–Wormald count used by Feige–Kilian.
  [Boolean algebra equivalence](ForMathlib/Order/DisjointSup.lean) ·
  [Spanning subgraph counts](ForMathlib/Combinatorics/SimpleGraph/SpanningSubgraphs.lean) ·
  [Uniform graph law](Probability/Events/UniformGraphs.lean) ·
  [McKay–Wormald count](Games/FeigeKilian/McKayWormald/SparseRatio.lean)
- **Linear maps and changes of basis.** Linear maps with the same range differ by
  a domain automorphism. Subspace automorphisms extend while preserving every
  containing subspace. Nonempty fibres of a linear map have the size of its kernel.
  [Domain automorphisms](ForMathlib/LinearAlgebra/DomainAutomorphisms.lean) ·
  [Fibre counts](ForMathlib/LinearAlgebra/LinearFiber.lean)
- **Compressed codes and affine projections.** Folded long-code tables, local
  list decoders, quotient duality, and affine projection maps with tensor and
  scalar-extension constructions.
  [Canonical tables](UniqueGames/ConstantRegime/CompressedQary/Canonical/Table.lean) ·
  [Quotient decoder](UniqueGames/ConstantRegime/CompressedQary/Local/QuotientDecoder.lean) ·
  [Affine tensor](UniqueGames/ConstantRegime/CompressedQary/AffineProjection/OuterTensor.lean)
- **Grassmann agreement.** Uniform incidence counts, line agreement on binary
  planes, and robust decoding bounds. Import
  `UniqueGames.ConstantRegime.GrassmannAgreement.All`.
  [Agreement library](UniqueGames/ConstantRegime/GrassmannAgreement/All.lean) ·
  [Robust decoding](UniqueGames/ConstantRegime/GrassmannAgreement/Concrete/RobustDecodeF2.lean)
- **Gaussian perimeter.** Gaussian divergence, variation and boundary measures,
  the Gauss–Green formula, and coarea bounds. Import `Gaussian.Perimeter.All`.
  [Perimeter library](Gaussian/Perimeter/All.lean) ·
  [Gauss–Green](Gaussian/Perimeter/GaussGreen.lean)
- **Tensor walks.** Prefix contraction and rank-one eigenvalue formulas for the
  binary tensor walk. [Rank-one formulas](UniqueGames/ConstantRegime/Walk/RankOneEigenvalues.lean)
- **Efron–Stein decomposition.** The finite-product decomposition and its
  uniqueness, with preservation and contraction under tensor Markov operators.
  Import `Invariance.Mossel.EfronStein.All`.
  [Efron–Stein library](Invariance/Mossel/EfronStein/All.lean)
- **Low-dimensional agreement and reconstruction.** The Raz–Safra estimates
  for affine dimensions two and three, and the DFKRS dimension-three
  plane-versus-plane reconstruction bound.
  [Raz–Safra estimates](PCP/RazSafra/LowDimensions.lean) ·
  [DFKRS bridge](PCP/DFKRS/SubspaceVsPoint/RazSafraBridge.lean)
- **DFKRS reader soundness.** The all-dimensional proof derives the
  subspace-versus-point bounds and fixed-tuple reader soundness from the
  Raz–Safra impermissible plane-pair estimate in dimensions at least four
  with `alphaPlus < 1`. The finite composition-recursion schedule
  constructs every reader round and the final linearization from
  numerical inequalities at the selected soundness constants. A single
  cutoff, uniform across fields, gives the aggregate Claim 3.4 verifier.
  The asymptotic dimension and initial degree bounds imply the per-round
  degree gaps, the final stopping binomial, and the tuple-dimension budget
  above that cutoff. The higher-dimensional Raz–Safra estimate gives
  fixed-tuple soundness with constants independent of the field and threshold
  exponent four. The adaptive reduction derives the error-scale inequalities
  and uses reader exponent `3 / 32` through every round, final linearization,
  and full-coefficient amplification.
  It delivers one system with separate YES and NO implications and zero active
  dependency. At this exponent, the core-dependency bound depends only on
  the round count and the query arity.
  [Raz–Safra premise](PCP/RazSafra/HighDimensionReduction.lean) ·
  [Fixed-tuple soundness](PCP/DFKRS/SubspaceVsPoint/FixedTupleSoundness.lean) ·
  [Finite schedule](PCP/DFKRS/FiniteCRSchedule.lean) ·
  [Uniform degree gaps](PCP/DFKRS/UniformDegreeGaps.lean) ·
  [Uniform stopping](PCP/DFKRS/UniformStopping.lean) ·
  [Reader rates](PCP/DFKRS/AdaptiveReaderRate.lean) ·
  [Adaptive reduction](PCP/DFKRS/AdaptiveComposition.lean) ·
  [Finite reduction](PCP/DFKRS/FiniteReduction.lean) ·
  [First composition](PCP/DFKRS/MainTheorem.lean) ·
  [Base linearization](PCP/DFKRS/EarlyCRComposition.lean)
- **Uniform verifier models.** The DHK query-verifier model, finite
  acceptance probabilities, and bounds on the number of random tapes and
  alphabet symbols. [DHK verifier](PCP/DHK/UniformVerifier.lean)
- **Rank-one Fourier analysis.** Fibre counts, Fourier eigenvalues by rank, and
  the rank-one walk bounds used in the Grassmann graph development.
  [Rank-one perturbation](Grassmann/EKL/Basic.lean)
- **Weighted long-code analysis.** Parseval identities for the weighted
  real-chain blocks and the splitting of Gaussian coordinates into active and
  inactive parts.
  [Weighted Parseval](UniqueGames/ConstantRegime/RealChain/WeightedParseval.lean) ·
  [Gaussian resampling](UniqueGames/ConstantRegime/Coordinates/GaussianResamplingReduction.lean)
- **Algebraic decision circuits.** Basis-coordinate wire conversion,
  Reed–Solomon base checks, tail equations, and designated input conditions.
  [Circuit constructions](PCP/BGHSV05/FieldCircuit/CSPDecision.lean) ·
  [PCPP accept circuits](PCP/BGHSV05/FieldCircuit/RSPCPPAccept.lean)
- **Arithmetic for power-substitution rounds.** Repeated integer division
  is exactly division by the product of the denominators. The digit-width
  library gives the minimum positive width for a bounded range and
  controls its predecessor power. The DFKRS schedule uses both facts.
  [Division recurrence](ForMathlib/Data/Nat/DivisionRecurrence.lean) ·
  [Digit capacity](Codes/Framing/DigitCapacity.lean)
- **4-to-1 window thresholds.** The exponential comparison in the
  archived Step 3 of Lemma 6.51 holds exactly for integer zoom
  `q ≥ 4`. In that range it also absorbs the numerical window factor
  `2⁻ʷ - 2⁻ˢ` for `w ≤ q` and `w < s`. A zoom-one instance of
  Condition 3.9 demonstrates failure of the displayed comparison.
  [Window arithmetic](Hardness/FourToOne/Inner/Raw/WindowThreshold.lean)
- **Symmetric-group fourth moments.** The biased lift of the absolute
  coefficients at `p = 1/n` has an explicit lower factor `1 - 4d/n`
  against the no-singleton configuration sum. Its fourth moment gives
  explicit bounds on the no-singleton, minimum-support singleton, and
  high-support layers of the permutation comparison.
  Singleton patterns with at most `d` classes vanish. The remaining
  signed singleton layers have `d + 2` through `2d` classes.
  [Analytically global bound](Slice/SymmetricGroup/FourthMomentTight.lean) ·
  [Multiplicity count](Slice/SymmetricGroup/PBiased/Multiplicity.lean) ·
  [Biased lower bound](Slice/SymmetricGroup/PBiased/LinearLowerBound.lean) ·
  [Layer comparisons](Slice/SymmetricGroup/PBiased/PatternComparison.lean) ·
  [Vanishing patterns](Slice/SymmetricGroup/PBiased/PatternSupport.lean)
- **Gaussian $L^2$ estimates.** Poincaré estimates for gradient-difference
  energy and the squared distance between functions.
  [Poincaré bounds](Gaussian/RobustBorell/PerLevel/PoincareGMTFromPoincare.lean)
- **Gaussian profile and real powers.** The Gaussian isoperimetric profile
  and its square have closed forms at probability one half. The real-power
  ratio `x / b ^ x` is monotone on nonnegative exponents for `0 < b ≤ 1`.
  [Profile midpoint](Gaussian/Isoperimetry/ProfileMidpoint.lean) ·
  [Real-power comparison](ForMathlib/Analysis/SpecialFunctions/DivRpow.lean)
- **Gaussian linear forms in games.** The one-dimensional reduction for
  noise stability of the Khot–Moshkovitz real code.
  [Linear-form reduction](UniqueGames/KhotMoshkovitz/Reduction.lean)
- **Finite Gaussian moments.** Functions in every finite $L^p$ form an
  algebra on finite measure spaces. Real and complex polynomials of
  standard Gaussian coordinates belong to this algebra.
  [Finite moments](ForMathlib/MeasureTheory/FiniteMoments.lean) ·
  [Gaussian polynomials](Gaussian/Integrability/FiniteMoments.lean)
- **Multilinear forms.** A coordinate estimate from bounds on tuples of
  basis vectors, for arbitrary finite coordinate sets.
  [Multilinear estimate](ForMathlib/Analysis/MultilinearCoordinateBound.lean)
- **Grassmann and polar geometry.** Quotient fibres, the binary
  classification, and exchange walks on maximal isotropic flats. Quotient
  induction and duality reduce classification to a rank-two case on one
  coordinate space. When rank and codimension are both at least three,
  the base dimension is their minimum plus two. For binary fields,
  restriction propagates the rank-four plane base and supplies the
  ambient classification used by the polar proofs throughout the range
  `2 ≤ k ≤ n - 2`. The two polar reduction phases record finite
  sequences of eligible point additions and subtractions from the input.
  Complementary maximal isotropic flats give a linear extension for functions
  on singular vectors that are linear on every maximal isotropic flat.
  This glues the reduced maximal sections and classifies the endpoint of
  the two reduction phases as a constant or an ambient hyperplane indicator
  up to complement. Reversing the reductions proves the five-form
  classification of Filmus–Ihringer Theorem 5.2 for `2 ≤ k ≤ n - 2`.
  In the exceptional `(n, k) = (2, 2)` case, point incidence balances the
  two families of planes, giving the classification by a matching.
  For `(n, k) = (3, 2)`, Lean verifies the 30-space example that requires
  the published correction and proves the corrected classification in
  both directions. Up to complement, the Boolean degree-one functions
  are disjoint unions of point fibres, hyperplane sections, and
  perpendicular sections with their defining point fibres removed.
  Checked integer relations reconstruct the 105 plane values from 35
  selected ones. Lean checks a disjoint section witness for every
  normalized assignment returned by the exhaustive search.
  [Grassmann graphs](Grassmann/DegreeOne/GrassmannGraph.lean) ·
  [Duality](Grassmann/DegreeOne/Duality.lean) ·
  [Rank-two reduction](Grassmann/DegreeOne/RankTwoReduction.lean) ·
  [Binary classification](Grassmann/DegreeOne/BinaryClassification.lean) ·
  [Polar spaces](Grassmann/DegreeOne/Polar.lean) ·
  [Isotropic complements and linear extension](Grassmann/DegreeOne/Polar/Complement.lean) ·
  [Point transport](Grassmann/DegreeOne/Polar/PointTransport.lean) ·
  [Finite reductions](Grassmann/DegreeOne/Polar/Reductions.lean) ·
  [Reduced classification](Grassmann/DegreeOne/Polar/ReducedClassification.lean) ·
  [Point fibres](Grassmann/DegreeOne/Polar/PointFibres.lean) ·
  [Polar classification](Grassmann/DegreeOne/Polar/Classification.lean) ·
  [Split coordinates](Grassmann/DegreeOne/Polar/SplitCoordinates.lean) ·
  [Rank-two classification](Grassmann/DegreeOne/Polar/RankTwoClassification.lean) ·
  [Rank-three counterexample](Grassmann/DegreeOne/Polar/RankThreeCounterexample.lean) ·
  [Disjoint sections](Grassmann/DegreeOne/Polar/RankThreeForms.lean) ·
  [Reconstruction](Grassmann/DegreeOne/Polar/RankThreeReconstruction.lean) ·
  [Finite search](Grassmann/DegreeOne/Polar/RankThreeSearch.lean) ·
  [Section witness checker](Grassmann/DegreeOne/Polar/RankThreeWitnesses.lean) ·
  [Corrected rank-three classification](Grassmann/DegreeOne/Polar/RankThree/Classification.lean)
- **Multislice and permutation calculations.** Dictator volumes and
  transposition expansion, Frobenius eigenvalue monotonicity under
  majorization, and the degree-one transposition action. The transposition
  class sum squared and the Jucys–Murphy square sum have exact cycle-class
  decompositions. The summed disjoint second-derivative energy is the
  quadratic form of the normalized disjoint-transposition operator, with
  the exact factor for ordered pairs. The Young-diagram content update
  describes how squared contents change when one cell is added. Row sums
  compute the two content statistics and give the sharp scalar gap for
  Young diagrams with at most three rows. The class operator acts by that
  scalar on common Jucys–Murphy eigenvectors indexed by cell contents.
  [Dictator expansion](Slice/FKN/DictatorExpansion.lean) ·
  [Frobenius comparison](Slice/FKN/FrobeniusEigenvalue.lean) ·
  [Transposition action](Slice/FKN/TranspositionAction.lean) ·
  [Cycle class sums](Slice/BKM/Exact/CycleClassSums.lean) ·
  [Jucys–Murphy elements](Slice/BKM/Exact/JucysMurphy.lean) ·
  [Disjoint derivative energy](Slice/BKM/Exact/DisjointDerivative.lean) ·
  [Young diagram contents](ForMathlib/Combinatorics/YoungDiagramContent.lean) ·
  [Content row sums](ForMathlib/Combinatorics/YoungDiagramRows.lean) ·
  [Three-row scalar bounds](Slice/BKM/Exact/ThreeRowScalars.lean) ·
  [Class operator on eigenvectors](Slice/BKM/Exact/ContentOperator.lean) ·
  [Degree-one stability](Slice/BKM/Exact/DegreeOneStability.lean)
- **Multislice degree-one spectrum.** The rectangle functions form a basis
  of the mean-zero degree-one subspace, with dimension `(n - 1) * (c - 1)`.
  The normalized transposition average preserves the mean and scales the
  centered part by `(n - 3) / (n - 1)`. Over the complex numbers, the rectangle
  span lies in the eigenspace of the unordered transposition sum with
  eigenvalue `n * (n - 3) / 2`. The basis proof also gives a reusable
  matrix extensionality lemma for prescribed marginal sums.
  [Rectangle basis](Slice/FKN/RectangleBasis.lean) ·
  [Normalized action](Slice/FKN/DegreeOneSpectrum.lean) ·
  [Complex eigenspace inclusion](Slice/FKN/ComplexRectangleSpectrum.lean) ·
  [Matrix extensionality](ForMathlib/LinearAlgebra/Matrix/MarginalExt.lean)
- **Multislice spectral gap and edge expansion.** Deleting a fixed coordinate
  identifies each color fiber with a smaller multislice. The resulting
  Dirichlet-sum identity gives the sharp Poincaré inequality and identifies
  the full complex eigenspace at `n * (n - 3) / 2` with the rectangle span.
  A nonempty set of volume `v` has expansion at least `2 * (1 - v) / (n - 1)`.
  When every color occurs at least twice, equality characterizes dictator
  families.
  [Coordinate deletion](Slice/FKN/Spectrum/CoordinateDeletion.lean) ·
  [Poincaré inequality](Slice/FKN/Spectrum/TranspositionGap.lean) ·
  [Full eigenspace](Slice/FKN/Spectrum/SecondEigenspace.lean) ·
  [Expansion and equality](Slice/FKN/Spectrum/ExpansionBound.lean)
- **Multislice edge-expansion stability.** The quadratic coordinate action
  and coordinate deletion give an unnormalized Dirichlet coefficient of
  at least `2 * (n - 1)` above degree one. For balanced multislices, the
  expansion excess controls the distance to a dictator for all
  sufficiently large sizes. The all-size theorem assumes at least two
  occurrences of each color.
  [Gap above degree one](Slice/FKN/Spectrum/HigherDegreeGap.lean) ·
  [Residual estimate and stability](Slice/FKN/Spectrum/ExpansionStability.lean) ·
  [All-size stability](Slice/FKN/Spectrum/ExpansionFiniteSizes.lean) ·
  [Quadratic operator bound](ForMathlib/Analysis/InnerProductSpace/QuadraticBound.lean)
- **Multislice quadratic spectrum.** The unnormalized Laplacian has
  coefficient at least `2n` on the orthogonal complement of the quadratic
  coordinate functions. For `n ≥ 3`, the full eigenspace at `2(n - 1)`
  is generated by symmetrized coordinate products with their affine
  parts removed. This eigenvalue occurs whenever some color and its
  complement each occupy at least two positions.
  [Quadratic layers](Slice/FKN/Spectrum/QuadraticLayers.lean) ·
  [Full eigenspace](Slice/FKN/Spectrum/SymmetricQuadratic.lean) ·
  [Attainment](Slice/FKN/Spectrum/QuadraticSharpness.lean)
- **Hook tableaux.** For a hook with arm length `r` and leg length `s`,
  the hook-length product is `(r + s + 1) * r! * s!`. Semistandard tableaux
  with prescribed content are counted by choosing `s` distinct leg labels
  from the support with the least label removed. For the second multislice
  partition with `c` positive color counts, the count is `c - 1`.
  [Hook-length product](ForMathlib/Combinatorics/Young/Hook.lean) ·
  [Tableau count](ForMathlib/Combinatorics/Young/HookKostka.lean) ·
  [Multislice specialization](Slice/FKN/HookMultiplicity.lean)
- **Multislice cosets and color blocks.** A coordinate-permutation
  stabilizer is the product of the permutation groups of the color
  classes. Its cosets index the words of the multislice, and the
  resulting linear equivalence intertwines the permutation actions on
  coset coefficients and on functions of words. The reference word places
  colors in consecutive blocks of decreasing multiplicity.
  [Fiber permutations](ForMathlib/GroupTheory/FiberPermutations.lean) ·
  [Coset representation](Slice/FKN/Orbit.lean) ·
  [Consecutive blocks](Slice/FKN/ConsecutiveBlocks.lean)
- **Frobenius decomposition and the BKM polynomial gap.** Young's rule
  decomposes complex-valued multislice functions into partition-indexed
  components. The decomposition gives the transposition eigenvalues
  and the expansion formula. For the balanced three-color multislice
  of length `N = 6n` with `n ≥ 2`, the triangle energy is at least
  `2 / ((N - 1)(N - 2))` times the squared norm on the subspace
  orthogonal to constants and degree one. The same estimate yields a
  polynomial stability bound.
  [Frobenius decomposition](Slice/FKN/Spectrum/FrobeniusDecomposition.lean) ·
  [Specht energy](Slice/BKM/Exact/SpechtEnergy.lean) ·
  [Polynomial gap and stability](Slice/BKM/Exact/PolynomialGap.lean)
- **Johnson-slice profiles and boundaries.** The dot product of two
  coordinate profiles is a normalized sum of pairwise intersection sizes.
  For left-compressed families, the sum can use the rank thresholds on
  pairs of fibers. Two left-compressed families of triples on seven points
  have the same energy, `11/70`, and different positive profile deficits.
  The deficit is exactly the energy above degree one, and it controls the
  squared distance to affine coordinate functions with the sharp degree-two
  coefficient when that degree is present.
  On the slice of pairs on five points, a four-member star has smaller
  edge boundary, energy, and conductance than the colex segment of size four.
  Left shifts reach exactly the sets with at least as many elements in
  each initial segment. On four points a shift can lower the weighted
  deficit and cross its target in colex order.
  [Profile intersections](Slice/Fiber/ProfileIntersections.lean) ·
  [Profile residual and equality cases](Slice/Profile/Residual.lean) ·
  [Fiber-energy counterexample](Slice/Fiber/EnergyProfileObstruction.lean) ·
  [Left-shift order](Slice/Colex/ShiftOrder.lean) ·
  [Colex counterexample](Slice/Colex/Counterexample.lean)
- **Finite tail estimates.** The probability toolkit includes the
  Paley–Zygmund inequality and a first-moment bound for bounded statistics.
  In a family of density `μ` on the slice, the fraction of fibers with at
  least `cμ(n-r+1)` extensions is at least `(1-c)μ/(1-cμ)`.
  [Probability bounds](Probability/Events/SecondMoment.lean) ·
  [Fiber tail](Slice/BlockBump/FiberTail.lean)
- **Bundled verifier views.** A logical field view can be lifted to physical
  bundles exactly when its answers agree at shared read addresses. Physical
  accepting views project to accepting compact views, with each proximity
  bit preserved under re-encoding. Every random tape of the bundled
  algebraic verifier admits an explicit accepting local word.
  [Accepting words](PCP/BGHSV04/Bundle/Physical/AcceptingWord.lean) ·
  [Read addresses](PCP/BGHSV04/Bundle/Physical/ReadAddress.lean) ·
  [Compact projection](PCP/BGHSV04/Bundle/Physical/CompactProjection.lean)
- **Finite-game rounding.** A hidden-edge game can round each nonempty
  answer list to a reply from that list while preserving its average
  acceptance. In a projection game, a constant reply to any fixed
  strategy wins with probability at least the reciprocal of the size
  of the reply alphabet.
  [List rounding](Games/Weighted/ListRounding.lean) ·
  [Constant reply](Games/Projection/Edge/ConstantStrategy.lean) ·
  [Endpoint disintegration](Games/Weighted/LeftDisintegration.lean)
- **Boolean noise and cuts.** The coordinate noise operator is integration
  against independent flips. The correlated pair has uniform marginals,
  and its product expectation has a bilinear Fourier expansion. A coordinate
  dictator cuts with probability `(1 - ρ) / 2` and agrees with probability
  `(1 + ρ) / 2`. The agreement probability also has an affine formula
  in the mean and the noise stability of the `{0,1}` encoding.
  [Flip kernel](Boolean/Noise/Kernel.lean) ·
  [Correlated expectation](Boolean/Noise/PairExpectation.lean) ·
  [Cut and agreement](Boolean/Noise/Cut.lean) ·
  [Stability formula](Boolean/Noise/Agreement.lean)
- **Gaussian bounds for Boolean cuts.** Mossel's two-function theorem
  gives upper and lower bounds for cuts on correlated Boolean cubes
  under the Walsh low-degree influence condition. The threshold is
  uniform in the dimension and the comparison works for either sign
  of correlation with `|ρ| < 1`. The source module identifies the
  correlated-bit product law with the flip kernel. At positive
  correlation, agreement above the Gaussian baseline forces a
  Walsh low-degree influence above a dimension-independent threshold.
  [Correlated-bit source](Invariance/Mossel/BooleanCube/Source.lean) ·
  [Walsh influences](Invariance/Mossel/BooleanCube/Coefficients.lean) ·
  [Gaussian bounds](Invariance/Mossel/BooleanCube/Cut.lean) ·
  [Agreement influence](Invariance/Mossel/BooleanCube/AgreementInfluence.lean)
- **Mixed discrete and Gaussian analysis.** Parseval for finite mixed-basis
  sums, the relation between a canonical Gaussian block square and its
  low-degree influence, and the corresponding coordinate identities.
  [Mixed Parseval](UniqueGames/ConstantRegime/RealChain/Basis/Parseval.lean) ·
  [Gaussian block square](UniqueGames/ConstantRegime/LongCodeMOO/GaussianCoordinate/BlockSquare.lean)
- **Long Code cubic moments.** Both local cubic majorants are integrable
  over the outer Gaussian coordinates, and the averaged Gaussian
  majorant is bounded by twice the averaged discrete majorant.
  [Cubic integrability](UniqueGames/LongCodeMOO/RealChain/Ensemble/CubicIntegrability.lean) ·
  [Averaged bounds](UniqueGames/ConstantRegime/RealChain/Ensemble/GaussianCubicAveraged.lean)
- **Full-atlas list-cover robustness.** The error coefficient is the
  larger of the two agreement-test sample counts, with a minimum of one.
  A combined deficit strictly below its reciprocal forces exact agreement
  on both tests. The global list-size bound is the one from affine gluing.
  A separate finite-family lemma gives a uniform penalty for every positive
  deficit without requiring explicit agreement-test counts.
  [Finite event counts](Probability/Events/FiniteGap.lean) ·
  [Uniform finite penalty](ForMathlib/Algebra/Order/FiniteDeficit.lean) ·
  [Agreement deficit threshold](UniqueGames/ConstantRegime/CompressedQary/ListCover/DeficitGap.lean) ·
  [Robust cover](UniqueGames/ConstantRegime/CompressedQary/ListCover/CompactnessAffineReal.lean)
- **Filtered-diagonal Fourier mass.** The retained and omitted masses
  sum to the full nonconstant mass. For a folded proof, the augmented
  profile has total mass one exactly when the omitted mass vanishes.
  With two labels and two answer coordinates, a mixed-coordinate folded
  proof has a Fourier atom outside rank-one support over every nontrivial
  residue ring. Its omitted mass is `1 - 1/q` for squarefree `q`. Over
  `ZMod 4` with two answer coordinates the omitted mass is `5/8`.
  For prime `q`, the augmented profile has mass `1/q`.
  [Mass decomposition](UniqueGames/ConstantRegime/FilteredDiagonal/Full/RankOneMass.lean) ·
  [Augmented normalization](UniqueGames/ConstantRegime/FilteredDiagonal/Actual/NormalizationDefect.lean) ·
  [Binary example](UniqueGames/ConstantRegime/FilteredDiagonal/Actual/SwappedProof.lean) ·
  [Exact mixed-proof masses](UniqueGames/ConstantRegime/FilteredDiagonal/Folded/MixedProofMass.lean) ·
  [Folded support obstruction](UniqueGames/ConstantRegime/FilteredDiagonal/Folded/Limit.lean)
- **Filtered-diagonal decoding.** Singleton bounds apply to coefficient
  profiles of total mass below one. For an explicit product tail sampler,
  off-codebook rank-one frequencies have uniform zero probability.
  On a permuted edge, the correction is proportional to the geometric
  mean of the two omitted Fourier masses. Honest proofs attain the
  completeness value and have zero omitted mass.
  [Finite-field uniform projections](Probability/FDist/LinearForm.lean) ·
  [Verifier expansion](UniqueGames/ConstantRegime/FilteredDiagonal/Full/RetainedAcceptance.lean) ·
  [One-proof decoding](UniqueGames/ConstantRegime/FilteredDiagonal/Actual/ProductTailDecoding.lean) ·
  [Aligned edge decoding](UniqueGames/ConstantRegime/FilteredDiagonal/Actual/ProductTailEdge.lean) ·
  [Honest completeness](UniqueGames/ConstantRegime/FilteredDiagonal/Actual/ProductTailHonest.lean)
- **Filtered-diagonal game value.** The product tail has independent
  coordinates. At a nonzero answer frequency, every omitted mode that
  contributes for a folded proof has two independent rows. Its
  coefficient is bounded by the square of the honest coefficient.
  Independent label rounding gives a quadratic lower bound on weighted
  Unique Games value from a margin above the resulting baseline. For
  prime alphabets of size at least three this is the original baseline.
  Optimal honest tables attain an exact acceptance formula.
  [Two-coordinate probability bound](Probability/FDist/Pi/TwoCoordinateBound.lean) ·
  [Rank-two estimate](UniqueGames/ConstantRegime/FilteredDiagonal/ProductTail/RankTwo.lean) ·
  [Independent rounding](Games/Projection/Edge/IndependentRounding.lean) ·
  [Game-value bound](UniqueGames/ConstantRegime/FilteredDiagonal/ProductTail/Soundness.lean) ·
  [Honest acceptance](UniqueGames/ConstantRegime/FilteredDiagonal/Actual/ProductTailGameHonest.lean)
- **Repeated tails in tensor spans.** Rank-nullity for the relation space
  of surviving tails, with a duplicate-count formula when the distinct
  block values are linearly independent.
  [Rank-nullity](UniqueGames/ConstantRegime/Pinning/CoverSeparated/TailRank.lean) ·
  [Repeated tails](UniqueGames/ConstantRegime/Pinning/CoverSeparated/BlockTails.lean)
- **PCP resource bounds and finite objectives.** The sliding-scale
  constant-gap construction and resource comparisons, together with models
  for directed cuts, halfspace satisfaction, lattice vectors, and codeword distance.
  [Sliding-scale library](PCP/SlidingScale/All.lean) ·
  [DHK verifier resources](PCP/DHK/UniformVerifier.lean)
- **Inner games for 4-to-1 hardness.** Game 3 sampling and completeness,
  packet and window estimates, and good-tuple probability for `q₀ ≥ 2`.
  [Game 3](Hardness/FourToOne/Inner/Game3.lean) ·
  [Good tuples](Hardness/FourToOne/Inner/GoodTuples.lean)
- **Colouring and Label Cover promises.** In the range `0 < ε ≤ 1`,
  the encoded hypergraph colouring sides are disjoint exactly when the
  palette contains at least two colours. One triple witnesses overlap
  for smaller palettes. The bounded-alphabet `d`-to-one game promise
  uses CSLib Frontier with separated value thresholds.
  [Colouring promise](Hardness/FourToOne/AppendixA/ColoringPromise.lean) ·
  [Label Cover promise](Hardness/FourToOne/Games/LabelCoverGap.lean)

The compressed-code and Grassmann files support parts of the ongoing
constant-regime development. Its end-to-end hardness claim remains open.

## Notes on source papers

The [source-paper notes index](ERRATA.md) records the assessment of each entry,
with a source locator and the reason for its classification. The notes assess
the papers independently of the Lean files included in this snapshot.
The [BGHSV04 amplification note](PCP/BGHSV04/ERRATA.md#e141--unresolved--exact-constant-in-lemma-212)
explains why the included Lean proof uses a larger repetition bound and
where the paper's exact bound can be recovered. The
[ABSSW verifier note](PCP/ABSSW/ERRATA.md#e140--unresolved--soundness-transfer-for-the-expanded-verifier)
describes the remaining soundness comparison for the verifier in Appendix E.
The [rank-three polar note](Grassmann/DegreeOne/ERRATA.md#e247--erratum--theorem-52-omits-rank-three-examples)
records the published correction and a reproducible example.

## Build targets

The default targets and their imports cover every Lean source file in
this snapshot. Import the component or theorem module you need. The
registered targets are listed in [lakefile.toml](lakefile.toml).
To build a single result and its dependencies, use a target such as
`lake build PCP.Dinur.Encoded.FrontierMembership`.

## License and third-party notices

The project code is licensed under [Apache License 2.0](LICENSE).
The compatibility patches modify excerpts from the following pinned sources.

- The [CSLib Frontier patch](patches/cslib-frontier-lean-4.37.patch) adapts 17
  files under `CslibFrontier/` to Lean 4.37 and CSLib v4.37.0. It adds imports
  that are no longer transitive, removes three declarations that CSLib and
  Batteries now provide, and updates a few proofs. The patched files are
  copyright (c) 2026 Bolton Bailey, Erik Demaine, Christian Reitwiessner, and
  Samuel Schlesinger. The upstream files are licensed under Apache 2.0.
  [Pinned source](https://github.com/cslib-community/cslib-frontier/tree/2e77de090fe3586e02a7dbdb62b5f9be6fd904ed)
- The [EtingofRepresentationTheory patch](patches/RepresentationTheoryFormalization-lean-4.37.patch)
  adapts that library to Lean 4.37. EtingofRepresentationTheory, copyright 2026
  mathlib-initiative, is licensed under Apache 2.0.
  [Pinned upstream notice](https://github.com/mathlib-initiative/EtingofRepresentationTheory/blob/f2a70d2fc4095b97b76c176f2353b8e5e8545f45/NOTICE)

The separate Grassmann dependency adapts Yuval Filmus's formalization to
Lean 4.37 and is available under Apache 2.0 with his permission.
[Upstream formalization](https://github.com/YuvalFilmus/grassmann-degree-one)
· [Compatibility release notice](https://github.com/josephbebel/grassmann-degree-one/blob/v4.37.0/NOTICE)

## Upstream contributions

CSLib Frontier is the intended home for reusable computability and
complexity results from this development. Good first candidates are
the encoded promise operations, fixed-alphabet graph decoders, and
polynomial-time NP witness checks. [Encoded reductions](PCP/Dinur/Encoded/FrontierHardness.lean) ·
[Witness checks](PCP/Dinur/Encoded/FrontierMembership.lean)
