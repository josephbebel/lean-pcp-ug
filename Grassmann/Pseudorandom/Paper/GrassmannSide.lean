import Grassmann.Graph.Adjacency
import Grassmann.Graph.DensityEdgeBound
import Grassmann.Graph.Degree
import Grassmann.Graph.Expansion
import Grassmann.Pseudorandom.Fact17
import Grassmann.Graph.Hyperplane
import Grassmann.Graph.Interval
import Grassmann.Graph.IntervalSampler
import Grassmann.Graph.IntervalTransport
import Grassmann.Pseudorandom.Expansion.Lemma27
import Grassmann.Pseudorandom.Expansion.Lemma27Uniformity
import Grassmann.Graph.NeighborChart
import Grassmann.Pseudorandom.Theorem18
import Grassmann.Pseudorandom.Expansion.Theorem24

/-!
# The Grassmann graph side of Khot–Minzer–Safra

Imports the modules that develop the Grassmann graph of Khot–Minzer–Safra, *Pseudorandom sets
in Grassmann graph have near-perfect expansion* (ECCC TR18-006), on `GrVertex ell V`:

* `Grassmann.Graph.Adjacency`: Definition 1.5 and the neighbour chart `L'(b, y)`.
* `Grassmann.Graph.Hyperplane`: nonzero functionals versus hyperplanes, and their counts.
* `Grassmann.Graph.NeighborChart`: surjectivity of the chart and its constant fibre size
  `2 ^ (ell - 1)`.
* `Grassmann.Graph.Degree`: regularity of `Gr_{k,ℓ}`.
* `Grassmann.Graph.Expansion`: the expansion `Φ(S)` of Definition 1.5.
* `Grassmann.Graph.DensityEdgeBound`: a set of density `ε` keeps an `ε` fraction of the edges,
  a step the paper does not prove.
* `Grassmann.Graph.Interval`, `Grassmann.Graph.IntervalSampler`: Definition 1.6 and the
  factorization of its sampler.
* `Grassmann.Graph.IntervalTransport`: transporting a set across the isomorphism of
  Definition 1.6.
* `Grassmann.Pseudorandom.Fact17`: Fact 1.7, with the printed form refuted.
* `Grassmann.Pseudorandom.Expansion.Lemma27Uniformity`,
  `Grassmann.Pseudorandom.Expansion.Lemma27`: Lemma 2.7.
* `Grassmann.Pseudorandom.Expansion.Theorem24`, `Grassmann.Pseudorandom.Theorem18`: Theorem 2.4
  and Theorem 1.8.
-/
