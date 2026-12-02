import Codes.Spielman.Basic
import Codes.Spielman.Circuit
import Codes.Spielman.Circuit.BinaryLinearMap
import Codes.Spielman.Circuit.BooleanGates
import Codes.Spielman.Circuit.IndexedBlocks
import Codes.Spielman.Circuit.TableLookup
import Codes.Spielman.Circuit.TaggedBlocks
import Codes.Spielman.Circuit.XorHom
import Codes.Spielman.ExplicitEnumeration
import Codes.Spielman.Family
import Codes.Spielman.FixedStrongLabel
import Codes.Spielman.Lemma18
import Codes.Spielman.LocalCircuit
import Codes.Spielman.LocalDistance
import Codes.Spielman.PaddedCorrection
import Codes.Spielman.Parameters
import Codes.Spielman.Recursive
import Codes.Spielman.RecursiveDistance
import Codes.Spielman.Reduction
import Codes.Spielman.RegularRound
import Codes.Spielman.Round
import Codes.Spielman.SharedLocalCircuit
import Codes.Spielman.StrongExpander
import Codes.Spielman.StrongRank
import Codes.Spielman.StrongRankDigits
import Codes.Spielman.Systematic
import Codes.Spielman.TannerAssembly
import Codes.Spielman.TannerCircuit
import Codes.Spielman.Theorem19
import Codes.Spielman.VariableLength

/-!
# Spielman, Linear-time encodable and decodable error-correcting codes

Imports every module of the Spielman component: the explicit expander-based recursive encoder of
Spielman's construction and Theorem 19 in decoder-free form (`exists_binaryECCFamily`), a binary
code family of constant rate and constant relative distance with linear-size encoding circuits.
-/
