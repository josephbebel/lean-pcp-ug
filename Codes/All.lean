import Codes.Framing.DigitCapacity
import Codes.Framing.StreamComplexity
import Codes.Hadamard.Basic
import Codes.Hadamard.CodeListDecoding
import Codes.Hadamard.Soundness
import Codes.ListDecoding.Code
import Codes.ListDecoding.DPCP
import Codes.ListDecoding.DecoderCertificate
import Codes.ListDecoding.DistributionalSoundness
import Codes.ListDecoding.EventList
import Codes.ListDecoding.LocalDecoding
import Codes.ListDecoding.Plotkin
import Codes.ListDecoding.Soundness
import Codes.ReedMuller.Agreement
import Codes.ReedMuller.CodeListDecoding
import Codes.ReedMuller.ConstructionAlgebra
import Codes.ReedMuller.Distance
import Codes.ReedMuller.DistributionalSoundness
import Codes.ReedMuller.HeavyListExistence
import Codes.ReedMuller.LDE
import Codes.ReedMuller.ListDecodingBound
import Codes.ReedMuller.LowDegreeAgreement
import Codes.ReedMuller.LowDegreeExtractionAt
import Codes.ReedMuller.PlotkinListBound
import Codes.ReedMuller.SampledDistributionalSoundness
import Codes.ReedMuller.Uniqueness

/-!
# Codes toolkit

Imports every module of the codes toolkit: Reed–Muller codes (distance, low-degree extensions,
list decoding), Hadamard codes (agreement and list decoding), general list-decoding tools
(local agreement decoding, Plotkin bounds, list-decoder certificates), and optional-word streams.
-/
