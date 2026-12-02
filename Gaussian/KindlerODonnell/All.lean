import Gaussian.KindlerODonnell.Applications
import Gaussian.KindlerODonnell.Cube.Defs
import Gaussian.KindlerODonnell.Cube.FourierTail
import Gaussian.KindlerODonnell.Cube.Hypercontractive
import Gaussian.KindlerODonnell.Cube.Intermediate
import Gaussian.KindlerODonnell.Cube.LevelOne
import Gaussian.KindlerODonnell.Cube.NoisySensitivity
import Gaussian.KindlerODonnell.Cube.PiTensor
import Gaussian.KindlerODonnell.Cube.QFunction
import Gaussian.KindlerODonnell.Cube.RandomRestriction
import Gaussian.KindlerODonnell.Cube.TernaryScalar
import Gaussian.KindlerODonnell.HermiteFormula
import Gaussian.KindlerODonnell.HermiteTail
import Gaussian.KindlerODonnell.Invariance.Basic
import Gaussian.KindlerODonnell.Invariance.Fourth
import Gaussian.KindlerODonnell.Invariance.Mollifier
import Gaussian.KindlerODonnell.Invariance.Tools
import Gaussian.KindlerODonnell.Junta.Basic
import Gaussian.KindlerODonnell.Junta.Noise
import Gaussian.KindlerODonnell.Junta.Restriction
import Gaussian.KindlerODonnell.Junta.Tail
import Gaussian.KindlerODonnell.LedouxTools
import Gaussian.KindlerODonnell.MaxCut.Completeness
import Gaussian.KindlerODonnell.MaxCut.Graph
import Gaussian.KindlerODonnell.MaxCut.Mist
import Gaussian.KindlerODonnell.MaxCut.Soundness
import Gaussian.KindlerODonnell.MaxCut.Theorem
import Gaussian.KindlerODonnell.RotationSensitivity
import Gaussian.KindlerODonnell.Sheppard
import Gaussian.KindlerODonnell.Subadditivity
import Gaussian.KindlerODonnell.SurfaceArea

/-!
# Kindler–O'Donnell, *Gaussian Noise Sensitivity and Fourier Tails*

Imports every module of the formalization of G. Kindler and R. O'Donnell, *Gaussian noise
sensitivity and Fourier tails* (2011). The central result is the subadditivity of Gaussian
rotation sensitivity (Theorem 2.4, and Theorem 1.1: `(1/ℓ) RS_f(ℓε) ≤ RS_f(ε)`). From it the
formalization derives the paper's isoperimetric consequences for volume-`1/2` sets (Theorem 1.2,
and the Gaussian isoperimetric inequality for surface area), the Hermite tail bound (Theorems 1.3
and 2.9), the Boolean Fourier tail bound (Theorem 3.19, an improved Bourgain theorem), and the
Max-Cut gap of the Khot–Kindler–Mossel–O'Donnell (KKMO) reduction (Theorem 2.7).
-/
