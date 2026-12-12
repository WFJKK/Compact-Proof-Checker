import MechLib.Basic
import MechLib.WeightedAverage
import MechLib.Softmax
import MechLib.MeanDiff
import MechLib.RowSpread
import MechLib.ReLU
import MechLib.Boxes
import MechLib.Affine
import MechLib.Margins
import MechLib.Norms
import MechLib.Rearrange
import MechLib.Convexity
import MechLib.Symmetry
import MechLib.Activations
import MechLib.Fourier
import MechLib.LowRank
import MechLib.Gaussian
import MechLib.Events
import MechLib.GaussianLinear
import MechLib.Homogeneous
import MechLib.GaussianCones
import MechLib.Moments
import MechLib.NormalDensity
import MechLib.GaussianSlabs
import MechLib.OrderStatistics
import MechLib.TrigBounds
import MechLib.ChiSquare
import MechLib.GaussianCaps
import MechLib.GaussianOrthants
import MechLib.Concentration
import MechLib.Normalization
import MechLib.Rotary
import MechLib.Convolution
import MechLib.Poincare
import MechLib.RandomProjection
import MechLib.Pinsker
import MechLib.TrigTaylor
import MechLib.SimplicialCones
import MechLib.IndependentCoordinates
import MechLib.TopValues
import MechLib.Quadrature
import MechLib.CrossEntropy
import MechLib.ConeBounds
import MechLib.MarginLoss
import MechLib.Sequential
import MechLib.Layers
import MechLib.SortedValues
import MechLib.CoordinateErrors
import MechLib.DatasetLoss
import MechLib.GaussianRadius
import MechLib.ThresholdCounts
import MechLib.SortedLaw
import MechLib.RankIntervals
import MechLib.StateSets
import MechLib.WedgeMoments
import MechLib.GeluTanh
import MechLib.Rounding
import MechLib.BoundedLogits
import MechLib.NormalizationFloor
import MechLib.RoundingOps

/-!
# MechLib

General theorems that Mathlib lacks and that proofs about small networks use. Every file is about
numbers, finite sums, matrices, functions and probability measures: none names a network, a task or
a checker. `docs/MECHLIB.md` lists the theorems file by file.
-/
