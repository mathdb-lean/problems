/-
Copyright (c) 2026 FormalizeMathDB contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalizeMathDB contributors
-/
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-!
# Grothendieck's generalized Hodge conjecture (MathDB 395066)

[Problem](https://mathdb.com/p/395066). See Grothendieck, *Hodge's general conjecture
is false for trivial reasons* (1969), and [Voisin, Introduction](https://arxiv.org/abs/1107.2600).

Use smooth singular cocycles and the de Rham comparison on a smooth projective variety.
Every rational subspace admits a finite basis. The span condition asks for generators
of its complexification in the allowed Hodge types, including in odd degrees. The sum of
restriction kernels is directed by finite unions, so a single support suffices for all
basis vectors. Codimension is measured in the variety. Disjoint components of different
dimensions may be treated separately by projection and finite union.
-/

noncomputable section
open MeasureTheory
open scoped ComplexConjugate ContDiff

namespace Problem.Hodge

/-- Homogeneous coordinates. We use `n` coordinates for projective dimension `n - 1`. -/
abbrev Coord (n : ℕ) := Fin n → ℂ

variable {n k : ℕ}

/-- A projective closed set, represented by its full punctured affine cone. -/
def IsProjectiveClosed (X : Set (Coord n)) : Prop :=
  ∃ S : Set (MvPolynomial (Fin n) ℂ), (∀ f ∈ S, ∃ d, f.IsHomogeneous d) ∧
    ∀ x, x ∈ X ↔ x ≠ 0 ∧ ∀ f ∈ S, MvPolynomial.eval x f = 0

/-- Smoothness of a nonempty pure dimensional variety by the local Jacobian criterion.
The cone has dimension `d + 1`. Its reduced equations cut it out locally with full rank. -/
def IsSmoothProjective (X : Set (Coord n)) (d : ℕ) : Prop :=
  X.Nonempty ∧ d < n ∧ IsProjectiveClosed X ∧ ∀ x ∈ X,
    ∃ (U : Set (Coord n)) (f : Fin (n - (d + 1)) → MvPolynomial (Fin n) ℂ),
      IsOpen U ∧ x ∈ U ∧ (∀ y ∈ U, y ∈ X ↔ ∀ j, MvPolynomial.eval y (f j) = 0) ∧
      LinearIndependent ℂ (fun j => fderiv ℂ (fun z => MvPolynomial.eval z (f j)) x)

/-- Irreducibility among closed projective subsets. -/
def IsIntegralClosed (X : Set (Coord n)) : Prop :=
  X.Nonempty ∧ IsProjectiveClosed X ∧
    ∀ Y Z, IsProjectiveClosed Y → IsProjectiveClosed Z → X = Y ∪ Z → X = Y ∨ X = Z

/-- Every chain of irreducible subsets in the support has length at most `d - c`.
The empty support is allowed for every `c`, including `c > d`. -/
def HasCodimAtLeast (Z : Set (Coord n)) (d c : ℕ) : Prop :=
  ∀ (r : ℕ) (Y : Fin (r + 1) → Set (Coord n)), StrictMono Y →
    (∀ j, IsIntegralClosed (Y j) ∧ Y j ⊆ Z) → r + c ≤ d

/-- Closed standard simplex, with barycentric coordinate zero omitted. -/
def simplex (k : ℕ) : Set (Fin k → ℝ) :=
  {t | (∀ i, 0 ≤ t i) ∧ ∑ i, t i ≤ 1}

/-- Ambient parametrizations of lifted simplices. -/
abbrev Param (n k : ℕ) := (Fin k → ℝ) → Coord n

/-- Smooth on a neighborhood of the simplex, with the simplex landing in the cone. -/
def IsSimplex (X : Set (Coord n)) (s : Param n k) : Prop :=
  ∀ t ∈ simplex k, ContDiffAt ℝ ∞ s t ∧ s t ∈ X

/-- Insert a zero barycentric coordinate, then drop the first coordinate. -/
def face (i : Fin (k + 2)) (t : Fin k → ℝ) : Fin (k + 1) → ℝ :=
  let b := Fin.cons (α := fun _ : Fin (k + 1) => ℝ) (1 - ∑ j, t j) t
  fun j => Fin.insertNth (α := fun _ => ℝ) i 0 b j.succ

variable {R : Type} [Field R]

/-- Cochains are functions on the actual projective simplices. Values outside their
domain are ignored throughout. -/
def Descends (X : Set (Coord n)) (u : Param n k → R) : Prop :=
  ∀ s t, IsSimplex X s → IsSimplex X t →
    (∀ a ∈ simplex k, ∃ z : ℂ, z ≠ 0 ∧ s a = z • t a) → u s = u t

/-- Singular coboundary, using the vertex order `0, …, k+1`. -/
def coboundary (u : Param n k → R) (s : Param n (k + 1)) : R :=
  ∑ i : Fin (k + 2), (-1 : R) ^ i.val * u (s ∘ face i)

/-- A cocycle on a projective subset. -/
def IsCocycle (X : Set (Coord n)) (u : Param n k → R) : Prop :=
  Descends X u ∧ ∀ s, IsSimplex X s → coboundary u s = 0

/-- Vanishing in ordinary, unreduced cohomology. In degree zero there are no boundaries
other than zero. Only simplices in the specified subset enter this test. -/
def IsExactOn (X : Set (Coord n)) : {m : ℕ} → (Param n m → R) → Prop
  | 0, u => ∀ s, IsSimplex X s → u s = 0
  | m + 1, u => ∃ v : Param n m → R, Descends X v ∧
      ∀ s, IsSimplex X s → u s = coboundary v s

/-- Coefficients of a form in the coordinate wedges with `p` holomorphic slots followed
by `k - p` antiholomorphic slots. -/
abbrev Coeff (n k : ℕ) := (Fin k → Fin n) → Coord n → ℂ

/-- Integrate the pullback using the real derivative of the lift. The determinant
alternates the coordinate differentials, conjugating the last `k - p` rows. -/
def period (p : ℕ) (a : Coeff n k) (s : Param n k) : ℂ :=
  ∫ t in simplex k, ∑ I : Fin k → Fin n, a I (s t) *
    Matrix.det (Matrix.of fun (i j : Fin k) =>
      let z := fderiv ℝ s t (Pi.single j 1) (I i)
      if i.val < p then z else conj z)

/-- A representative of pure type `(p,k-p)`. Smooth coefficients on the cone can be
extended to a neighborhood by a tubular retraction. Descent and Stokes on arbitrarily
small simplices enforce that the restricted form is basic and closed. -/
def HasType (X : Set (Coord n)) (p : ℕ) (u : Param n k → ℂ) : Prop :=
  ∃ a : Coeff n k, (∀ I, ∀ x ∈ X, ContDiffAt ℝ ∞ (a I) x) ∧
    IsCocycle X (period p a) ∧ IsExactOn X (fun s => u s - period p a s)

/-- Complex coefficients giving a class of an allowed bidegree in a rational family. -/
def pureCoefficients {r : ℕ} (X : Set (Coord n)) (c : ℕ) (u : Fin r → Param n k → ℚ) :
    Set (Fin r → ℂ) :=
  {b | ∃ p : ℕ, c ≤ p ∧ p + c ≤ k ∧
    HasType X p (fun s => ∑ i, b i * (u i s : ℂ))}

/-- The classes span a rational sub-Hodge structure of coniveau at least `c`.
One may always use a basis. If `2*c > k`, only the empty basis is needed. -/
def HasHodgeConiveau {r : ℕ} (X : Set (Coord n)) (c : ℕ) (u : Fin r → Param n k → ℚ) :
    Prop :=
  (∀ i, IsCocycle X (u i)) ∧ Submodule.span ℂ (pureCoefficients X c u) = ⊤

/-- Geometric coniveau via the kernel of restriction off an algebraic subset. -/
def HasGeometricConiveau {r : ℕ} (X : Set (Coord n)) (d c : ℕ)
    (u : Fin r → Param n k → ℚ) : Prop :=
  ∃ Z, IsProjectiveClosed Z ∧ Z ⊆ X ∧ HasCodimAtLeast Z d c ∧
    ∀ i, IsExactOn (X \ Z) (u i)

end Problem.Hodge
end

open Problem.Hodge

namespace Problem

/-- Every rational sub-Hodge structure of Hodge coniveau at least c is supported
in codimension at least c. -/
abbrev Target : Prop :=
  ∀ (n d : ℕ) (X : Set (Coord n)), IsSmoothProjective X d →
    ∀ (k c r : ℕ) (u : Fin r → Param n k → ℚ),
      HasHodgeConiveau X c u → HasGeometricConiveau X d c u

end Problem
