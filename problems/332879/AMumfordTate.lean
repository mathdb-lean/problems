/-
Copyright (c) 2026 FormalizeMathDB contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalizeMathDB contributors
-/
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Basic
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.NumberTheory.Padics.PadicNumbers
import Mathlib.RingTheory.MvPolynomial.Basic

/-!
# Mumford–Tate for abelian varieties (MathDB 332879)

[Problem](https://mathdb.com/p/332879). See [Sutherland, Sato–Tate distributions]
(https://arxiv.org/abs/1604.01256), the Mumford–Tate conjecture.

Choose a projective embedding over the number field and a basis of the period lattice.
Uniformization identifies this lattice with integral first homology. Dividing its basis
by all powers of ℓ gives the corresponding Tate basis. Thus both groups are tested in
the same coordinates. A compact immersed torus with precisely these fibers is embedded
on the quotient. The algebraic addition graph descends the embedding's image and its
group law to the number field. Equality on algebraically closed points detects equality
of algebraic subgroups in characteristic zero.
-/

noncomputable section
namespace Problem.AbelianPeriods

variable {g n r : ℕ}

/-- Equality of two nonzero representatives of the same projective point. -/
def SamePoint (a b : Fin n → ℂ) : Prop :=
  a ≠ 0 ∧ ∃ z : ℂ, z ≠ 0 ∧ b = z • a

/-- The map is a holomorphic immersion after passing to projective space. Only
normalized local lifts are differentiated, so a choice of representatives is harmless. -/
def IsProjectiveImmersion (f : (Fin g → ℂ) → Fin n → ℂ) : Prop :=
  ∀ x, ∃ (U : Set (Fin g → ℂ)) (j : Fin n) (s : (Fin g → ℂ) → Fin n → ℂ),
    IsOpen U ∧ x ∈ U ∧ DifferentiableOn ℂ s U ∧ Function.Injective (fderiv ℂ s x) ∧
    ∀ y ∈ U, SamePoint (f y) (s y) ∧ s y j = 1

/-- The entire addition graph on projective points is cut out by equations over `K`.
The three independent scalings are quantified, so multihomogeneous equations are
equivalent to these equations by splitting into multidegrees. -/
def HasAlgebraicAddition (K : IntermediateField ℚ ℂ) (f : (Fin g → ℂ) → Fin n → ℂ) :
    Prop :=
  ∃ S : Set (MvPolynomial (Fin 3 × Fin n) K), ∀ v : Fin 3 → Fin n → ℂ,
    (∀ i, v i ≠ 0) →
      ((∀ p ∈ S, MvPolynomial.eval₂ (algebraMap K ℂ) (fun ij => v ij.1 ij.2) p = 0) ↔
        ∃ x y, SamePoint (f x) (v 0) ∧ SamePoint (f y) (v 1) ∧
          SamePoint (f (x + y)) (v 2))

/-- Period coordinates on an abelian variety over `K`. The image of the integer
lattice under `periods` is exactly the period lattice of the parametrization. -/
structure Presentation (K : IntermediateField ℚ ℂ) (g n r : ℕ) where
  /-- A real-linear isomorphism sending the standard basis to a period basis. -/
  periods : (Fin r → ℝ) ≃ₗ[ℝ] (Fin g → ℂ)
  /-- Representatives of points in a projective embedding. -/
  point : (Fin g → ℂ) → Fin n → ℂ
  /-- The analytic embedding condition, locally on the universal cover. -/
  immersion : IsProjectiveImmersion point
  /-- The quotient is taken by precisely the integral periods. -/
  fibers : ∀ x y, SamePoint (point x) (point y) ↔
    ∃ m : Fin r → ℤ, x - y = periods (fun i => (m i : ℝ))
  /-- Descent of the variety and its group law to the number field. -/
  addition : HasAlgebraicAddition K point

/-- Polynomial functions in the entries of an invertible matrix. -/
abbrev Equation (r : ℕ) (F : Type) [Field F] := MvPolynomial (Fin r × Fin r) F

/-- The simultaneous zeros of equations in the open general linear group. -/
def Zeros {F L : Type} [Field F] [Field L] [Algebra F L] (S : Set (Equation r F))
    (M : (Matrix (Fin r) (Fin r) L)ˣ) : Prop :=
  ∀ p ∈ S, MvPolynomial.eval₂ (algebraMap F L) (fun ij => M.val ij.1 ij.2) p = 0

/-- Equations cutting out an algebraic subgroup over the rationals, tested over ℂ. -/
def DefinesSubgroup (S : Set (Equation r ℚ)) : Prop :=
  Zeros S (1 : (Matrix (Fin r) (Fin r) ℂ)ˣ) ∧
    ∀ A B : (Matrix (Fin r) (Fin r) ℂ)ˣ, Zeros S A → Zeros S B → Zeros S (A * B⁻¹)

variable {K : IntermediateField ℚ ℂ}

/-- Real points of the Deligne torus act by complex scalar multiplication.
Columns are the images of the period basis vectors. -/
def IsHodgeMatrix (A : Presentation K g n r) (M : (Matrix (Fin r) (Fin r) ℂ)ˣ) : Prop :=
  ∃ z : ℂ, z ≠ 0 ∧ ∀ i j,
    M.val i j = ((A.periods.symm (z • A.periods (Pi.single j 1)) i : ℝ) : ℂ)

/-- Intersection of all rational algebraic subgroups containing the Hodge image,
evaluated after scalar extension. Subgroup closure is essential here. -/
def InMumfordTate {L : Type} [Field L] [CharZero L] (A : Presentation K g n r)
    (M : (Matrix (Fin r) (Fin r) L)ˣ) : Prop :=
  ∀ S : Set (Equation r ℚ), DefinesSubgroup S →
    (∀ H, IsHodgeMatrix A H → Zeros S H) → Zeros S M

variable (ℓ : ℕ) [Fact ℓ.Prime]

/-- Divide a period by `ℓ ^ m` on the universal cover, then project to the variety. -/
def divisionPoint (A : Presentation K g n r) (m : ℕ) (b : Fin r → ℤ) : Fin n → ℂ :=
  A.point (A.periods (fun i => (b i : ℝ) / (ℓ : ℝ) ^ m))

/-- Matrix of a field automorphism on the Tate module. The integral columns are
specified modulo every power of ℓ by the action on division points. -/
def IsTateMatrix (A : Presentation K g n r) (σ : ℂ ≃ₐ[K] ℂ)
    (M : (Matrix (Fin r) (Fin r) ℚ_[ℓ])ˣ) : Prop :=
  ∀ (m : ℕ) (j : Fin r), ∃ b : Fin r → ℤ,
    (∀ i, ‖M.val i j - (b i : ℚ_[ℓ])‖ ≤ ((ℓ : ℝ) ^ m)⁻¹) ∧
    SamePoint (fun i => σ (divisionPoint ℓ A m (Pi.single j 1) i))
      (divisionPoint ℓ A m b)

/-- The connected monodromy group is the intersection of the Zariski closures after
all finite extensions. Every Galois automorphism extends to ℂ, and the torsion points
are algebraic. The finite extension killing the component group occurs in this family. -/
def InConnectedMonodromy (A : Presentation K g n r)
    (M : (Matrix (Fin r) (Fin r) (AlgebraicClosure ℚ_[ℓ]))ˣ) : Prop :=
  ∀ E : IntermediateField ℚ ℂ, K ≤ E → FiniteDimensional ℚ E →
    ∀ p : Equation r ℚ_[ℓ],
      (∀ σ : ℂ ≃ₐ[K] ℂ, (∀ z ∈ E, σ z = z) →
        ∀ B, IsTateMatrix ℓ A σ B → Zeros {p} B) → Zeros {p} M

end Problem.AbelianPeriods
end

open Problem.AbelianPeriods

namespace Problem

/-- The connected ℓ-adic algebraic monodromy group equals the scalar extension of
the Mumford–Tate group, for each abelian variety and each prime. -/
abbrev Target : Prop :=
  ∀ (K : IntermediateField ℚ ℂ) [NumberField K] (g n : ℕ)
    (A : Presentation K g n (2 * g)) (ℓ : ℕ) [Fact ℓ.Prime],
    ∀ M, InConnectedMonodromy ℓ A M ↔ InMumfordTate A M

end Problem
