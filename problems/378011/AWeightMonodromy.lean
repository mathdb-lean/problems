/-
Copyright (c) 2026 FormalizeMathDB contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalizeMathDB contributors
-/
import Mathlib.Algebra.Category.ModuleCat.Ulift
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.AlgebraicGeometry.Sites.ElladicCohomology
import Mathlib.Analysis.Complex.Basic
import Mathlib.CategoryTheory.Abelian.Injective.Resolution
import Mathlib.CategoryTheory.Sites.Abelian
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.Topology.ContinuousMap.Algebra

/-!
# Weight–monodromy conjecture (MathDB 378011)

[Problem](https://mathdb.com/p/378011). See T. Ito,
[Conjecture 2.3 and Remark 2.4](https://arxiv.org/abs/math/0308141).

Work over an algebraic closure, using invariance of étale cohomology under purely
inseparable extensions. A residue representative system specifies q. Geometric Frobenius
acts by inverse q-power on residues. A nontrivial unipotent inertia element, when one
exists, has logarithm a nonzero scalar multiple of the monodromy operator by the open
inertia formula applied to a positive power. Its difference from the identity therefore
gives the same filtration. The trivial case uses the zero operator. Squaring the norm
avoids half-integral exponents without losing the sign of the weight.
-/

noncomputable section
namespace Problem.Monodromy

open AlgebraicGeometry CategoryTheory Opposite
open scoped Matrix

variable {ℓ : ℕ} [Fact ℓ.Prime]

/-- Coefficients live one universe above the underlying schemes. -/
abbrev Coeff (ℓ : ℕ) [Fact ℓ.Prime] :=
  Sheaf (Scheme.proetaleTopology.{0}) (ModuleCat.{1} ℚ_[ℓ])

/-- The continuous ℓ-adic coefficient sheaf, specified by a natural identification on
every scheme. In particular the topology on the target field is its ℓ-adic topology. -/
def IsRationalSheaf (F : Coeff ℓ) : Prop :=
  ∃ e : ∀ U : Scheme.{0}, F.obj.obj (op U) ≃ₗ[ℚ_[ℓ]] C(U, ℚ_[ℓ]),
    ∀ (U V : Scheme.{0}) (f : U ⟶ V) (s : F.obj.obj (op V)) (x : U),
      e U (F.obj.map f.op s) x = e V s (f x)

section
variable {F : Coeff ℓ} [CategoryTheory.Limits.HasZeroObject (Coeff ℓ)]

/-- Global sections on a scheme in degree `w` of the chosen resolution. -/
abbrev Sections (R : InjectiveResolution F) (Y : Scheme.{0}) (w : ℕ) :=
  (R.cocomplex.X w).obj.obj (op Y)

/-- A boundary in the complex of sections. In degree zero this means zero. -/
def IsBoundary (R : InjectiveResolution F) (Y : Scheme.{0}) (w : ℕ)
    (x : Sections R Y w) : Prop :=
  x = 0 ∨ ∃ (i : ℕ) (_ : i + 1 = w) (z : Sections R Y i),
    (R.cocomplex.d i w).hom.app (op Y) z = x

/-- A linear family of representative cycles inducing an isomorphism onto cohomology. -/
def IsCohomologyBasis (R : InjectiveResolution F) (Y : Scheme.{0}) (w : ℕ) {d : ℕ}
    (b : (Fin d → ℚ_[ℓ]) →ₗ[ℚ_[ℓ]] Sections R Y w) : Prop :=
  (∀ v, (R.cocomplex.d w (w + 1)).hom.app (op Y) (b v) = 0) ∧
  (∀ v, IsBoundary R Y w (b v) → v = 0) ∧
  ∀ z : Sections R Y w, (R.cocomplex.d w (w + 1)).hom.app (op Y) z = 0 →
    ∃ v, IsBoundary R Y w (z - b v)

end

/-- A matrix action must agree modulo boundaries with pullback on every basis vector
and every linear combination. Quantification over a resolution avoids choosing a
functorial resolution. The same resolution computes all automorphisms. -/
def RealizesAction {G : Type} {d : ℕ} (Y : Scheme.{0}) (w : ℕ) (action : G → (Y ⟶ Y))
    (ρ : G → Matrix (Fin d) (Fin d) ℚ_[ℓ]) : Prop :=
  ∃ zero : CategoryTheory.Limits.HasZeroObject (Coeff ℓ),
    letI := zero
    ∃ (F : Coeff ℓ) (_ : IsRationalSheaf F) (R : InjectiveResolution F)
    (b : (Fin d → ℚ_[ℓ]) →ₗ[ℚ_[ℓ]] Sections R Y w), IsCohomologyBasis R Y w b ∧
      ∀ σ v, IsBoundary R Y w
        ((R.cocomplex.X w).obj.map (action σ).op (b v) - b ((ρ σ).mulVec v))

variable {L : Type} [Field L] {d : ℕ}

/-- The centered monodromy filtration. A negative image exponent means the full
space. This expression also works with `T - 1` instead of `log T` for unipotent `T`,
since the powers have the same kernels and images. -/
def InFiltration (N : Matrix (Fin d) (Fin d) L) (k : ℤ) (v : Fin d → L) : Prop :=
  v ∈ Submodule.span L {x | ∃ (i : ℕ) (y : Fin d → L),
    (N ^ (i + 1)).mulVec x = 0 ∧ (N ^ ((i : ℤ) - k).toNat).mulVec y = x}

/-- An eigenvector modulo the preceding filtration step. -/
def GradedEigenvalue (N Φ : Matrix (Fin d) (Fin d) L) (k : ℤ) (a : L) : Prop :=
  ∃ v, InFiltration N k v ∧ ¬ InFiltration N (k - 1) v ∧
    InFiltration N (k - 1) (Φ.mulVec v - a • v)

end Problem.Monodromy
end

open AlgebraicGeometry CategoryTheory Problem.Monodromy

namespace Problem

variable {K B : Type} [NontriviallyNormedField K] [NormedField B] [Algebra K B]

/-- Representatives of the residue field of K in its closed unit ball. -/
def ResidueSize (K : Type) [NontriviallyNormedField K] (q : ℕ) : Prop :=
  ∃ a : Fin q → K, (∀ i, ‖a i‖ ≤ 1) ∧ (∀ i j, ‖a i - a j‖ < 1 → i = j) ∧
    ∀ x : K, ‖x‖ ≤ 1 → ∃ i, ‖x - a i‖ < 1

/-- An automorphism acts trivially on the residue field. -/
def Inertia (σ : B ≃ₐ[K] B) : Prop := ∀ x : B, ‖x‖ ≤ 1 → ‖σ x - x‖ < 1

/-- A lift of inverse Frobenius. -/
def GeometricFrobenius (q : ℕ) (σ : B ≃ₐ[K] B) : Prop :=
  ∀ x : B, ‖x‖ ≤ 1 → ‖(σ x) ^ q - x‖ < 1

/-- The action on the geometric fiber covers the field automorphism and fixes X. -/
def IsBaseAction {X Y : Scheme.{0}} (a : Y ⟶ X) (b : Y ⟶ Spec (CommRingCat.of B))
    (s : (B ≃ₐ[K] B) → (Y ⟶ Y)) : Prop :=
  ∀ σ, s σ ≫ a = a ∧ s σ ≫ b = b ≫ Spec.map (CommRingCat.ofHom σ.toRingHom)

/-- Deligne's conjecture for every smooth proper variety over a non-archimedean
local field, including both equal and mixed characteristic. -/
abbrev Target : Prop :=
  ∀ (K : Type) [NontriviallyNormedField K] [LocallyCompactSpace K],
    (∀ x y : K, ‖x + y‖ ≤ max ‖x‖ ‖y‖) →
    ∀ (q ℓ : ℕ) [Fact ℓ.Prime], ResidueSize K q → ¬ ℓ ∣ q →
    ∀ (B : Type) [NormedField B] [Algebra K B] [IsAlgClosure K B],
    (∀ x : K, ‖algebraMap K B x‖ = ‖x‖) →
    ∀ {X Y : Scheme.{0}} (f : X ⟶ Spec (CommRingCat.of K)), Smooth f → IsProper f →
    ∀ (a : Y ⟶ X) (b : Y ⟶ Spec (CommRingCat.of B)),
    IsPullback a b f (Spec.map (CommRingCat.ofHom (algebraMap K B))) →
    ∀ (s : (B ≃ₐ[K] B) → (Y ⟶ Y)), IsBaseAction a b s →
    ∀ (w d : ℕ) (ρ : (B ≃ₐ[K] B) → Matrix (Fin d) (Fin d) ℚ_[ℓ]), RealizesAction Y w s ρ →
    ∀ (φ τ : B ≃ₐ[K] B), GeometricFrobenius q φ → Inertia τ → IsNilpotent (ρ τ - 1) →
    (ρ τ = 1 → ∀ σ, Inertia σ → IsNilpotent (ρ σ - 1) → ρ σ = 1) →
    ∀ (k : ℤ) (α : AlgebraicClosure ℚ_[ℓ]),
    GradedEigenvalue ((ρ τ - 1).map (algebraMap ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])))
      ((ρ φ).map (algebraMap ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ]))) k α →
    IsAlgebraic ℚ α ∧ ∀ ι : AlgebraicClosure ℚ_[ℓ] →+* ℂ, ‖ι α‖ ^ 2 = (q : ℝ) ^ ((w : ℤ) + k)

end Problem
