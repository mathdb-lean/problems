/-
Copyright (c) 2026 FormalizeMathDB contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalizeMathDB contributors
-/
import Mathlib.Algebra.Category.ModuleCat.Ulift
import Mathlib.AlgebraicGeometry.Geometrically.Irreducible
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.AlgebraicGeometry.Morphisms.OpenImmersion
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Basic
import Mathlib.AlgebraicGeometry.Sites.ElladicCohomology
import Mathlib.Analysis.Complex.Basic
import Mathlib.CategoryTheory.Abelian.Injective.Resolution
import Mathlib.CategoryTheory.Sites.Abelian
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.NumberTheory.Cyclotomic.CyclotomicCharacter
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.Topology.ContinuousMap.Algebra
import Mathlib.Topology.Irreducible

/-!
# Tate conjecture (MathDB 315944)

[Problem](https://mathdb.com/p/315944). J. Tate, Algebraic cycles and poles of
zeta functions (1965). We use the following equivalent form of surjectivity.

* Work over an algebraic closure by purely inseparable invariance. Untwisted
  cochains carry the pullback action. Tensoring with the i-th Tate twist
  multiplies it by the i-th power of the cyclotomic character.
* In degree 2i, geometric coniveau i is precisely the span of geometric cycle
  classes. Indeed localization identifies the kernel with the image of cohomology
  with supports. Removing the singular loci, intersections of distinct components
  and components of higher codimension does not change that group in degree 2i
  by purity. On the remaining disjoint smooth components, purity gives one
  generator for each component, its fundamental class.
* For an invariant sum, average over a common finite field of definition.
  Orbit sums are classes of cycles over the base up to nonzero multiplicities,
  including possible inseparable degrees, invertible in rational coefficients.

See Bloch and Ogus, Gersten's conjecture and the homology of schemes, §6, and
Bhatt and Scholze, [The pro-étale topology for schemes](https://arxiv.org/abs/1309.1198), §6.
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

end
end Problem.Monodromy
end

section
namespace Problem

variable {X : Type*} [TopologicalSpace X]

/-- Every point of the support lies at the start of a chain of length at least `c`. -/
def HasCodimensionAtLeast (Z : Set X) (c : ℕ) : Prop :=
  ∀ x ∈ Z, ∃ Y : Fin (c + 1) → Set X, StrictMono Y ∧
    ∀ i, IsClosed (Y i) ∧ IsIrreducible (Y i) ∧ x ∈ Y i

/-- There is an open set where the class vanishes whose complement has codimension
at least `c`. -/
def HasGeometricConiveau (c : ℕ) (vanishes : Set X → Prop) : Prop :=
  ∃ U : Set X, IsOpen U ∧ HasCodimensionAtLeast Uᶜ c ∧ vanishes U

end Problem
end

noncomputable section

open AlgebraicGeometry CategoryTheory Opposite Problem.Monodromy
namespace Problem

variable {K B : Type} [Field K] [Field B] [Algebra K B]

attribute [local instance] MvPolynomial.gradedAlgebra

/-- An immersion as a closed subscheme of projective space over the specified field. -/
def ProjectiveOverField {X : Scheme.{0}} (f : X ⟶ Spec (CommRingCat.of K)) : Prop :=
  ∃ n : ℕ, let S := MvPolynomial.homogeneousSubmodule (Fin (n + 1)) K
    ∃ (h : K →+* ↥(S 0)) (a : X ⟶ Proj S),
      (∀ x, (h x).val = MvPolynomial.C x) ∧ IsClosedImmersion a ∧
        a ≫ Proj.toSpecZero S ≫ Spec.map (CommRingCat.ofHom h) = f

/-- The action on the geometric fiber covers the field automorphism and fixes X. -/
def IsBaseAction {X Y : Scheme.{0}} (a : Y ⟶ X) (b : Y ⟶ Spec (CommRingCat.of B))
    (s : (B ≃ₐ[K] B) → (Y ⟶ Y)) : Prop :=
  ∀ σ, s σ ≫ a = a ∧ s σ ≫ b = b ≫ Spec.map (CommRingCat.ofHom σ.toRingHom)

/-- Tate surjectivity in every codimension for every smooth projective geometrically
irreducible variety over a finitely generated field. -/
abbrev Target : Prop :=
  ∀ (K : Type) [Field K], (∃ t : Finset K, Subfield.closure (t : Set K) = ⊤) →
    ∀ (ℓ : ℕ) [Fact ℓ.Prime], (ℓ : K) ≠ 0 →
    ∀ (B : Type) [Field B] [Algebra K B] [IsAlgClosure K B],
    ∀ {X Y : Scheme.{0}} (f : X ⟶ Spec (CommRingCat.of K)),
    Smooth f → GeometricallyIrreducible f → ProjectiveOverField f →
    ∀ (a : Y ⟶ X) (b : Y ⟶ Spec (CommRingCat.of B)),
    IsPullback a b f (Spec.map (CommRingCat.ofHom (algebraMap K B))) →
    ∀ (s : (B ≃ₐ[K] B) → (Y ⟶ Y)), IsBaseAction a b s →
    ∀ (i : ℕ) [CategoryTheory.Limits.HasZeroObject (Coeff ℓ)] (F : Coeff ℓ),
    IsRationalSheaf F → ∀ (R : InjectiveResolution F) (z : Sections R Y (2 * i)),
    (R.cocomplex.d (2 * i) (2 * i + 1)).hom.app (op Y) z = 0 →
    (∀ σ, IsBoundary R Y (2 * i)
      (((cyclotomicCharacter B ℓ σ.toRingEquiv).val : ℚ_[ℓ]) ^ i •
        (R.cocomplex.X (2 * i)).obj.map (s σ).op z - z)) →
    HasGeometricConiveau i (fun U : Set Y =>
      ∃ (V : Scheme.{0}) (j : V ⟶ Y), IsOpenImmersion j ∧ Set.range j = U ∧
        IsBoundary R V (2 * i) ((R.cocomplex.X (2 * i)).obj.map j.op z))

end Problem
