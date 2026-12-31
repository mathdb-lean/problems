/-
Copyright (c) 2026 FormalizeMathDB contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalizeMathDB contributors
-/
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Instances.Matrix

/-!
# Zilber–Pink (MathDB 316098)

[Problem](https://mathdb.com/p/316098). R. Pink, *A combination of the conjectures of
Mordell–Lang and André–Oort* (2005), Definitions 2.1, 2.4 and §4, and Habegger–Pila,
*O-minimality and certain atypical intersections* (2016), §2.

We use the maximal atypical component formulation, including V itself. An irreducible
variety lies in a single connected component of the ambient space. On the mixed side
we use connected uniformizations. Passing to a torsion-free congruence cover preserves
the formulation by finite pullback and projection, preserving dimensions. Images of
subdata include the rational conjugates accounting for Hecke translates. The algebraic
structures must be functorial simultaneously across the entire system.
-/

noncomputable section
namespace Problem.Unlikely

open scoped ComplexConjugate Matrix
open Set

variable {n m : ℕ}

/-- Nonzero vectors are the homogeneous representatives. -/
abbrev Vec (n : ℕ) := Fin n → ℂ

/-- A set cut out inside a specified domain by simultaneous polynomial equations. -/
def Cut {ι : Type} (S T : Set (ι → ℂ)) : Prop :=
  ∃ a : Set (MvPolynomial ι ℂ), ∀ x, x ∈ T ↔ x ∈ S ∧ ∀ f ∈ a, MvPolynomial.eval x f = 0

/-- Equality in projective space on nonzero representatives. -/
def Equivalent (x y : Vec n) : Prop := ∃ z : ℂ, z ≠ 0 ∧ y = z • x

/-- Projectively saturated sets in homogeneous coordinates. -/
def Saturated (X : Set (Vec n)) : Prop :=
  ∀ x ∈ X, x ≠ 0 ∧ ∀ y, Equivalent x y → y ∈ X

/-- Closed in the relative projective Zariski topology. -/
def ClosedIn (X Y : Set (Vec n)) : Prop := Saturated Y ∧ Cut X Y

/-- Irreducibility for the projective Zariski topology. -/
def Irred (X : Set (Vec n)) : Prop :=
  X.Nonempty ∧ ∀ Y Z, ClosedIn X Y → ClosedIn X Z → X = Y ∪ Z → X = Y ∨ X = Z

/-- A quasiprojective variety over ℂ, given by the entire punctured cone. -/
def Variety (X : Set (Vec n)) : Prop :=
  Irred X ∧ ∃ Y Z, ClosedIn {x | x ≠ 0} Y ∧ ClosedIn Y Z ∧ X = Y \ Z

/-- Projective dimension, measured in strict inclusions. -/
def dim (X : Set (Vec n)) : ℕ :=
  sSup {d : ℕ | ∃ Y : Fin (d + 1) → Set (Vec n), StrictMono Y ∧
    ∀ i, ClosedIn X (Y i) ∧ Irred (Y i)}

/-- An irreducible component of a closed intersection. -/
def Component (X W : Set (Vec n)) : Prop :=
  ClosedIn X W ∧ Irred W ∧ ∀ Z, ClosedIn X Z → Irred Z → W ⊆ Z → Z ⊆ W

/-- Rearranging the inequality avoids truncating a negative expected dimension. -/
def Excess (ambient left right actual : ℕ) : Prop := left + right < ambient + actual

/-- Atypicality uses the ambient dimension even when V is contained in a special locus. -/
def Atypical (X : Set (Vec n)) (special : Set (Vec n) → Prop) (V W : Set (Vec n)) :
    Prop :=
  ∃ T, special T ∧ Component (V ∩ T) W ∧ Excess (dim X) (dim V) (dim T) (dim W)

/-- Finiteness of inclusion-maximal atypical subvarieties across all witnesses T. -/
def FiniteMaximal (X : Set (Vec n)) (special : Set (Vec n) → Prop) : Prop :=
  ∀ V, ClosedIn X V → Irred V →
    {W | Atypical X special V W ∧ ∀ Z, Atypical X special V Z → W ⊆ Z → Z ⊆ W}.Finite

/-- A map to a projective space given locally by polynomial representatives.
Denominators may be cleared on principal opens in the source. -/
def Regular {ι : Type} (S : Set (ι → ℂ)) (f : (ι → ℂ) → Vec n) : Prop :=
  ∀ x ∈ S, ∃ (d : MvPolynomial ι ℂ) (p : Fin n → MvPolynomial ι ℂ),
    MvPolynomial.eval x d ≠ 0 ∧ ∀ y ∈ S, MvPolynomial.eval y d ≠ 0 →
      Equivalent (f y) (fun i => MvPolynomial.eval y (p i))

/-- Connected commutative algebraic group with no additive one-parameter subgroup.
Over ℂ this is the semiabelian condition by Chevalley's theorem. -/
structure Semi (n : ℕ) where
  /-- Quasiprojective group. -/
  X : Set (Vec n)
  /-- Connectedness is imposed by irreducibility. -/
  variety : Variety X
  /-- Homogeneous lift of addition. -/
  add : Vec n → Vec n → Vec n
  /-- Homogeneous lift of inversion. -/
  neg : Vec n → Vec n
  /-- Identity representative. -/
  e : Vec n
  /-- Identity belongs to the group. -/
  unit_mem : e ∈ X
  /-- Closure under addition. -/
  add_mem : ∀ x ∈ X, ∀ y ∈ X, add x y ∈ X
  /-- Closure under inversion. -/
  neg_mem : ∀ x ∈ X, neg x ∈ X
  /-- Addition descends. -/
  respect : ∀ x ∈ X, ∀ y ∈ X, ∀ a b, Equivalent x a → Equivalent y b →
    Equivalent (add x y) (add a b)
  /-- Symmetry. -/
  comm : ∀ x ∈ X, ∀ y ∈ X, Equivalent (add x y) (add y x)
  /-- Associativity. -/
  assoc : ∀ x ∈ X, ∀ y ∈ X, ∀ z ∈ X,
    Equivalent (add (add x y) z) (add x (add y z))
  /-- Unit law. -/
  unit : ∀ x ∈ X, Equivalent (add e x) x
  /-- Inverse law. -/
  inverse : ∀ x ∈ X, Equivalent (add (neg x) x) e
  /-- Regularity on the product cone. -/
  reg_add : Regular {u : (Bool × Fin n) → ℂ |
      (fun i => u (false, i)) ∈ X ∧ (fun i => u (true, i)) ∈ X}
    (fun u => add (fun i => u (false, i)) (fun i => u (true, i)))
  /-- Regularity of inversion. -/
  reg_neg : Regular X neg
  /-- Every algebraic homomorphism from the additive group is trivial. -/
  no_additive : ∀ f : ℂ → Vec n, (∀ z, f z ∈ X) →
    Regular (univ : Set (Unit → ℂ)) (fun x => f (x ())) →
    (∀ x y, Equivalent (f (x + y)) (add (f x) (f y))) → ∀ z, Equivalent e (f z)

/-- Torsion cosets of connected algebraic subgroups, including singletons. -/
def SemiSpecial (A : Semi n) (T : Set (Vec n)) : Prop :=
  ∃ H, ClosedIn A.X H ∧ Irred H ∧ A.e ∈ H ∧
    (∀ x ∈ H, ∀ y ∈ H, A.add x (A.neg y) ∈ H) ∧
    ∃ t ∈ A.X, (∃ r : ℕ, 0 < r ∧ Equivalent A.e ((A.add t)^[r] A.e)) ∧
      T = {x ∈ A.X | ∃ y ∈ H, Equivalent x (A.add t y)}

/-! ## Connected mixed Shimura data in matrix coordinates (Pink, Definition 2.1) -/

/-- Matrices in a fixed faithful representation. -/
abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℂ

/-- Complex points of the general linear group. -/
abbrev GLC (n : ℕ) := (Mat n)ˣ

/-- The two characters of the complexified Deligne torus. -/
abbrev Tor := ℂˣ × ℂˣ

/-- Matrix-valued algebraic characters of the Deligne torus. -/
abbrev HMap (n : ℕ) := Tor → GLC n

/-- Rational equations defining a subgroup inside the invertible matrices. -/
def OverQ (P : Subgroup (GLC n)) : Prop :=
  ∃ S : Set (MvPolynomial (Fin n × Fin n) ℚ), ∀ a : GLC n, a ∈ P ↔
    ∀ f ∈ S, MvPolynomial.eval₂ (algebraMap ℚ ℂ) (fun ij => a.val ij.1 ij.2) f = 0

/-- A rational algebraic homomorphism via its closed graph in the product of two GLs.
A bijective homomorphism of algebraic groups in characteristic zero is an isomorphism. -/
def GroupMap (P : Subgroup (GLC n)) (Q : Subgroup (GLC m)) (f : GLC n → GLC m) : Prop :=
  (∀ a ∈ P, f a ∈ Q) ∧ (∀ a ∈ P, ∀ b ∈ P, f (a * b) = f a * f b) ∧
  ∃ S : Set (MvPolynomial ((Fin n × Fin n) ⊕ (Fin m × Fin m)) ℚ),
    ∀ a ∈ P, ∀ b ∈ Q, f a = b ↔ ∀ p ∈ S,
      MvPolynomial.eval₂ (algebraMap ℚ ℂ)
        (Sum.elim (fun ij => a.val ij.1 ij.2) (fun ij => b.val ij.1 ij.2)) p = 0

/-- Rational normal algebraic subgroup. -/
def NormalIn (P H : Subgroup (GLC n)) : Prop :=
  OverQ H ∧ H ≤ P ∧ ∀ a ∈ P, ∀ b ∈ H, a * b * a⁻¹ ∈ H

/-- Entrywise conjugation. -/
def ConjPair (a b : GLC n) : Prop := ∀ i j, b.val i j = conj (a.val i j)

/-- Real points of a matrix group. -/
def realPts (P : Subgroup (GLC n)) : Set (GLC n) := {a ∈ P | ConjPair a a}

/-- A quotient realization with specified kernel. -/
def QuotientMap (P : Subgroup (GLC n)) (ker : GLC n → Prop) (Q : Subgroup (GLC m))
    (f : GLC n → GLC m) : Prop :=
  OverQ Q ∧ GroupMap P Q f ∧ f '' (P : Set (GLC n)) = Q ∧ ∀ a ∈ P, f a = 1 ↔ ker a

/-- Conjugation by the image of h(i) is a Cartan involution on the adjoint quotient.
The fixed points of the twisted real structure form a compact real form. -/
def Cartan (P W : Subgroup (GLC n)) (h : HMap n) : Prop :=
  let i := Units.mk0 Complex.I Complex.I_ne_zero
  ∃ (m : ℕ) (Q : Subgroup (GLC m)) (f : GLC n → GLC m),
    QuotientMap P (fun a => ∀ b ∈ P, a * b * a⁻¹ * b⁻¹ ∈ W) Q f ∧
    let t := f (h (i, -i))
    t * t = 1 ∧ IsCompact {a ∈ Q | ∃ b ∈ Q, ConjPair a b ∧ t * b * t⁻¹ = a}

/-- The abelian quotient is an almost direct product of split and compact tori.
The kernel is the smallest algebraic normal subgroup containing commutators. -/
def TorusCondition (P : Subgroup (GLC n)) : Prop :=
  ∃ (m : ℕ) (Q S C : Subgroup (GLC m)) (f : GLC n → GLC m),
    QuotientMap P (fun a => ∀ H, NormalIn P H →
      (∀ x ∈ P, ∀ y ∈ P, x * y * x⁻¹ * y⁻¹ ∈ H) → a ∈ H) Q f ∧
    OverQ S ∧ OverQ C ∧ S ≤ Q ∧ C ≤ Q ∧ IsConnected (S : Set (GLC m)) ∧
    IsConnected (C : Set (GLC m)) ∧ IsCompact (realPts C) ∧
    (∃ b : GLC m, (∀ i j, ∃ r : ℚ, b.val i j = (r : ℂ)) ∧
      ∀ a ∈ S, ∀ i j, i ≠ j → (b * a * b⁻¹).val i j = 0) ∧
    {x ∈ S | x ∈ C}.Finite ∧ (∀ x ∈ Q, ∃ s ∈ S, ∃ c ∈ C, x = s * c)

/-- Lie algebra via complex curves at the identity. -/
def tangent (P : Subgroup (GLC n)) : Set (Mat n) :=
  {A | ∃ f : ℂ → GLC n, f 0 = 1 ∧ (∀ z, f z ∈ P) ∧
    ∀ i j, HasDerivAt (fun z => (f z).val i j) (A i j) 0}

/-- Hodge character on the complex torus. -/
def character (p q : ℤ) (s : Tor) : ℂ := (s.1 : ℂ) ^ (-p) * (s.2 : ℂ) ^ (-q)

/-- The filtration of the faithful representation. -/
def flag (h : HMap n) (j : ℤ) : Submodule ℂ (Vec n) :=
  Submodule.span ℂ {v | ∃ p q : ℤ, j ≤ p ∧
    ∀ s, (h s).val.mulVec v = character p q s • v}

/-- Adjoint character space. -/
def adj (P : Subgroup (GLC n)) (h : HMap n) (p q : ℤ) : Set (Mat n) :=
  {A ∈ tangent P | ∀ s, (h s).val * A * ((h s)⁻¹).val = character p q s • A}

/-- Weight filtration on the Lie algebra. -/
def weight (P : Subgroup (GLC n)) (h : HMap n) (k : ℤ) : Submodule ℂ (Mat n) :=
  Submodule.span ℂ {A | ∃ p q : ℤ, p + q ≤ k ∧ A ∈ adj P h p q}

/-- Pink's types and rational weight filtration. Conjugation exchanges the two indices
on each weight quotient, which is the opposed-filtrations condition. -/
def MixedHodge (P W U : Subgroup (GLC n)) (h : HMap n) : Prop :=
  (∀ p q, ∀ A ∈ adj P h p q, A ≠ 0 → -1 ≤ p ∧ -1 ≤ q ∧ p + q ≤ 0) ∧
  (∀ k, (weight P h k : Set (Mat n)) =
    if k < -2 then {0} else if k = -2 then tangent U
    else if k = -1 then tangent W else tangent P) ∧
  ∀ p q, ∀ A ∈ adj P h p q, ∃ B ∈ adj P h q p,
    A.map (fun z => conj z) - B ∈ weight P h (p + q - 1)

/-- Conjugation of a Hodge morphism. -/
def transport (a : GLC n) (h : HMap n) : HMap n := fun s => a * h s * a⁻¹

/-- Orbit for the product of the real group with U(ℂ). -/
def orbit (P U : Subgroup (GLC n)) (h : HMap n) : Set (HMap n) :=
  {x | ∃ a ∈ realPts P, ∃ b ∈ U, x = transport (a * b) h}

/-- Connected mixed Shimura datum in the sense of Pink (2005), Definition 2.1. -/
structure Datum (n : ℕ) where
  /-- Connected rational linear group. -/
  P : Subgroup (GLC n)
  /-- Unipotent radical. -/
  W : Subgroup (GLC n)
  /-- Weight minus two subgroup. -/
  U : Subgroup (GLC n)
  /-- Base Hodge homomorphism. -/
  h : HMap n
  /-- Rationality. -/
  rational : OverQ P
  /-- Analytic and algebraic connectedness agree for complex algebraic groups. -/
  connected : IsConnected (P : Set (GLC n))
  /-- Radical is normal. -/
  normal : NormalIn P W
  /-- Radical is unipotent. -/
  unipotent : ∀ a ∈ W, IsNilpotent (a.val - 1)
  /-- Maximality among normal unipotent groups. -/
  largest : ∀ H, NormalIn P H → (∀ a ∈ H, IsNilpotent (a.val - 1)) → H ≤ W
  /-- Normality of U. -/
  normalU : NormalIn P U
  /-- U is unipotent. -/
  leW : U ≤ W
  /-- h takes values in P. -/
  image : ∀ s, h s ∈ P
  /-- A basis of algebraic torus characters makes h an algebraic homomorphism. -/
  characters : Submodule.span ℂ {v : Vec n | ∃ p q : ℤ, ∀ s,
    (h s).val.mulVec v = character p q s • v} = ⊤
  /-- Reality modulo U. -/
  real_mod : ∀ s, ∃ a : GLC n, ConjPair (h s) a ∧
    a⁻¹ * h (star s.2, star s.1) ∈ U
  /-- Adjoint mixed Hodge structure and weights. -/
  hodge : MixedHodge P W U h
  /-- Adjoint Cartan condition. -/
  cartan : Cartan P W h
  /-- Abelian quotient condition. -/
  torus : TorusCondition P
  /-- No smaller normal rational group contains the Hodge morphism. -/
  minimal : ∀ H, NormalIn P H → (∀ s, h s ∈ H) → P ≤ H

/-- The connected component containing h in the topology of pointwise convergence. -/
def domain (D : Datum n) : Set (HMap n) := connectedComponentIn (orbit D.P D.U D.h) D.h

/-- Principal congruence in the chosen integral lattice, intersected with the stabilizer. -/
def principal (D : Datum n) (N : ℕ) (a : GLC n) : Prop :=
  a ∈ D.P ∧ transport a '' domain D = domain D ∧
    ∀ b ∈ ({a, a⁻¹} : Set (GLC n)), ∀ i j, ∃ k : ℤ,
      b.val i j = (1 : Mat n) i j + (N : ℂ) * (k : ℂ)

/-- Torsion-free congruence level. Such levels are cofinal. -/
structure Level (D : Datum n) where
  /-- Arithmetic subgroup acting on the domain. -/
  Γ : Subgroup (GLC n)
  /-- Level group is contained in P. -/
  subgroup : Γ ≤ D.P
  /-- Rationality. -/
  rational : ∀ a ∈ Γ, ∀ i j, ∃ r : ℚ, a.val i j = (r : ℂ)
  /-- Stabilizes the component. -/
  stable : ∀ a ∈ Γ, transport a '' domain D = domain D
  /-- Contains a principal level with finite index. -/
  congr : ∃ N : ℕ, 0 < N ∧ (∀ a, principal D N a → a ∈ Γ) ∧
    ∃ R : Finset (GLC n), ∀ a ∈ Γ, ∃ b ∈ R, b ∈ Γ ∧ principal D N (b⁻¹ * a)
  /-- No finite stabilizers other than the identity. -/
  free : ∀ a ∈ Γ, ∀ r : ℕ, 0 < r → a ^ r = 1 → a = 1

/-- A holomorphic plot of the domain via the compact dual flag orbit. The group-valued
lift of the flag need only exist locally. -/
def Plot (D : Datum n) {r : ℕ} (U : Set (Vec r)) (x : Vec r → HMap n) : Prop :=
  ContinuousOn x U ∧ MapsTo x U (domain D) ∧ ∀ t ∈ U,
    ∃ (V : Set (Vec r)) (a : Vec r → GLC n), IsOpen V ∧ t ∈ V ∧ V ⊆ U ∧
      (∀ i j, DifferentiableOn ℂ (fun z => (a z).val i j) V) ∧
      ∀ z ∈ V, a z ∈ D.P ∧ ∀ j v, v ∈ flag D.h j ↔ (a z).val.mulVec v ∈ flag (x z) j

/-- A smooth quasiprojective model of a connected quotient. Holomorphicity is checked
on local plots in both directions. The quotient has no ramification at this level. -/
structure Model (D : Datum n) (L : Level D) where
  /-- Number of homogeneous coordinates. -/
  size : ℕ
  /-- Punctured cone. -/
  X : Set (Vec size)
  /-- The underlying quasiprojective variety. -/
  variety : Variety X
  /-- Smoothness of the cone by the Jacobian criterion. -/
  smooth : ∀ x ∈ X, ∃ (U : Set (Vec size)) (r : ℕ) (f : Fin r → MvPolynomial (Fin size) ℂ),
    IsOpen U ∧ x ∈ U ∧ (∀ y ∈ U, y ∈ X ↔ ∀ j, MvPolynomial.eval y (f j) = 0) ∧
    LinearIndependent ℂ (fun j => fderiv ℂ (fun z => MvPolynomial.eval z (f j)) x)
  /-- Homogeneous representatives of the quotient map. -/
  π : HMap n → Vec size
  /-- No extra or missing points. -/
  image : ∀ y, y ∈ X ↔ ∃ x ∈ domain D, Equivalent (π x) y
  /-- Fibers are exactly the level orbits. -/
  fibers : ∀ x ∈ domain D, ∀ y ∈ domain D,
    Equivalent (π x) (π y) ↔ ∃ a ∈ L.Γ, transport a x = y
  /-- Holomorphic descent to the algebraic model. -/
  forward : ∀ (r : ℕ) (U : Set (Vec r)), IsOpen U → ∀ x, Plot D U x →
    ∀ t ∈ U, ∃ (V : Set (Vec r)) (s : Vec r → Vec size), IsOpen V ∧ t ∈ V ∧ V ⊆ U ∧
      DifferentiableOn ℂ s V ∧ ∀ z ∈ V, Equivalent (π (x z)) (s z)
  /-- Local holomorphic lifting from the algebraic model. -/
  backward : ∀ (r : ℕ) (U : Set (Vec r)), IsOpen U → ∀ s : Vec r → Vec size,
    DifferentiableOn ℂ s U → MapsTo s U X → ∀ t ∈ U,
    ∃ (V : Set (Vec r)) (x : Vec r → HMap n), IsOpen V ∧ t ∈ V ∧ V ⊆ U ∧
      Plot D V x ∧ ∀ z ∈ V, Equivalent (π (x z)) (s z)

/-- A family of connected models in all dimensions and at all torsion-free levels. -/
abbrev Models := ∀ (n : ℕ) (D : Datum n) (L : Level D), Model D L

/-- Algebraicity of all maps of connected quotients, specified by closed graphs.
This includes changes of level and rational conjugations. Pink's Remark 9.26
characterizes the algebraic structures by simultaneous functoriality. -/
def Compatible (S : Models) : Prop :=
  ∀ (n m : ℕ) (D : Datum n) (E : Datum m) (L : Level D) (K : Level E)
    (f : GLC n → GLC m), GroupMap D.P E.P f → (∀ a ∈ L.Γ, f a ∈ K.Γ) →
    (∀ x ∈ domain D, f ∘ x ∈ domain E) →
    let A := S n D L
    let B := S m E K
    Cut {u : (Fin A.size ⊕ Fin B.size) → ℂ |
        (u ∘ Sum.inl) ∈ A.X ∧ (u ∘ Sum.inr) ∈ B.X}
      {u | ∃ x ∈ domain D, Equivalent (A.π x) (u ∘ Sum.inl) ∧
        Equivalent (B.π (f ∘ x)) (u ∘ Sum.inr)}

/-- Special subvarieties on a connected component. Rational conjugation of subdata
already includes the components of Hecke translates in this presentation. -/
def ShimuraSpecial {D : Datum n} {L : Level D} (A : Model D L)
    (T : Set (Vec A.size)) : Prop :=
  ∃ E : Datum n, E.P ≤ D.P ∧ domain E ⊆ domain D ∧
    T = {y | ∃ x ∈ domain E, Equivalent (A.π x) y}

end Problem.Unlikely
end

open Problem.Unlikely

namespace Problem

/-- Finiteness for both classes of ambient varieties and every closed irreducible V. -/
abbrev Target : Prop :=
  (∀ (n : ℕ) (A : Semi n), FiniteMaximal A.X (SemiSpecial A)) ∧
  (∀ S : Models, Compatible S → ∀ (n : ℕ) (D : Datum n) (L : Level D),
    FiniteMaximal (S n D L).X (ShimuraSpecial (S n D L)))

end Problem
