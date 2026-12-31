/-
Copyright (c) 2026 FormalizeMathDB contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalizeMathDB contributors
-/
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.KrullTopology
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
import Mathlib.NumberTheory.NumberField.Completion.InfinitePlace
import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.Topology.Algebra.Group.Matrix
import Mathlib.Topology.Algebra.RestrictedProduct.TopologicalSpace

/-!
# Weak global functoriality (MathDB 405775)

[Problem](https://mathdb.com/p/405775). See A. Borel, Automorphic L-functions,
§§2, 6, 9, 10, and A. Borel and H. Jacquet, Automorphic forms and automorphic
representations, Corvallis (1979). We work with faithful matrix realizations
throughout. All choices are quantified, including the pinning and the splitting
coordinates on a maximal torus in a rational Borel.

The Hecke character test uses the normalized spherical principal series. Over a
splitting field the two torus lattices are written in dual bases. The valuation
of a rational torus point at an unramified place is an invariant cocharacter.
Evaluation at the dual torus parameter gives the inducing character. The square
root of the Borel modulus gives the normalization. All choices of integral
matrix models agree away from finitely many places.

For the almost-everywhere problem one can use joint eigenvectors of the spherical
Hecke algebras inside the space of automorphic forms. To pass from a constituent,
fix a finite level, an archimedean compact type and a finite-codimension central
ideal in a lift of a nonzero vector. The resulting space is finite dimensional
by automorphic finiteness. Commuting Hecke operators have the same joint characters
on composition factors as on simultaneous eigenvectors. Conversely take a simple
quotient of the cyclic module of a joint eigenvector. Its generating vector survives
with the prescribed spherical characters. This argument does not impose cuspidality.
-/

noncomputable section
namespace Problem.Automorphic

open NumberField MeasureTheory Matrix
open scoped RestrictedProduct

variable {K : Type} [Field K] [NumberField K] {n : ℕ}

/-- All places of a number field, including real and complex ones. -/
abbrev Place (K : Type) [Field K] [NumberField K] := InfinitePlace K ⊕ FinitePlace K

/-- The completion at a place with its usual absolute value. -/
abbrev Local (v : Place K) :=
  (Sum.elim (fun w : InfinitePlace K => w.val) (fun w : FinitePlace K => w.val) v).Completion

/-- Invertible local matrices. -/
abbrev LocalGL (n : ℕ) (v : Place K) := GeneralLinearGroup (Fin n) (Local v)

/-- The standard integral subgroup at a finite place. At infinity there is no restriction.
The generators already form a subgroup by the ultrametric inequality. -/
def standard (n : ℕ) (v : Place K) : Subgroup (LocalGL n v) :=
  Subgroup.closure {g | ∀ w : FinitePlace K, v = Sum.inr w →
    ∀ i j, ‖g.val i j‖ ≤ 1 ∧ ‖g.inv i j‖ ≤ 1}

/-- The topological restricted product defining GL(n) over the adeles. -/
abbrev Adelic (K : Type) [Field K] [NumberField K] (n : ℕ) :=
  Πʳ v : Place K, [LocalGL n v, standard n v]

open Classical in
/-- Insert a matrix at one place and the identity elsewhere. -/
def atPlace (v : Place K) (g : LocalGL n v) : Adelic K n :=
  RestrictedProduct.mulSingle (standard n) v g

/-- The diagonal copy of GL(n,K). -/
def Rational (g : Adelic K n) : Prop :=
  ∃ a : GeneralLinearGroup (Fin n) K,
    ∀ v i j, (g v).val i j = algebraMap K (Local v) (a.val i j)

end Problem.Automorphic
end

noncomputable section
namespace Problem.Functoriality

open Matrix

variable {K : Type} [Field K] {n d r m e s : ℕ}

/-- Square matrices in a chosen faithful representation. -/
abbrev Mat (n : ℕ) (F : Type) := Matrix (Fin n) (Fin n) F

/-- A character or cocharacter lattice in chosen coordinates. -/
abbrev Lattice (r : ℕ) := Fin r → ℤ

/-- Equations cutting out a closed subvariety of GL. -/
abbrev Equations (n : ℕ) (F : Type) [CommRing F] := Set (MvPolynomial (Fin n × Fin n) F)

/-- Geometric points in a specified field. -/
def points {F L : Type} [Field F] [CommRing L] (P : Equations n F) (i : F →+* L) :
    Set (Mat n L) :=
  {g | IsUnit g ∧ ∀ p ∈ P, MvPolynomial.eval₂ i (fun a : Fin n × Fin n => g a.1 a.2) p = 0}

/-- Matrix subgroup condition. -/
def GroupSet (S : Set (Mat n ℂ)) : Prop :=
  1 ∈ S ∧ (∀ x ∈ S, IsUnit x ∧ x⁻¹ ∈ S) ∧ ∀ x ∈ S, ∀ y ∈ S, x * y ∈ S

/-- A common flag is preserved by all the matrices. -/
def Triangular (S : Set (Mat n ℂ)) : Prop :=
  ∃ P : Mat n ℂ, IsUnit P ∧ ∀ x ∈ S, ∀ i j : Fin n, j < i → (P⁻¹ * x * P) i j = 0

/-- Character evaluation in multiplicative coordinates. -/
def mon {F : Type} [Field F] (a : Lattice r) (t : Fin r → F) : F :=
  ∏ i, t i ^ a i

/-- The torus is given in an eigenbasis by the weights of the defining representation. -/
structure Torus (n r : ℕ) (F : Type) where
  /-- Columns are eigenvectors over the splitting field. -/
  basis : Mat n F
  /-- Weight of each eigenline. -/
  weight : Fin n → Lattice r

/-- Evaluate the split torus over an extension. -/
def tor {F L : Type} [Field F] [Field L] (T : Torus n r F) (i : F →+* L)
    (t : Fin r → L) : Mat n L :=
  let P := T.basis.map i
  P * diagonal (fun j => mon (T.weight j) t) * P⁻¹

/-- Complex group, Borel, and torus in simultaneous coordinates. -/
structure Flag (n r : ℕ) where
  /-- Ambient group. -/
  G : Set (Mat n ℂ)
  /-- Borel subgroup. -/
  B : Set (Mat n ℂ)
  /-- Split coordinates. -/
  T : Torus n r ℂ

/-- Nonzero coordinates of the split torus. -/
def UnitsTuple {F : Type} [Field F] (t : Fin r → F) : Prop := ∀ i, t i ≠ 0

/-- Connected reductive group with a maximal connected triangularizable subgroup
and a self-centralizing torus in it. A normal unipotent subgroup has unipotent
Zariski closure in characteristic zero. -/
def ValidFlag (A : Flag n r) : Prop :=
  GroupSet A.G ∧ IsConnected A.G ∧
  (∀ U : Set (Mat n ℂ), U ⊆ A.G → GroupSet U →
    (∀ g ∈ A.G, ∀ u ∈ U, g * u * g⁻¹ ∈ U) →
    (∀ u ∈ U, IsNilpotent (u - 1)) → ∀ u ∈ U, u = 1) ∧
  GroupSet A.B ∧ A.B ⊆ A.G ∧ IsConnected A.B ∧ Triangular A.B ∧
  (∀ C, GroupSet C → A.B ⊆ C → C ⊆ A.G → IsConnected C → Triangular C → C = A.B) ∧
  IsUnit A.T.basis ∧
  (∀ t, UnitsTuple t → tor A.T (RingHom.id ℂ) t ∈ A.B) ∧
  Set.InjOn (tor A.T (RingHom.id ℂ)) {t | UnitsTuple t} ∧
  ∀ g ∈ A.G, (∀ t, UnitsTuple t → Commute g (tor A.T (RingHom.id ℂ) t)) →
    ∃ t, UnitsTuple t ∧ g = tor A.T (RingHom.id ℂ) t

/-- The exponential polynomial of a nilpotent matrix. -/
def expNil (X : Mat n ℂ) (a : ℂ) : Mat n ℂ :=
  ∑ j ∈ Finset.range n, (a ^ j / (j.factorial : ℂ)) • X ^ j

/-- A root vector is a nonzero weight vector whose exponential lies in the group. -/
def RootVector (A : Flag n r) (α : Lattice r) (X : Mat n ℂ) : Prop :=
  α ≠ 0 ∧ X ≠ 0 ∧ IsNilpotent X ∧ (∀ a, expNil X a ∈ A.G) ∧
    ∀ t, UnitsTuple t →
      let u := tor A.T (RingHom.id ℂ) t
      u * X * u⁻¹ = mon α t • X

/-- Positive roots use the chosen Borel. -/
def Positive (A : Flag n r) (α : Lattice r) : Prop :=
  ∃ X, RootVector A α X ∧ ∀ a, expNil X a ∈ A.B

/-- The indecomposable positive roots. -/
def Simple (A : Flag n r) (α : Lattice r) : Prop :=
  Positive A α ∧ ¬ ∃ β γ, Positive A β ∧ Positive A γ ∧ α = β + γ

/-- The coroot derivative is the bracket of opposite root vectors, normalized
by pairing to two. -/
def Pairing (A : Flag n r) (α β : Lattice r) : Prop :=
  (∑ i, α i * β i) = 2 ∧
    ∃ X Y, RootVector A α X ∧ RootVector A (-α) Y ∧
      X * Y - Y * X = A.T.basis *
        diagonal (fun j => ((∑ i, A.T.weight j i * β i : ℤ) : ℂ)) * A.T.basis⁻¹

/-- Regularity on a closed subgroup of GL, allowing inverse determinant. -/
def Regular (S : Set (Mat n ℂ)) (h : Mat n ℂ → Mat d ℂ) : Prop :=
  ∀ i j, ∃ p : MvPolynomial (Option (Fin n × Fin n)) ℂ, ∀ g ∈ S,
    h g i j = MvPolynomial.eval (fun a => match a with
      | none => g.det⁻¹
      | some b => g b.1 b.2) p

/-- Absolute Galois group with the Krull topology. -/
abbrev Gamma (K : Type) [Field K] := AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K

/-- A rational group with Borel and maximal torus, its complex dual and pinned action. -/
structure Datum (K : Type) [Field K] (n d r : ℕ) where
  /-- Equations for the rational group. -/
  G : Equations n K
  /-- Equations for a rational Borel. -/
  B : Equations n K
  /-- Torus split over the algebraic closure. -/
  T : Torus n r (AlgebraicClosure K)
  /-- Complex dual. -/
  dual : Flag d r
  /-- Galois action on the dual. -/
  act : Gamma K → Mat d ℂ → Mat d ℂ

/-- Complex realization of the rational group with its flag. -/
def realize (A : Datum K n d r) (ι : AlgebraicClosure K →+* ℂ) : Flag n r :=
  let j := ι.comp (algebraMap K (AlgebraicClosure K))
  ⟨points A.G j, points A.B j, ⟨A.T.basis.map ι, A.T.weight⟩⟩

/-- Transport of a cocharacter by the field action. -/
def Transports (A : Datum K n d r) (σ : Gamma K) (a b : Lattice r) : Prop :=
  ∀ z : AlgebraicClosure K, z ≠ 0 →
    (tor A.T (RingHom.id _) (fun i => z ^ a i)).map σ.toRingHom =
      tor A.T (RingHom.id _) (fun i => (σ z) ^ b i)

/-- An action preserving a pinning and inducing the dual action on torus lattices. -/
def Pinned (A : Datum K n d r) : Prop :=
  let S := A.dual.G
  let t := tor A.dual.T (RingHom.id ℂ)
  (∀ x ∈ S, A.act 1 x = x ∧ Continuous (fun σ => A.act σ x)) ∧
  (∀ σ, Regular S (A.act σ) ∧ ∀ x ∈ S, A.act σ x ∈ S ∧
    (∀ y ∈ S, A.act σ (x * y) = A.act σ x * A.act σ y) ∧
    ∀ τ, A.act (τ * σ) x = A.act τ (A.act σ x)) ∧
  (∀ σ a, ∃ b, Transports A σ a b ∧ ∀ u, UnitsTuple u →
    ∃ v, UnitsTuple v ∧ A.act σ (t u) = t v ∧ mon b v = mon a u) ∧
  ∃ X : Lattice r → Mat d ℂ, ∀ α, Simple A.dual α →
    RootVector A.dual α (X α) ∧ ∀ σ, ∃ β, Simple A.dual β ∧
      ∀ z, A.act σ (expNil (X α) z) = expNil (X β) z

/-- Quasi-split connected reductive group with its based dual root datum.
Exchanging roots with coroots also exchanges the two positive systems. -/
def Valid (A : Datum K n d r) (ι : AlgebraicClosure K →+* ℂ) : Prop :=
  let C := realize A ι
  ValidFlag C ∧ ValidFlag A.dual ∧
    (∃ P Q : Equations d ℂ, A.dual.G = points P (RingHom.id ℂ) ∧
      A.dual.B = points Q (RingHom.id ℂ)) ∧
    (∀ α β, (Pairing C α β ↔ Pairing A.dual β α) ∧
      (Pairing C α β → (Positive C α ↔ Positive A.dual β))) ∧ Pinned A

/-- An L-homomorphism is determined by its algebraic restriction and its
continuous cocycle on the Galois group. -/
def LMap (H : Datum K n d r) (G : Datum K m e s) (h : Mat d ℂ → Mat e ℂ)
    (b : Gamma K → Mat e ℂ) : Prop :=
  Regular H.dual.G h ∧ Continuous b ∧
  (∀ x ∈ H.dual.G, h x ∈ G.dual.G ∧ ∀ y ∈ H.dual.G, h (x * y) = h x * h y) ∧
  ∀ σ, b σ ∈ G.dual.G ∧ (∀ τ, b (σ * τ) = b σ * G.act σ (b τ)) ∧
    ∀ x ∈ H.dual.G, h (H.act σ x) * b σ = b σ * G.act σ (h x)

end Problem.Functoriality
end

noncomputable section
open NumberField Matrix Problem.Automorphic Problem.Functoriality
open scoped Classical ContDiff
namespace Problem.Functoriality

variable {K : Type} [Field K] [NumberField K] {n d r m e s : ℕ}

/-! ## Automorphic forms in the adelic matrix model -/

/-- The adelic points. The generators form a closed subgroup for valid data. -/
def adelic (A : Datum K n d r) : Subgroup (Adelic K n) :=
  Subgroup.closure {g | ∀ v, (g v).val ∈ points A.G (algebraMap K (Local v))}

/-- A one-parameter subgroup, automatically supported at infinity. -/
abbrev Flow (A : Datum K n d r) :=
  {c : ℝ → adelic A // Continuous c ∧ c 0 = 1 ∧ ∀ x y, c (x + y) = c x * c y}

/-- Right differentiation along real one-parameter subgroups. -/
def diff {A : Datum K n d r} (c : Flow A) (f : adelic A → ℂ) (x : adelic A) : ℂ :=
  deriv (fun t => f (x * c.val t)) 0

/-- Smoothness on products of one-parameter subgroups. Choosing a Lie algebra
basis gives local coordinates of the second kind. -/
def Smooth {A : Datum K n d r} (f : adelic A → ℂ) : Prop :=
  ∀ (k : ℕ) (c : Fin k → Flow A) (x : adelic A),
    ContDiffAt ℝ ∞ (fun t : Fin k → ℝ =>
      f (x * ((List.ofFn fun i => (c i).val (t i)).prod))) 0

/-- Elements of the complex enveloping algebra acting in the right regular model. -/
def Differential (A : Datum K n d r)
    (D : (adelic A → ℂ) → adelic A → ℂ) : Prop :=
  ∃ (m : ℕ) (a : Fin m → ℂ) (c : Fin m → List (Flow A)), ∀ f x,
    D f x = ∑ i, a i * ((c i).foldr (fun t g => diff t g) f) x

/-- An infinitesimal character. Testing commutation on all smooth functions
on the group detects the center faithfully. -/
def CentralEigen {A : Datum K n d r} (f : adelic A → ℂ) : Prop :=
  ∀ D, Differential A D →
    (∀ c : Flow A, ∀ g, Smooth g → diff c (D g) = D (diff c g)) →
    ∃ z : ℂ, D f = z • f

/-- Adelic matrix height, including the inverse. The supremum over finite sets
just omits factors equal to one. -/
def height (x : Adelic K n) : ℝ :=
  ⨆ S : Finset (Place K), ∏ v ∈ S, ⨆ i : Fin n, ⨆ j : Fin n,
    max 1 (max ‖(x v).val i j‖ ‖(x v).inv i j‖)

/-- An archimedean compact subgroup. -/
def ArchCompact {A : Datum K n d r} (C : Subgroup (adelic A)) : Prop :=
  IsCompact (C : Set (adelic A)) ∧
    ∀ g ∈ C, ∀ w : FinitePlace K, g.val (Sum.inr w) = 1

/-- K-finiteness for some maximal compact at infinity. -/
def CompactFinite {A : Datum K n d r} (f : adelic A → ℂ) : Prop :=
  ∃ C : Subgroup (adelic A), ArchCompact C ∧
    (∀ D, ArchCompact D → C ≤ D → D = C) ∧
    Module.Finite ℂ (Submodule.span ℂ {g | ∃ k ∈ C, g = fun x => f (x * k)})

/-- Automorphic forms with an infinitesimal character. The spherical eigenvector
test below allows restricting to a central eigenspace. -/
def Form {A : Datum K n d r} (f : adelic A → ℂ) : Prop :=
  f ≠ 0 ∧ Continuous f ∧ Smooth f ∧ CompactFinite f ∧ CentralEigen f ∧
  (∀ g : adelic A, Rational g.val → ∀ x, f (g * x) = f x) ∧
  (∃ U : Set (adelic A), IsOpen U ∧ 1 ∈ U ∧ ∀ g ∈ U,
    (∀ w : InfinitePlace K, g.val (Sum.inl w) = 1) → ∀ x, f (x * g) = f x) ∧
  ∃ (C : ℝ) (k : ℕ), 0 < C ∧ ∀ x : adelic A, ‖f x‖ ≤ C * height x.val ^ k

/-! ## Local spherical characters -/

/-- Local group condition for a matrix at a finite place. -/
def InGroup (A : Datum K n d r) (w : FinitePlace K)
    (g : LocalGL n (Sum.inr w)) : Prop :=
  g.val ∈ points A.G (algebraMap K (Local (Sum.inr w)))

/-- Translate a form at one place, extended by zero outside the subgroup. -/
def shift {A : Datum K n d r} (f : adelic A → ℂ) (w : FinitePlace K)
    (g : LocalGL n (Sum.inr w)) (x : adelic A) : ℂ :=
  if h : atPlace (Sum.inr w) g ∈ adelic A then f (x * ⟨_, h⟩) else 0

/-- Representatives of the right cosets gᵢ U in U a U for the integral subgroup U. -/
def Cosets (A : Datum K n d r) (w : FinitePlace K) (a : LocalGL n (Sum.inr w))
    {k : ℕ} (g : Fin k → LocalGL n (Sum.inr w)) : Prop :=
  let U := fun x => InGroup A w x ∧ x ∈ standard n (Sum.inr w)
  (∀ i, InGroup A w (g i)) ∧
  (∀ i j, U ((g i)⁻¹ * g j) → i = j) ∧
    ∀ y, (∃ u v, U u ∧ U v ∧ y = u * a * v) ↔ ∃ i, U ((g i)⁻¹ * y)

/-- A spherical joint eigenvector at a finite place. An arbitrary sum of
automorphic forms need not satisfy this, even for a split torus. -/
def SphericalEigen {A : Datum K n d r} (f : adelic A → ℂ) (w : FinitePlace K) : Prop :=
  (∀ g, InGroup A w g → g ∈ standard n (Sum.inr w) → shift f w g = f) ∧
    ∀ a, InGroup A w a →
      ∃ (k : ℕ) (g : Fin k → LocalGL n (Sum.inr w)) (c : ℂ),
        Cosets A w a g ∧ ∀ x, (∑ l, shift f w (g l) x) = c * f x

/-- Residue cardinality in the standard normalization of the finite place. -/
def NormSize (w : FinitePlace K) (q : ℕ) : Prop :=
  1 < q ∧ ∃ a : K, w a * (q : ℝ) = 1 ∧ ∀ x : K, w x < 1 → w x ≤ w a

/-- Arithmetic Frobenius for a fixed extension of the valuation. -/
def Frobenius {L : Type} [NormedField L] (j : AlgebraicClosure K →+* L)
    (q : ℕ) (σ : Gamma K) : Prop :=
  ∀ x, ‖j (σ x)‖ = ‖j x‖ ∧ (‖j x‖ ≤ 1 → ‖j (σ x) - (j x) ^ q‖ < 1)

/-- Value of the normalized unramified spherical vector on a local group
element written as torus times unipotent times integral. -/
def SphericalValue (A : Datum K n d r) (ι : AlgebraicClosure K →+* ℂ)
    (w : FinitePlace K) (q : ℕ) {L : Type} [NormedField L]
    (i : Local (Sum.inr w) →+* L) (j : AlgebraicClosure K →+* L)
    (s : Fin r → ℂ) (g : LocalGL n (Sum.inr w)) (c : ℂ) : Prop :=
  ∃ (t u k : LocalGL n (Sum.inr w)) (z : Fin r → L) (a : Lattice r)
    (R : Finset (Lattice r)), g = t * u * k ∧ InGroup A w t ∧
    UnitsTuple z ∧ t.val.map i = tor A.T j z ∧
    (∀ l, ‖z l‖ = (q : ℝ) ^ (-a l)) ∧
    u.val ∈ points A.B (algebraMap K (Local (Sum.inr w))) ∧ IsNilpotent (u.val - 1) ∧
    InGroup A w k ∧ k ∈ standard n (Sum.inr w) ∧
    (∀ α, α ∈ R ↔ Positive (realize A ι) α) ∧
    c = (Real.sqrt (∏ α ∈ R, ‖mon α z‖) : ℂ) * mon a s

/-- Satake parameter represented in the dual torus. The eigenvalue on each
double coset is the sum of the normalized spherical vector on its right cosets. -/
def Satake {A : Datum K n d r} (ι : AlgebraicClosure K →+* ℂ)
    (f : adelic A → ℂ) (w : FinitePlace K) (q : ℕ) {L : Type} [NormedField L]
    (i : Local (Sum.inr w) →+* L) (j : AlgebraicClosure K →+* L)
    (s : Fin r → ℂ) : Prop :=
  UnitsTuple s ∧
  (∀ g, InGroup A w g → g ∈ standard n (Sum.inr w) → shift f w g = f) ∧
  ∀ a, InGroup A w a →
    ∃ (k : ℕ) (g : Fin k → LocalGL n (Sum.inr w)) (c : Fin k → ℂ),
      Cosets A w a g ∧ (∀ l, SphericalValue A ι w q i j s (g l) (c l)) ∧
      ∀ x, (∑ l, shift f w (g l) x) = (∑ l, c l) * f x

/-- Matching conjugacy classes over a common Frobenius element. -/
def Transfer {H : Datum K n d r} {G : Datum K m e s}
    (ι : AlgebraicClosure K →+* ℂ) (h : Mat d ℂ → Mat e ℂ)
    (b : Gamma K → Mat e ℂ) (f : adelic H → ℂ) (g : adelic G → ℂ)
    (w : FinitePlace K) : Prop :=
  ∃ (q : ℕ) (_ : NormSize w q) (L : Type) (inst : NormedField L),
    letI := inst
    ∃ (i : Local (Sum.inr w) →+* L) (j : AlgebraicClosure K →+* L),
      (∀ x, ‖i x‖ = ‖x‖) ∧
      (∀ x : K, i (algebraMap K _ x) = j (algebraMap K _ x)) ∧
      ∃ (σ : Gamma K) (u : Fin r → ℂ) (v : Fin s → ℂ) (y : Mat e ℂ),
        Frobenius j q σ ∧ Satake ι f w q i j u ∧ Satake ι g w q i j v ∧ y ∈ G.dual.G ∧
          h (tor H.dual.T (RingHom.id ℂ) u) * b σ * G.act σ y =
            y * tor G.dual.T (RingHom.id ℂ) v

end Problem.Functoriality

open Problem.Functoriality
namespace Problem

/-- Weak global Langlands functoriality for all quasi-split connected reductive
groups over number fields and continuous L-homomorphisms. -/
abbrev Target : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (ι : AlgebraicClosure K →+* ℂ)
    (n d r m e s : ℕ) (H : Datum K n d r) (G : Datum K m e s),
    0 < n → 0 < d → 0 < m → 0 < e → Valid H ι → Valid G ι →
    ∀ (h : Mat d ℂ → Mat e ℂ) (b : Gamma K → Mat e ℂ), LMap H G h b →
    ∀ f : adelic H → ℂ, Form f → (∀ᶠ w in Filter.cofinite, SphericalEigen f w) →
      ∃ g : adelic G → ℂ, Form g ∧ ∀ᶠ w in Filter.cofinite, Transfer ι h b f g w

end Problem
