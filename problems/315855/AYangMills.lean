/-
Released under Apache 2.0, see LICENSE. Adapted by FormalizeMathDB contributors.

Wilson Yang–Mills source distribution
Project license: Apache License, Version 2.0 (see LICENSE).

The public gauge, Wightman and OPE interfaces and portions of the proof adapters
in PublicTheory.lean, ChallengeSpec.lean, PublicView.lean, WilsonBridge.lean and
HierarchyBridge.lean adapt earlier challenge and solution sources at revision
eea94292e31734d46498be7836d7e8fa50ca8cd2. Changes include the explicit
Wilson limit, geometric Poincaré action, shared spectator hierarchy and the
projection of the detailed construction.

Source: https://github.com/yang-mills-group/OpenAI-YM-20261028/tree/3456e5e75cf8d4cd558955a5c7638fba2d68f464
Modified here: port the PublicTheory definitions, use a connected group, and add the
spectral condition, local observables, stress tensor, and perturbative matching below.
-/
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Operator.LinearIsometry
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Int.Interval
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Algebra.Star.Unitary

/-!
# Yang–Mills existence and mass gap (MathDB 315855)

[Problem](https://mathdb.com/p/315855). A. Jaffe and E. Witten,
[Quantum Yang–Mills theory](https://www.claymath.org/wp-content/uploads/2022/06/yangmills.pdf),
§4 and footnote 1. We use the Wightman option. Time is the final coordinate.

We quantify over closed connected unitary matrix groups with nonabelian simple
Lie algebra. The representation fixes the coupling normalization. The gap is for
the full time generator, with a positive excitation required. Smeared charges of
the conserved stress tensor implement translations in local commutators.

We make §4 precise on separated Euclidean configurations. Use filtered families of
renormalized fields, represented modulo free separated-point relations. Normalize
the coupling by the connected stress-trace two-point function and use the universal
two-loop running law. Compare correlation functions and the full output of each
truncated operator product expansion (OPE) at all finite perturbative orders.
The reference expands Wilson expectations before removing the box and lattice.
These prescriptions are choices. Equivalence to all renormalization schemes and
contact terms at coincident points are outside this statement.
-/

noncomputable section
namespace Problem.SpectralGap

open Filter Topology

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]

/-- Strong continuity and the one-parameter group laws, in the convention U(t) = exp(itH). -/
def IsTimeEvolution (U : ℝ → H ≃ₗᵢ[ℂ] H) : Prop :=
  (∀ v, U 0 v = v) ∧ (∀ s t v, U (s + t) v = U s (U t v)) ∧
    ∀ v, Continuous (fun t => U t v)

/-- The graph of the generator, with the factor i removed. Only vectors in its
domain admit a value. -/
def GeneratorGraph (U : ℝ → H ≃ₗᵢ[ℂ] H) (v w : H) : Prop :=
  Tendsto (fun t : ℝ => (t : ℂ)⁻¹ • (U t v - v)) (𝓝[≠] 0) (𝓝 (Complex.I • w))

/-- For a strongly continuous unitary group on a Hilbert space, Stone's theorem
and the Weyl criterion identify this set with the full Hamiltonian spectrum. -/
def energySpectrum (U : ℝ → H ≃ₗᵢ[ℂ] H) : Set ℝ :=
  {a | ∀ ε : ℝ, 0 < ε → ∃ v w, GeneratorGraph U v w ∧ ‖v‖ = 1 ∧
    ‖w - (a : ℂ) • v‖ < ε}

/-- Positive energies are bounded away from zero and at least one exists. The latter
condition bounds the supremum of admissible gaps by a finite real number. -/
def HasFiniteGap (S : Set ℝ) : Prop :=
  (∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ S, 0 < x → δ ≤ x) ∧ ∃ x ∈ S, 0 < x

end Problem.SpectralGap
end

/-! Public gauge and Wightman definitions adapted from an earlier challenge,
commit eea94292e31734d46498be7836d7e8fa50ca8cd2. The symmetry
coordinates cover every proper orthochronous Lorentz transformation and
translation. Their affine action fixes the transformation of test functions. -/

noncomputable section

namespace Problem.YangMills

open MeasureTheory Set Function
open scoped Topology InnerProductSpace Matrix.Norms.Frobenius

/-! ## Compact simple matrix gauge groups -/

/-- The fixed faithful unitary representation used to describe a gauge
group. -/
abbrev UnitaryRepresentation (n : ℕ) := Matrix.unitaryGroup (Fin (n + 1)) ℂ

/-- A compact matrix gauge group together with its one-parameter Lie
algebra.  The last field prevents the Lie algebra from being arbitrary: it
consists exactly of the matrices whose exponentials stay in the group. -/
structure GaugeGroup where
  n : ℕ
  image : Subgroup (UnitaryRepresentation n)
  imageClosed : IsClosed (image : Set (UnitaryRepresentation n))
  lieAlgebra : Submodule ℝ (Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)
  generates : ∀ X,
    X ∈ lieAlgebra ↔
      ∀ t : ℝ, NormedSpace.exp (t • X) ∈
        Set.range (fun u : image ↦ (u.1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ))

namespace GaugeGroup

/-- Real simplicity of the Lie algebra, including the nonabelian
condition. -/
def IsSimple (gauge : GaugeGroup) : Prop :=
  (∃ X ∈ gauge.lieAlgebra, ∃ Y ∈ gauge.lieAlgebra,
    X * Y - Y * X ≠ 0) ∧
  ∀ ideal : Submodule ℝ (Matrix (Fin (gauge.n + 1)) (Fin (gauge.n + 1)) ℂ),
    ideal ≤ gauge.lieAlgebra →
    (∀ X ∈ gauge.lieAlgebra, ∀ Y ∈ ideal, X * Y - Y * X ∈ ideal) →
    ideal = ⊥ ∨ ideal = gauge.lieAlgebra

end GaugeGroup

/-! ## Spacetime and test functions -/

/-- Four spacetime coordinate indices. -/
abbrev Axis := Fin 4
/-- Three spatial coordinate indices. -/
abbrev SpaceAxis := Fin 3
/-- Index of the time coordinate. -/
abbrev timeAxis : Axis := Fin.last 3
/-- Events with the ordinary vector-space topology. -/
abbrev Spacetime := EuclideanSpace ℝ Axis
/-- Spatial slice. -/
abbrev Space := EuclideanSpace ℝ SpaceAxis

/-- Time coordinate of an event. -/
def time (x : Spacetime) : ℝ := x timeAxis

/-- Projection onto the spatial slice. -/
def spatial (x : Spacetime) : Space :=
  WithLp.toLp 2 fun i ↦ x i.castSucc

/-- The closed forward light cone in the convention where time is the final
coordinate. -/
def forwardCone : Set Spacetime := {x | ‖spatial x‖ ≤ time x}

/-- Lorentzian square in the time-positive convention. -/
def minkowskiSquare (x : Spacetime) : ℝ := time x ^ 2 - ‖spatial x‖ ^ 2

/-- Spacelike displacement vectors. -/
def spacelike : Set Spacetime := {x | minkowskiSquare x < 0}

/-- Complex Schwartz test functions. -/
abbrev TestFunction := SchwartzMap Spacetime ℂ

/-- Pointwise complex conjugation of a Schwartz test function. -/
def conjugateTest : TestFunction →L[ℝ] TestFunction :=
  SchwartzMap.postcompCLM (Complex.conjCLE : ℂ →L[ℝ] ℂ)

/-! ## Basic quantum-field structures -/

/-- Operator-valued tempered fields on one common invariant domain. -/
structure FieldSystem (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (Labels : Type) [AddCommGroup Labels] [Module ℂ Labels] where
  domain : Submodule ℂ H
  vacuum : domain
  field : Labels →ₗ[ℂ]
    TestFunction →ₗ[ℂ] (domain →ₗ[ℂ] domain)

namespace FieldSystem

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {Labels : Type} [AddCommGroup Labels] [Module ℂ Labels]

/-- Apply the smeared letters in a word to the vacuum, last letter first. -/
def vector (fields : FieldSystem H Labels) :
    List (Labels × TestFunction) → fields.domain
  | [] => fields.vacuum
  | letter :: word => fields.field letter.1 letter.2 (fields.vector word)

/-- The vacuum expectation of an ordered product of smeared fields. -/
def vacuumExpectation (fields : FieldSystem H Labels) {n : ℕ}
    (labels : Fin n → Labels) (tests : Fin n → TestFunction) : ℂ :=
  inner ℂ fields.vacuum.1
    (fields.vector (List.ofFn fun i ↦ (labels i, tests i))).1

/-- W1's common-domain, temperedness, and cyclic-vacuum requirements. -/
structure DomainAxioms (fields : FieldSystem H Labels) : Prop where
  normalizedVacuum : ‖fields.vacuum.1‖ = 1
  denseDomain : Dense (fields.domain : Set H)
  cyclicVacuum : fields.domain =
    Submodule.span ℂ (Set.range fun word ↦ (fields.vector word).1)
  tempered (label : Labels) (state : fields.domain) :
    Continuous fun test ↦ (fields.field label test state).1

/-- The smeared adjoint identity on the common domain. -/
def AdjointAxiom (fields : FieldSystem H Labels)
    (adjointLabel : Labels →ₛₗ[starRingEnd ℂ] Labels) : Prop :=
  ∀ label test (left right : fields.domain),
    inner ℂ (fields.field label test left).1 right.1 =
      inner ℂ left.1
        (fields.field (adjointLabel label) (conjugateTest test) right).1

/-- Two test functions are causally disjoint when every difference of
points in their supports is spacelike. -/
def SpacelikeSeparated (left right : TestFunction) : Prop :=
  ∀ x ∈ tsupport left, ∀ y ∈ tsupport right, x - y ∈ spacelike

/-- W3's local commutativity condition. -/
def LocalCommutativity (fields : FieldSystem H Labels) : Prop :=
  ∀ leftLabel rightLabel leftTest rightTest,
    SpacelikeSeparated leftTest rightTest →
    ∀ state : fields.domain,
      fields.field leftLabel leftTest
          (fields.field rightLabel rightTest state) =
        fields.field rightLabel rightTest
          (fields.field leftLabel leftTest state)

/-- Each nonzero label has a nonzero smeared field operator. -/
def Faithful (fields : FieldSystem H Labels) : Prop :=
  ∀ label : Labels, label ≠ 0 →
    ∃ test : TestFunction, fields.field label test ≠ 0

end FieldSystem

/-! ## Translations, spectrum, and Poincaré covariance -/

/-- A strongly continuous unitary representation of spacetime
translations. -/
structure TranslationAction (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] where
  operator : Spacetime → (H →L[ℂ] H)
  identity : operator 0 = ContinuousLinearMap.id ℂ _
  add (x y : Spacetime) :
    (operator x).comp (operator y) = operator (x + y)
  unitary (x : Spacetime) (state : H) :
    ‖operator x state‖ = ‖state‖
  stronglyContinuous (state : H) :
    Continuous fun x ↦ operator x state

/-- A projection-valued joint energy–momentum measure. -/
structure EnergyMomentumMeasure (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] where
  projection : Set Spacetime → (H →L[ℂ] H)
  empty : projection ∅ = 0
  univ : projection Set.univ = ContinuousLinearMap.id ℂ _
  intersection {left right : Set Spacetime} :
    MeasurableSet left → MeasurableSet right →
      (projection left).comp (projection right) = projection (left ∩ right)
  selfAdjoint {region : Set Spacetime} :
    MeasurableSet region →
      (projection region).adjoint = projection region
  countablyAdditive (regions : ℕ → Set Spacetime)
      (measurable : ∀ i, MeasurableSet (regions i))
      (disjoint : Pairwise (Disjoint on regions)) (state : H) :
    HasSum (fun i ↦ projection (regions i) state)
      (projection (⋃ i, regions i) state)
  diagonal : H → Measure Spacetime
  finite (state : H) : IsFiniteMeasure (diagonal state)
  diagonalIdentity {region : Set Spacetime} (measurable : MeasurableSet region)
      (state : H) :
    ↑((diagonal state).real region) =
      inner ℂ state (projection region state)

/-- Proper, time-orientation-preserving linear transformations of Minkowski space. -/
abbrev ProperLorentz := {g : (Spacetime →L[ℝ] Spacetime)ˣ //
  LinearMap.det g.val.toLinearMap = 1 ∧
  (∀ x, minkowskiSquare (g.val x) = minkowskiSquare x) ∧
  (∀ x, g.val x ∈ forwardCone ↔ x ∈ forwardCone)}

/-- Standard coordinates on the full proper orthochronous Poincaré group. -/
abbrev PoincareCoordinates := ProperLorentz × Spacetime

/-- An action in any homeomorphic coordinate system, with its group law and
pullback of tests fixed by the ordinary affine action on spacetime. -/
structure PoincareAction (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (Labels : Type) [AddCommGroup Labels] [Module ℂ Labels] where
  Symmetry : Type
  [one : One Symmetry]
  [mul : Mul Symmetry]
  [topology : TopologicalSpace Symmetry]
  onStates : Symmetry → (H →L[ℂ] H)
  onLabels : Symmetry → Labels ≃ₗ[ℂ] Labels
  onTests : Symmetry → TestFunction → TestFunction
  pureTranslation : Spacetime → Symmetry
  identity : onStates 1 = ContinuousLinearMap.id ℂ _
  composition (g h : Symmetry) :
    onStates (g * h) = (onStates g).comp (onStates h)
  unitary (g : Symmetry) (state : H) :
    ‖onStates g state‖ = ‖state‖
  stronglyContinuous (state : H) :
    Continuous fun g ↦ onStates g state
  coordinates : Symmetry ≃ₜ PoincareCoordinates
  identityCoordinates : (coordinates 1).1.val = 1 ∧ (coordinates 1).2 = 0
  productCoordinates (g h : Symmetry) :
    (coordinates (g * h)).1.val = (coordinates g).1.val * (coordinates h).1.val ∧
    (coordinates (g * h)).2 = (coordinates g).1.val.val (coordinates h).2 + (coordinates g).2
  translationCoordinates (x : Spacetime) :
    (coordinates (pureTranslation x)).1.val = 1 ∧ (coordinates (pureTranslation x)).2 = x
  pullback (g : Symmetry) (f : TestFunction) (x : Spacetime) :
    onTests g f x = f (((coordinates g).1.val⁻¹).val (x - (coordinates g).2))
  translationZero : pureTranslation 0 = 1
  translationAdd (x y : Spacetime) :
    pureTranslation (x + y) = pureTranslation x * pureTranslation y

/-! ## Wightman axioms W0–W3 -/

/-- The observable data of a relativistic quantum field theory. -/
structure WightmanTheory (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (Labels : Type) [AddCommGroup Labels] [Module ℂ Labels] where
  fields : FieldSystem H Labels
  adjointLabel : Labels →ₛₗ[starRingEnd ℂ] Labels
  translations : TranslationAction H
  energyMomentum : EnergyMomentumMeasure H
  poincare : PoincareAction H Labels
  translationCompatibility (x : Spacetime) :
    poincare.onStates (poincare.pureTranslation x) = translations.operator x

namespace WightmanTheory

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {Labels : Type} [AddCommGroup Labels] [Module ℂ Labels]

/-- W0: Hilbert-space covariance, the spectrum condition, and uniqueness of
the invariant vacuum. -/
structure W0 (theory : WightmanTheory H Labels) : Prop where
  spectralRepresentation : ∀ state : H, ∀ momentum : Spacetime,
    charFun (theory.energyMomentum.diagonal state) momentum =
      inner ℂ state (theory.translations.operator momentum state)
  positiveEnergy :
    theory.energyMomentum.projection forwardConeᶜ = 0
  uniqueVacuum (state : H) :
    (∀ x, theory.translations.operator x state = state) →
      ∃ scalar : ℂ, scalar • theory.fields.vacuum.1 = state

/-- W1: fields are tempered operator-valued distributions on a common dense
invariant domain, with the vacuum cyclic. -/
structure W1 (theory : WightmanTheory H Labels) : Prop where
  domain : theory.fields.DomainAxioms
  adjoint : theory.fields.AdjointAxiom theory.adjointLabel

/-- W2: Poincaré covariance of the fields and their common domain. -/
structure W2 (theory : WightmanTheory H Labels) : Prop where
  labelIdentity (label : Labels) :
    theory.poincare.onLabels theory.poincare.one.one label = label
  labelComposition (g h : theory.poincare.Symmetry)
      (label : Labels) :
    theory.poincare.onLabels (theory.poincare.mul.mul g h) label =
      theory.poincare.onLabels g (theory.poincare.onLabels h label)
  domainInvariant (g : theory.poincare.Symmetry) :
    Set.MapsTo (theory.poincare.onStates g)
      (theory.fields.domain : Set H) theory.fields.domain
  vacuumInvariant (g : theory.poincare.Symmetry) :
    theory.poincare.onStates g theory.fields.vacuum.1 =
      theory.fields.vacuum.1
  fieldCovariance (g : theory.poincare.Symmetry)
      (label : Labels) (test : TestFunction)
      (state : theory.fields.domain) :
    theory.poincare.onStates g (theory.fields.field label test state).1 =
      (theory.fields.field (theory.poincare.onLabels g label)
        (theory.poincare.onTests g test)
        ⟨theory.poincare.onStates g state.1,
          domainInvariant g state.2⟩).1

/-- W3: local commutativity at spacelike separation. -/
structure W3 (theory : WightmanTheory H Labels) : Prop where
  locality : theory.fields.LocalCommutativity

/-- All four Wightman requirements on the same theory. -/
structure Axioms (theory : WightmanTheory H Labels) : Prop where
  w0 : W0 theory
  w1 : W1 theory
  w2 : W2 theory
  w3 : W3 theory

end WightmanTheory

end Problem.YangMills

end

noncomputable section
namespace Problem.YangMills
open Filter MeasureTheory Set Problem.SpectralGap

open scoped Topology ContDiff Matrix.Norms.Frobenius InnerProductSpace Classical

/-- The four positive coordinate directions, with time last. -/
def axis (i : Axis) : Spacetime := WithLp.toLp 2 (Pi.single i 1)

/-- A gap in the generator of the given translations, including continuous energies. -/
def Gapped {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {L : Type} [AddCommGroup L] [Module ℂ L] (T : WightmanTheory H L) : Prop :=
  ∃ U : ℝ → H ≃ₗᵢ[ℂ] H, IsTimeEvolution U ∧
    (∀ t v, U t v = T.translations.operator (t • axis timeAxis) v) ∧
    HasFiniteGap (energySpectrum U)

/-- An ordered list of covariant derivatives and two curvature indices. -/
abbrev Jet := List Axis × Axis × Axis
/-- Matrices in the given faithful representation. -/
abbrev Mat (G : GaugeGroup) := Matrix (Fin (G.n + 1)) (Fin (G.n + 1)) ℂ
/-- An individual matrix entry of a covariant jet. -/
abbrev Slot (G : GaugeGroup) := Jet × Fin (G.n + 1) × Fin (G.n + 1)
/-- Complex polynomials in finitely many jet coordinates. -/
abbrev Poly (G : GaugeGroup) := MvPolynomial (Slot G) ℂ

variable {G : GaugeGroup}

/-- Engineering dimension assigns two to F and one to each further derivative. -/
def Bounded (p : Poly G) (d : ℕ) : Prop :=
  ∀ m ∈ p.support, m.sum (fun s k => k * (s.1.1.length + 2)) ≤ d

/-- Evaluate the polynomial on a collection of jet matrices. -/
def value (p : Poly G) (jet : Jet → Mat G) : ℂ :=
  MvPolynomial.eval (fun i => jet i.1 i.2.1 i.2.2) p

/-- Invariance under simultaneous adjoint action on every covariant derivative. -/
def Invariant (p : Poly G) : Prop :=
  ∀ (u : G.image) (jet : Jet → Mat G), value p (fun j =>
    u.val.val * jet j * (u⁻¹).val.val) = value p jet

/-- Matrix-valued connection components on the trivial bundle. -/
abbrev Potential (G : GaugeGroup) := Axis → Spacetime → Mat G

/-- Entrywise directional derivative along a coordinate vector. -/
def partialAt (i : Axis) (f : Spacetime → Mat G) (x : Spacetime) : Mat G :=
  fun a b => deriv (fun t : ℝ => f (x + t • axis i) a b) 0

/-- Curvature of a connection in Cartesian coordinates. -/
def curvature (A : Potential G) (i j : Axis) (x : Spacetime) : Mat G :=
  partialAt i (A j) x - partialAt j (A i) x + (A i x * A j x - A j x * A i x)

/-- All ordered iterated covariant derivatives of curvature. -/
def jets (A : Potential G) : Jet → Spacetime → Mat G
  | ([], i, j) => curvature A i j
  | (k :: ks, i, j) => fun x =>
    let F := jets A (ks, i, j)
    partialAt k F x + (A k x * F x - F x * A k x)
termination_by j => j.1.length

/-- Smoothness and Lie-algebra membership for each component. -/
def Connection (A : Potential G) : Prop :=
  (∀ i x, A i x ∈ G.lieAlgebra) ∧ ∀ i a b, ContDiff ℝ ∞ (fun x => A i x a b)

/-! ## A perturbative prescription

We choose Wilson's plaquette action, with the metric (X,Y) = -Re tr(XY).
Fixing a faithful representation fixes only the normalization of the coupling.
A finite box has free boundary. Unused links integrate out of normalized Haar measure.
The limits below expand first, then remove the box, then remove the mesh.
See Wilson (1974), Reisz (1989), and Lüscher–Weisz (1995), hep-lat/9504006.
-/

/-- The lattice in units of one mesh interval. -/
abbrev Site := Axis → ℤ
/-- An oriented link variable in the group for every site and positive direction. -/
abbrev Links (G : GaugeGroup) := Site → Axis → G.image

/-- Unit lattice displacement. -/
def step (i : Axis) : Site := Pi.single i 1

/-- Holonomy around an oriented unit plaquette. -/
def square (U : Links G) (x : Site) (i j : Axis) : G.image :=
  U x i * U (x + step i) j * (U (x + step j) i)⁻¹ * (U x j)⁻¹

/-- Sites with every coordinate between -b and b, inclusive. -/
def box (b : ℕ) : Finset Site :=
  Fintype.piFinset (fun _ : Axis => Finset.Icc (-(b : ℤ)) (b : ℤ))

/-- Wilson action summed over the plaquettes contained in a finite free box. -/
def action (U : Links G) (b : ℕ) : ℝ :=
  ∑ x ∈ box b, ∑ i : Axis, ∑ j : Axis,
    if i < j ∧ x + step i + step j ∈ box b then
      ((G.n : ℝ) + 1) - (square U x i j).val.val.trace.re
    else 0

/-- Invariant inner product on skew-Hermitian generators. -/
def metric (X Y : Mat G) : ℝ := -(X * Y).trace.re

/-- The adjoint Casimir for the metric used in the action. -/
def Casimir (G : GaugeGroup) (c : ℝ) : Prop :=
  0 < c ∧ ∃ (n : ℕ) (e : Fin n → Mat G), Submodule.span ℝ (range e) = G.lieAlgebra ∧
    (∀ i j, metric (e i) (e j) = if i = j then 1 else 0) ∧
    ∀ X ∈ G.lieAlgebra, ∑ i,
      (e i * (e i * X - X * e i) - (e i * X - X * e i) * e i) = (-c) • X

/-- Coupling at inverse length r⁻¹. Two universal beta coefficients for pure gauge
theory, allowing a choice of scale in the constant term. -/
def Running (G : GaugeGroup) (g : ℝ → ℝ) : Prop :=
  (∀ r, 0 < r → 0 < g r) ∧ Tendsto g (𝓝[>] 0) (𝓝 0) ∧
  ∃ c k : ℝ, Casimir G c ∧
    let b₀ := 11 * c / (3 * (4 * Real.pi)^2)
    let b₁ := 34 * c^2 / (3 * (4 * Real.pi)^4)
    Tendsto (fun r => (g r ^ 2)⁻¹ - 2 * b₀ * Real.log r⁻¹ -
      b₁ / b₀ * Real.log (Real.log r⁻¹)) (𝓝[>] 0) (𝓝 k)

/-- Lie-algebra projection and local counterterms. The regulator index N denotes
inverse mesh, and u is the renormalized coupling at unit length. Smooth germs encode
formal counterterms without any convergence assumption on their Taylor series. -/
structure Scheme (G : GaugeGroup) where
  prior : @Measure (Links G) (borel _)
  normalized : letI : MeasurableSpace (Links G) := borel _
               IsProbabilityMeasure prior
  haar (V : Links G) :
    letI : MeasurableSpace (Links G) := borel _
    Measure.map (fun U : Links G => V * U) prior = prior
  project : Mat G →ₗ[ℝ] Mat G
  tangent (X) : project X ∈ G.lieAlgebra
  orthogonal (X) (Y) : Y ∈ G.lieAlgebra → metric (X - project X) Y = 0
  bare : ℕ → ℝ → ℝ
  subtractions : ℕ → ℝ → Poly G →ₗ[ℂ] Poly G
  classicalCoupling (N) : HasDerivAt (bare N) 1 0
  zero (N) : bare N 0 = 0
  smooth (N) : ContDiffAt ℝ ∞ (bare N) 0
  smoothMix (N p m) : ContDiffAt ℝ ∞ (fun u => (subtractions N u p).coeff m) 0
  localMix (N u p d) : Invariant p → Bounded p d →
    Invariant (subtractions N u p) ∧ Bounded (subtractions N u p) d
  unit (N u) : subtractions N u 1 = 1
  tree (N p d) : Invariant p → Bounded p (d + 1) →
    Bounded (subtractions N 0 p - p) d

/-- Plaquette curvature divided by bare coupling and its covariant finite differences. -/
def latticeJet (S : Scheme G) (N : ℕ) (u : ℝ) (U : Links G) : Jet → Site → Mat G
  | ([], i, j) => fun x =>
    let P := square U x i j
    ((N : ℝ)^2 / (2 * S.bare N u)) • S.project (P.val.val - (P⁻¹).val.val)
  | (k :: ks, i, j) => fun x =>
    let F := latticeJet S N u U (ks, i, j)
    (N : ℝ) • ((U x k).val.val * F (x + step k) * ((U x k)⁻¹).val.val - F x)
termination_by j => j.1.length

/-- An ordered list of local polynomial insertions with Euclidean positions. -/
abbrev Word (G : GaugeGroup) := List (Poly G × Spacetime)

/-- Gauge-invariant insertions at distinct points. -/
def regular (w : Word G) : Prop :=
  (∀ a ∈ w, Invariant a.1) ∧ (w.map Prod.snd).Nodup

/-- Normalized Wilson expectation of renormalized insertions at lattice sites. -/
def moment (S : Scheme G) (N b : ℕ) (u : ℝ) (w : Word G) : ℂ :=
  letI : MeasurableSpace (Links G) := borel _
  let density := fun U : Links G => Real.exp (-action U b / (S.bare N u)^2)
  let insert := fun (U : Links G) (a : Poly G × Spacetime) =>
    value (S.subtractions N u a.1) (fun j =>
      latticeJet S N u U j (fun i => ⌊(N : ℝ) * a.2 i⌋))
  (∫ U, (density U : ℂ) * (w.map (insert U)).prod ∂S.prior) /
    ((∫ U, density U ∂S.prior) : ℂ)

/-- Poincaré asymptotic expansion. The remainder after degree k is little-o of u^k. -/
def Series (f : ℝ → ℂ) (a : ℕ → ℂ) (g : ℝ → ℝ) : Prop :=
  ∀ k : ℕ, Tendsto (fun r => (f r - ∑ i ∈ Finset.range (k + 1), a i * (g r : ℂ)^i) /
    (g r : ℂ)^k) (𝓝[>] 0) (𝓝 0)

/-- This fixes the predictions by the action and by one common local renormalization
prescription. A separate fit for each correlation function would lose that constraint. -/
def Predicts (S : Scheme G) (P : Word G → ℕ → ℂ) : Prop :=
  ∀ w, regular w → ∃ a : ℕ → ℕ → ℕ → ℂ, ∃ v : ℕ → ℕ → ℂ,
    (∀ᶠ N : ℕ in atTop, ∀ᶠ b : ℕ in atTop,
      Series (fun u => moment S N b u w) (a N b) id) ∧
    (∀ k, ∀ᶠ N : ℕ in atTop, Tendsto (fun b => a N b k) atTop (𝓝 (v N k))) ∧
    ∀ k, Tendsto (fun N => v N k) atTop (𝓝 (P w k))

/-! ## Free normalization

For the canonical curvature F/g the leading term is a multiplet of free Maxwell
fields with one color per orthonormal generator. Use normal ordering at each point.
Only distinct points occur in these Euclidean tests. -/

/-- Mixed x,y derivative of the massless propagator 1/(4π²|x-y|²), at z = x-y. -/
def dipole (i j : Axis) (z : Spacetime) : ℝ :=
  (if i = j then 1 else 0) / (2 * Real.pi ^ 2 * ‖z‖ ^ 4) -
    2 * z i * z j / (Real.pi ^ 2 * ‖z‖ ^ 6)

/-- Apply the derivatives of the two exterior curls to the vector propagator. -/
def maxwell (i j k l : Axis) (z : Spacetime) : ℝ :=
  (if j = l then dipole i k z else 0) - (if j = k then dipole i l z else 0) -
  (if i = l then dipole j k z else 0) + (if i = k then dipole j l z else 0)

/-- Ordinary derivatives of the free field propagator. -/
def derivatives : List Axis → (Spacetime → ℝ) → Spacetime → ℝ
  | [], f => f
  | i :: is, f => fun z => deriv (fun t : ℝ => derivatives is f (z + t • axis i)) 0

/-- Covariance of jets in matrix coordinates. Each y derivative contributes a minus
sign. The contraction is complex bilinear, with no conjugation of matrix entries. -/
def pair {d : ℕ} (e : Fin d → Mat G) (a b : Slot G) (z : Spacetime) : ℂ :=
  let F := maxwell a.1.2.1 a.1.2.2 b.1.2.1 b.1.2.2
  let D := derivatives (a.1.1 ++ b.1.1) F z
  (-1 : ℂ) ^ b.1.1.length * (D : ℂ) * ∑ i, e i a.2.1 a.2.2 * e i b.2.1 b.2.2

/-- Turn a tuple of polynomials and positions into an ordered list of insertions. -/
def word {n : ℕ} (p : Fin n → Poly G) (x : Fin n → Spacetime) : Word G :=
  List.ofFn (fun i => (p i, x i))

/-- Wick contraction at separated points. Removing one variable from a monomial
pairs it with each variable at another point, counted with multiplicity by pderiv.
This determines the functional by induction on the number of variables. -/
def FreeLimit (P : Word G → ℕ → ℂ) : Prop :=
  ∃ (d : ℕ) (e : Fin d → Mat G), Submodule.span ℝ (range e) = G.lieAlgebra ∧
    (∀ i j, metric (e i) (e j) = if i = j then 1 else 0) ∧
    ∀ (n : ℕ) (x : Fin n → Spacetime), Function.Injective x →
      ∃ W : MultilinearMap ℂ (fun _ : Fin n => Poly G) ℂ,
        W (fun _ => 1) = 1 ∧
        (∀ (p : Fin n → Poly G) (i : Fin n) (a : Slot G),
          W (Function.update p i (MvPolynomial.X a * p i)) =
            ∑ j : Fin n, if j = i then 0 else
              ∑ b ∈ (p j).vars, pair e a b (x i - x j) *
                W (Function.update p j (MvPolynomial.pderiv b (p j)))) ∧
        ∀ p, (∀ i, Invariant (p i)) → P (word p x) 0 = W p

/-! ## Observable fields and stress tensor -/

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {L : Type} [AddCommGroup L] [Module ℂ L]

/-- Diagonal metric entries. -/
def sign (i : Axis) : ℝ := if i = timeAxis then 1 else -1

/-- Derivative of the test function in a coordinate direction. -/
def shiftDerivative (f : TestFunction) (i : Axis) (x : Spacetime) : ℂ :=
  deriv (fun t : ℝ => f (x + t • axis i)) 0

/-- Cutoffs in the translation charge. The time test has integral one, the spatial
test is constant on a neighborhood of zero before dilation. -/
def Cutoffs (f : ℝ → TestFunction) : Prop :=
  ∃ (a : ℝ → ℝ) (b : Space → ℝ),
    HasCompactSupport a ∧ HasCompactSupport b ∧ ContDiff ℝ ∞ a ∧ ContDiff ℝ ∞ b ∧
    (∫ t, a t) = 1 ∧ (∀ᶠ x in 𝓝 (0 : Space), b x = 1) ∧
    ∀ R : ℝ, 0 < R → ∀ x, f R x = (↑(a (time x) * b (R⁻¹ • spatial x)) : ℂ)

/-- A symmetric, Hermitian, conserved tensor. The integrated local charges implement
translations in commutators on the polynomial domain. No unsmeared operator at a point
or norm convergence of the total charges is assumed. -/
structure Stress (T : WightmanTheory H L) (t : Axis → Axis → L) : Prop where
  symmetric (i j) : t i j = t j i
  hermitian (i j) : T.adjointLabel (t i j) = t i j
  tensor (g : T.poincare.Symmetry) (i j : Axis) :
    let Λ := (T.poincare.coordinates g).1.val.val
    T.poincare.onLabels g (t i j) = ∑ a : Axis, ∑ b : Axis,
      (↑(Λ (axis i) a * Λ (axis j) b) : ℂ) • t a b
  conserved (j : Axis) (f : TestFunction) (df : Axis → TestFunction) :
    (∀ i x, df i x = shiftDerivative f i x) →
    ∀ v : T.fields.domain,
      ∑ i : Axis, (sign i : ℂ) • T.fields.field (t i j) (df i) v = 0
  generates (j : Axis) (v w : T.fields.domain) (l : L) (f df : TestFunction)
      (h : ∀ x, df x = shiftDerivative f j x) (χ : ℝ → TestFunction) (hc : Cutoffs χ) :
    let φ := T.fields.field l f
    let Q := fun R => T.fields.field (t timeAxis j) (χ R)
    Tendsto (fun R => inner ℂ v.val (Q R (φ w) - φ (Q R w)).val) atTop
      (𝓝 (Complex.I * inner ℂ v.val (T.fields.field l df w).val))

/-- The physical fields in a renormalized frame at scale 1/r. A dimension-d field
includes the engineering factor r^d. Finite mixing is allowed inside the filtration.
Relations holding on every smooth classical connection are respected. We use F/g
for canonical perturbative normalization. -/
structure Observables (G : GaugeGroup) (T : WightmanTheory H L) (g : ℝ → ℝ) where
  label : ℝ → Poly G →ₗ[ℂ] L
  constant (r : ℝ) : 0 < r → ∀ (f : TestFunction) (v : T.fields.domain),
    T.fields.field (label r 1) f v = (∫ x, f x) • v
  classical (r : ℝ) : 0 < r → ∀ p, Invariant p →
    (∀ A : Potential G, Connection A → ∀ x,
      value p (fun j => (g r)⁻¹ • jets A j x) = 0) → label r p = 0
  allFields (r : ℝ) : 0 < r → ∀ l, ∃ p, Invariant p ∧ label r p = l
  filtered (r s : ℝ) : 0 < r → 0 < s → ∀ p d, Invariant p → Bounded p d →
    ∃ q, Invariant q ∧ Bounded q d ∧ label r p = label s q
  translation (x : Spacetime) (l) : T.poincare.onLabels (T.poincare.pureTranslation x) l = l
  multiplet (r : ℝ) : 0 < r → ∀ p d, Invariant p → Bounded p d →
    ∀ h, ∃ q, Invariant q ∧ Bounded q d ∧ T.poincare.onLabels h (label r p) = label r q
  stressTensor : Axis → Axis → L
  stress : Stress T stressTensor
  dimension (i j) : ∃ p, Invariant p ∧ Bounded p 4 ∧ label 1 p = stressTensor i j

/-- Analytic continuation and the distributional boundary value for all product
tests, in the *same* vacuum that enters the spectral condition. -/
def Continuation {T : WightmanTheory H L} {g : ℝ → ℝ} (O : Observables G T g)
    (W : ℝ → Word G → ℂ) : Prop :=
  ∀ r : ℝ, 0 < r → ∀ (n : ℕ) (p : Fin n → Poly G), (∀ i, Invariant (p i)) →
    let E := fun x : Fin n → Spacetime => W r (List.ofFn (fun i => (p i, x i)))
    ContDiffOn ℝ ∞ E {x | Function.Injective x} ∧
    (∀ x, Function.Injective x → ∀ π : Equiv.Perm (Fin n),
      E x = W r (List.ofFn (fun i => (p (π i), x (π i))))) ∧
    ∃ F : (Fin n → ℂ) → (Fin n → Space) → ℂ,
      (∀ y, DifferentiableOn ℂ (fun z => F z y) {z | StrictMono fun i => (z i).im}) ∧
      (∀ x : Fin n → Spacetime, StrictMono (fun i => time (x i)) →
        E x = F (fun i => (↑(r * time (x i)) : ℂ) * Complex.I)
          (fun i => r • spatial (x i))) ∧
      ∀ (h : Fin n → ℝ), StrictMono h → ∀ f : Fin n → TestFunction,
        let kernel := fun (s : ℝ) (x : Fin n → Spacetime) =>
          F (fun i => (time (x i) : ℂ) + ↑(s * h i) * Complex.I)
            (fun i => spatial (x i)) * ∏ i, f i (x i)
        (∀ s, 0 < s → Integrable (kernel s)) ∧
          Tendsto (fun s => ∫ x, kernel s x) (𝓝[>] 0)
            (𝓝 (T.fields.vacuumExpectation (fun i => O.label r (p i)) f))

/-! ## The local expansion and the short-distance comparison

Use separated Euclidean configurations, arbitrary finite clusters and arbitrary
separated spectator insertions. Each degree's channels are collected into a single
polynomial, using field linearity. Bounds allow logarithms via an arbitrary ε loss.
The same hierarchy must pass the time-continuation and all the short-distance tests.

See Fröb–Holland, arXiv:1603.08012, on perturbative gauge-theory OPE, and the
separated configuration estimates of ChallengeSpec in the source cited above.
For a related formulation of compact-uniform perturbative estimates, compare
[AllOrdersStatement.lean](https://github.com/yang-mills-group/submissions/blob/923ac56b962c3981c9068f0b47ef47eb6ae3e9d7/reviews/openai-20261104/checks/matching/AllOrdersStatement.lean).
The regulator, order of limits and matching conditions here specify one version of
the physics requirement. Jaffe–Witten do not specify this particular prescription.
-/

/-- Maximum engineering dimension of the monomials present. -/
def degree (p : Poly G) : ℕ :=
  p.support.sup (fun m => m.sum (fun s k => k * (s.1.1.length + 2)))

/-- Total dimension of a cluster. -/
def total (w : Word G) : ℕ := (w.map (fun a => degree a.1)).sum

/-- Scale all positions about the origin. -/
def shrink (s : ℝ) (w : Word G) : Word G := w.map (fun a => (a.1, s • a.2))

/-- Mutually separated insertions away from the expansion point. -/
def away (w : Word G) : Prop := regular w ∧ ∀ a ∈ w, a.2 ≠ 0

/-- Engineering power of the scale with an arbitrarily small loss for logarithms. -/
def rate (d w : ℕ) (ε s : ℝ) : ℝ := s ^ ((d : ℝ) - (w : ℝ) - ε)

/-- Unscaled Euclidean correlations on the actual labels. -/
abbrev Hierarchy (L : Type) := List (L × Spacetime) → ℂ

/-- Physical Schwinger functions are multilinear in the quantum labels and invariant
under a common change of origin. Permutation symmetry and smoothness are imposed by
the continuation test. These conditions are only on configurations off the diagonals. -/
def Schwinger (S : Hierarchy L) : Prop :=
  ∀ (n : ℕ) (x : Fin n → Spacetime), Function.Injective x →
    ∃ F : MultilinearMap ℂ (fun _ : Fin n => L) ℂ,
      ∀ (p : Fin n → L) (z : Spacetime), S (List.ofFn fun i => (p i, x i + z)) = F p

/-- The same hierarchy, read in the frame at 1/r and at physical positions r x. -/
def scaled {T : WightmanTheory H L} {g : ℝ → ℝ} (O : Observables G T g) (S : Hierarchy L)
    (r : ℝ) (w : Word G) : ℂ :=
  S (w.map fun a => (O.label r a.1, r • a.2))

/-- A fixed set of representatives for the free local fields, modulo relations
in separated expectations. The same representatives give coordinates on each
filtered piece of the quantum fields. In particular, a zero field cannot represent
a nonzero free class. -/
def Frame {T : WightmanTheory H L} {g : ℝ → ℝ} (O : Observables G T g)
    (P : Word G → ℕ → ℂ) (R : Submodule ℂ (Poly G)) : Prop :=
  let null := fun p : Poly G => ∀ b, away b → P ((p, 0) :: b) 0 = 0
  (∀ p ∈ R, Invariant p ∧ (null p → p = 0)) ∧
  (∀ p d, Invariant p → Bounded p d → ∃ q ∈ R, Bounded q d ∧ null (p - q)) ∧
  ∀ r, 0 < r → (∀ p ∈ R, O.label r p = 0 → p = 0) ∧
    ∀ p d, Invariant p → Bounded p d → ∃ q ∈ R, Bounded q d ∧ O.label r q = O.label r p

/-- The trace of the Minkowski tensor, with the same normalization as its charges. -/
def stressTrace (t : Axis → Axis → L) : L := ∑ i, (sign i : ℂ) • t i i

/-- Connected scalar correlation at distance r in Euclidean time. -/
def connectedPair (S : Hierarchy L) (l : L) (r : ℝ) : ℂ :=
  let x := r • axis timeAxis
  S [(l, 0), (l, x)] - S [(l, 0)] * S [(l, x)]

/-- Effective-charge convention for the coupling. With canonically normalized
fields, the free F² two-point coefficient is 48 dim(G)/π⁴. The leading trace anomaly
multiplies F² by -b₀g²/2. Define the charge through the resulting connected correlator,
absorbing its finite corrections into g. Only small positive radii are used.

See Grunberg, Phys. Rev. D 29 (1984), 2315, and Laine, Vepsäläinen and Vuorinen,
arXiv:1008.3263, (2.2)–(2.6) and the vacuum term in (5.17). -/
def EffectiveCharge {T : WightmanTheory H L} {g : ℝ → ℝ}
    (O : Observables G T g) (S : Hierarchy L) : Prop :=
  ∃ c : ℝ, Casimir G c ∧
    let b₀ := 11 * c / (3 * (4 * Real.pi)^2)
    let d := Module.finrank ℝ G.lieAlgebra
    ∀ᶠ (r : ℝ) in 𝓝[>] (0 : ℝ),
      (r : ℂ)^8 * connectedPair S (stressTrace O.stressTensor) r =
        ((12 * (d : ℝ) * b₀^2 * g r ^ 4 / Real.pi ^ 4 : ℝ) : ℂ)

/-- Coefficients multiplying fields up to each engineering dimension. -/
def Channels (C : Word G → ℕ → Poly G) : Prop :=
  ∀ w, regular w → ∀ j, Invariant (C w j) ∧ Bounded (C w j) j ∧
    ∀ m ε, 0 < ε → ∀ᶠ s in 𝓝[>] (0 : ℝ),
      ‖(C (shrink s w) j).coeff m‖ ≤ rate j (total w) ε s

/-- Every truncation is tested inside arbitrary separated correlations. Translation
invariance lets us put the expansion point at the origin. -/
def HasOPE (W : Word G → ℂ) (C : Word G → ℕ → Poly G) : Prop :=
  Channels C ∧ ∀ a b, regular a → away b → ∀ (D : ℕ) (ε : ℝ), 0 < ε →
    ∀ᶠ s in 𝓝[>] (0 : ℝ),
      ‖W (shrink s a ++ b) -
        ∑ j ∈ Finset.range (D + 1), W ((C (shrink s a) j, 0) :: b)‖ ≤
          rate (D + 1) (total a) ε s

/-- The same OPE identity, order by order in perturbation theory. At order k the
coefficient and the spectator correlation contribute the Cauchy product. -/
def PerturbativeOPE (P : Word G → ℕ → ℂ) (B : ℕ → Word G → ℕ → Poly G) : Prop :=
  ∀ k, Channels (B k) ∧ ∀ a b, regular a → away b → ∀ (D : ℕ) (ε : ℝ), 0 < ε →
    ∀ᶠ s in 𝓝[>] (0 : ℝ),
      ‖P (shrink s a ++ b) k -
        ∑ j ∈ Finset.range (D + 1), ∑ i ∈ Finset.range (k + 1),
          P ((B i (shrink s a) j, 0) :: b) (k - i)‖ ≤ rate (D + 1) (total a) ε s

/-- One multilinear OPE output in physical fields for each cutoff and configuration.
Both the input and the output are transported by the very same frame. In particular
a change in r cannot be used to choose a new expansion at fixed physical points. -/
def Coherent {T : WightmanTheory H L} {g : ℝ → ℝ} (O : Observables G T g)
    (C : ℝ → Word G → ℕ → Poly G) : Prop :=
  ∀ (n h : ℕ) (x : Fin n → Spacetime), Function.Injective x →
    ∃ F : MultilinearMap ℂ (fun _ : Fin n => L) L,
      ∀ r : ℝ, 0 < r → ∀ p : Fin n → Poly G, (∀ i, Invariant (p i)) →
        F (fun i => O.label r (p i)) = O.label r
          (∑ j ∈ Finset.range (h + 1), C r (word p (fun i => r⁻¹ • x i)) j)

/-- The engineering grading of the variables distinguishes dimensions from
ordinary polynomial degrees. Zero counts as homogeneous in every dimension. -/
def Pure (p : Poly G) (d : ℕ) : Prop :=
  ∀ m ∈ p.support, m.sum (fun s k => k * (s.1.1.length + 2)) = d

/-- Massless, dimension-preserving perturbative scheme. For homogeneous inputs,
a given order has the prescribed engineering power times a finite polynomial in
logarithms of the common dilation. This excludes changing the perturbative output
by arbitrary functions flat at the collision. -/
def PowerLogs (B : ℕ → Word G → ℕ → Poly G) : Prop :=
  ∀ k w, regular w → (∀ a ∈ w, Pure a.1 (degree a.1)) →
    ∀ j, Pure (B k w j) j ∧ ∀ m, ∃ (N : ℕ) (b : Fin N → ℂ), ∀ s : ℝ, 0 < s →
      (s : ℂ) ^ total w * (B k (shrink s w) j).coeff m =
        (s : ℂ) ^ j * ∑ i : Fin N, b i * (Real.log s : ℂ) ^ i.val

/-- A compact-uniform expansion at every fixed finite order, with derivatives
in the shape variables. The cutoff in perturbation theory is independent of
the cutoff in field dimension. No convergence of the infinite sum is required. -/
def UniformExpansion {n : ℕ} (g : ℝ → ℝ) (f : ℝ → (Fin n → Spacetime) → ℂ)
    (a : ℕ → (Fin n → Spacetime) → ℂ) : Prop :=
  ∀ (K : Set (Fin n → Spacetime)), IsCompact K → (∀ x ∈ K, Function.Injective x) →
    ∀ N l : ℕ, ∃ A : ℝ, 0 ≤ A ∧ ∀ᶠ r in 𝓝[>] (0 : ℝ),
      let approx := fun x => ∑ k ∈ Finset.range (N + 1), (g r : ℂ)^k * a k x
      ∀ x ∈ K, ContDiffAt ℝ l (f r) x ∧ ContDiffAt ℝ l approx x ∧
        ‖iteratedFDeriv ℝ l (fun y => f r y - approx y) x‖ ≤ A * |g r| ^ (N + 1)

/-- Compare the actual correlations and every coordinate of the entire OPE output
with the perturbative reference. Each degree cutoff has finitely many monomials.
By multilinearity, testing every fixed tuple also tests a basis of each finite sector. -/
def Matches {T : WightmanTheory H L} {g : ℝ → ℝ} (O : Observables G T g)
    (S : Hierarchy L) : Prop :=
  ∃ (regulator : Scheme G) (P : Word G → ℕ → ℂ) (R : Submodule ℂ (Poly G))
    (B : ℕ → Word G → ℕ → Poly G) (C : ℝ → Word G → ℕ → Poly G),
    Predicts regulator P ∧ FreeLimit P ∧ Frame O P R ∧
    PerturbativeOPE P B ∧ PowerLogs B ∧ (∀ k w, regular w → ∀ j, B k w j ∈ R) ∧
    Coherent O C ∧ (∀ r, 0 < r → HasOPE (scaled O S r) (C r) ∧
      ∀ w, regular w → ∀ j, C r w j ∈ R) ∧
    ∀ (n : ℕ) (p : Fin n → Poly G), (∀ i, Invariant (p i)) →
      UniformExpansion g (fun r x => scaled O S r (word p x))
        (fun k x => P (word p x) k) ∧
      ∀ h m, UniformExpansion g
        (fun r x => (∑ j ∈ Finset.range (h + 1), C r (word p x) j).coeff m)
        (fun k x => (∑ j ∈ Finset.range (h + 1), B k (word p x) j).coeff m)

end Problem.YangMills
end

open Problem.YangMills

namespace Problem

/-- Four-dimensional Yang–Mills existence and finite positive mass gap. All clauses
apply to a single theory for the specified group. Nontriviality is witnessed by a
local field creating a state outside the vacuum line. -/
abbrev Target : Prop :=
  ∀ G : GaugeGroup, IsConnected (G.image : Set (UnitaryRepresentation G.n)) → G.IsSimple →
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (L : Type) (_ : AddCommGroup L) (_ : Module ℂ L) (T : WightmanTheory H L), T.Axioms ∧
      T.fields.Faithful ∧ Gapped T ∧
      (∃ l f, ∀ c : ℂ, (T.fields.field l f T.fields.vacuum).val ≠ c • T.fields.vacuum.val) ∧
      ∃ (g : ℝ → ℝ) (O : Observables G T g) (S : Hierarchy L),
        Running G g ∧ Schwinger S ∧ EffectiveCharge O S ∧
          Continuation O (scaled O S) ∧ Matches O S

end Problem
