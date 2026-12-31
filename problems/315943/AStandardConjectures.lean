/-
Copyright 2026 The mathdb-lean Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/

import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.AlgebraicGeometry.AlgebraicCycle.Basic
import Mathlib.AlgebraicGeometry.Geometrically.Integral
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Basic
import Mathlib.CategoryTheory.Monoidal.Tor
import Mathlib.RingTheory.Length
import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-!
# Grothendieck's standard conjectures

- problem_id: AStandardConjectures
- collection: authored
- question_id: authored:StandardConjectures
- source: mathdb-lean
- source_locator: problems/315943/AStandardConjectures.lean#Problem.Target
- track: open
- answer_shape: proof

MathDB record: [Grothendieck's standard conjectures (number 315943)](https://mathdb.com/p/315943)

Source kind: open conjectures

Wording formalized: the MathDB statement of problem 315943 (after A. Grothendieck, "Standard
conjectures on algebraic cycles" (1969), and S. Kleiman, "Algebraic cycles and the Weil
conjectures" (1968) and "The standard conjectures" (1994)).  The four conjectures `B(X)`
(Lefschetz type), `C(X)` (Künneth type), `D(X)` (homological = numerical equivalence) and
`Hdg(X)` (Hodge type) are stated separately, together with their conjunction over all fields
`k`, all Weil cohomology theories and all smooth projective varieties.

## Reference followed for the axioms

The axioms of a Weil cohomology theory are those of **Kleiman (1968), §1.2**:

* **A. Poincaré duality.** (i) `Hⁱ(X) = 0` for `i ∉ [0, 2n]`; (ii) an orientation isomorphism
  `H²ⁿ(X) ≅ K`; (iii) the pairings `Hⁱ(X) × H²ⁿ⁻ⁱ(X) → H²ⁿ(X)` are non-singular.  The degree
  map `⟨ ⟩ : H*(X) → K` is zero on `Hⁱ`, `i < 2n`, and the orientation on `H²ⁿ`.
* **B. Künneth formula.** `a ⊗ b ↦ p*a · q*b` is an isomorphism `H*(X) ⊗ H*(Y) ≅ H*(X × Y)`.
* **C. Cycle map** `γ_X : Cᵖ(X) → H²ᵖ(X)` with (i) functoriality `f*γ_Y = γ_X f*` and
  `f_*γ_X = γ_Y f_*`, where `f_*` on cohomology is the transpose of `f*` (`⟨a · f_*b⟩ =
  ⟨f*a · b⟩`) and `f*`, `f_*` on cycles are as in Kleiman §1.1 (intersection-theoretic inverse
  image when defined, and `Z ↦ [k(Z) : k(f Z)] f(Z)`); (ii) multiplicativity
  `γ_{X×Y}(Z × W) = γ_X(Z) ⊗ γ_Y(W)`; (iii) non-triviality: on a point, `γ` is the canonical
  inclusion `ℤ → K`, with `H*(P) = K` via the orientation.  That is, `γ_P[P] = 1` and
  `⟨1⟩_P = 1` (`cycleClass_point`, `degree_point`).  This normalizes the degree map of every
  variety.

Here `H*(X)` is a functor to finite-dimensional, graded, graded-commutative `K`-algebras.  As the
source requires, the **strong Lefschetz "theorem"** of Kleiman §1.4 is added as an axiom:
`L^{n-i} : Hⁱ(X) → H²ⁿ⁻ⁱ(X)` is an isomorphism for `i ≤ n`, where `L(a) = a · γ_X(Y)` for a
hyperplane section `Y` of `X`.  The action of correspondences is that of Kleiman §1.3:
`u*(c) = q_*(p*c · u)`.

## Adaptations (each explained where it occurs)

* Kleiman works over an algebraically closed field.  The source allows any field `k`, so a
  *variety* here is a smooth, **geometrically integral** `k`-scheme admitting a closed
  `k`-immersion into some `ℙᴺ_k` (geometric integrality is what makes Kleiman's A(ii),
  `H²ⁿ(X) ≅ K`, hold for the standard examples such as `X ↦ H*_ét(X_{k̄}, ℚ_ℓ)`).
* Cycles have rational coefficients (the source's `Zⁱ(X)` is a `ℚ`-vector space); the cycle map
  is additive, hence `ℚ`-linear.
* Intersection multiplicities are given by **Serre's Tor formula**.  Cycles produced by
  intersection-theoretic operations (exterior products, proper inverse images, hyperplane
  sections) are described by their exact pointwise coefficients (`IsExteriorProductCycle`,
  `IsPullbackCycle`, `IsHyperplaneSectionCycle`).  Such a cycle always exists (its support is
  the finite set of generic points of the components of a closed subset of a noetherian scheme);
  the predicates only avoid having to build it with a finiteness proof.
* Following Kleiman §1.4, `L` is defined from an arbitrary hyperplane section `X ∩ H` (with
  `X ⊄ H`), not only a smooth one.  All hyperplane sections of a given embedding have the same
  class.  Every class `γ(X ∩ H)` is a positive rational multiple of a class of a *smooth*
  hyperplane section of a Veronese re-embedding (Bertini; Poonen over finite fields).  Each of
  `B`, `Hdg` and strong Lefschetz is unchanged when `L` is scaled by a positive rational.  So
  quantifying over all hyperplane sections is equivalent to quantifying over the smooth ones.
* `D(X)` tests `z` against the cycles `z'` that meet it properly.  By Chow's moving lemma every
  `z'` is rationally equivalent to such a cycle, and intersection numbers are invariant under
  rational equivalence, so this is equivalent to the source's "for every `z'`".
* The operator `Λ` is described by its defining equations (`IsLefschetzLambda`).  By the
  Lefschetz decomposition (a consequence of the strong Lefschetz axiom, Kleiman 1.4.2) there is
  exactly one such linear map, so "`Λ` is algebraic" is "some algebraic `φ` satisfies them".
-/

open CategoryTheory AlgebraicGeometry Order

noncomputable section

namespace Problem

namespace StandardConjectures

universe u v w

/-! ## Projective space and smooth projective varieties -/

section Varieties

variable (k : Type u) [Field k]

/-- The grading of the homogeneous coordinate ring `k[x₀, …, x_N]` of `ℙᴺ_k` by total degree. -/
abbrev projCoordGrading (N : ℕ) : ℕ → Submodule k (MvPolynomial (Fin (N + 1)) k) :=
  MvPolynomial.homogeneousSubmodule (Fin (N + 1)) k

/-- Projective space `ℙᴺ_k = Proj k[x₀, …, x_N]`. -/
def projSpace (N : ℕ) : Scheme.{u} :=
  letI := MvPolynomial.gradedAlgebra (σ := Fin (N + 1)) (R := k)
  Proj (projCoordGrading k N)

/-- The structure morphism `ℙᴺ_k → Spec k`, i.e. `Proj k[x₀, …, x_N] → Spec (degree-0 part)`
followed by `Spec` of the inclusion `k → (degree-0 part)`. -/
def projSpace.toSpec (N : ℕ) : projSpace k N ⟶ Spec (.of k) :=
  letI := MvPolynomial.gradedAlgebra (σ := Fin (N + 1)) (R := k)
  Proj.toSpecZero (projCoordGrading k N) ≫
    Spec.map (CommRingCat.ofHom (algebraMap k (projCoordGrading k N 0)))

/-- A `k`-scheme `X → Spec k` is a *smooth projective variety*: it is smooth and geometrically
integral over `k`, and admits a closed `k`-immersion into some projective space `ℙᴺ_k`. -/
def IsSmProjVariety : ObjectProperty (Over (Spec (.of k))) := fun X =>
  Smooth X.hom ∧ GeometricallyIntegral X.hom ∧
    ∃ (N : ℕ) (i : X.left ⟶ projSpace k N), IsClosedImmersion i ∧ i ≫ projSpace.toSpec k N = X.hom

/-- The category of smooth projective (geometrically integral) varieties over `k`, with
`k`-morphisms: a full subcategory of `k`-schemes. -/
abbrev SmProjVariety : Type (u + 1) := (IsSmProjVariety k).FullSubcategory

variable {k}

/-- The underlying scheme of a variety. -/
abbrev SmProjVariety.toScheme (X : SmProjVariety k) : Scheme.{u} := X.obj.left

/-- The underlying morphism of schemes of a `k`-morphism of varieties. -/
abbrev schemeHom {X Y : SmProjVariety k} (f : X ⟶ Y) :
    X.toScheme ⟶ Y.toScheme :=
  f.hom.left

/-- `X` has dimension `n` (Krull dimension of the underlying topological space). -/
def HasDim (X : SmProjVariety k) (n : ℕ) : Prop :=
  topologicalKrullDim X.toScheme = (n : WithBot ℕ∞)

/-- `Z` with projections `p, q` is a product `X ×_k Y` in the category of `k`-schemes. -/
def IsProductCone {X Y Z : SmProjVariety k} (p : Z ⟶ X) (q : Z ⟶ Y) : Prop :=
  IsPullback (schemeHom p) (schemeHom q) X.obj.hom Y.obj.hom

end Varieties

/-! ## Local algebra: Serre's intersection multiplicities -/

section LocalAlgebra

/-- For points `v, x` of a scheme `X`, the ideal of the closed subscheme `closure {v}` (with its
reduced structure) in the local ring `𝒪_{X,x}`.  It is the kernel of `𝒪_{X,x} → 𝒪_{X,v} → κ(v)`
when `x ∈ closure {v}` (i.e. `v ⤳ x`), and the unit ideal otherwise. -/
def localPrime (X : Scheme.{u}) (v x : X) : Ideal (X.presheaf.stalk x) := by
  classical
  exact if h : v ⤳ x then RingHom.ker ((X.presheaf.stalkSpecializes h ≫ X.residue v).hom) else ⊤

lemma localPrime_of_not_specializes {X : Scheme.{u}} {v x : X} (h : ¬ v ⤳ x) :
    localPrime X v x = ⊤ := by
  simp [localPrime, h]

/-- The length of `Tor_l^R(R/I, R/J)` as an `R`-module. -/
def torLength (R : CommRingCat.{u}) (I J : Ideal R) (l : ℕ) : ℕ∞ :=
  Module.length R
    (((CategoryTheory.Tor (ModuleCat.{u} R) l).obj (ModuleCat.of R (R ⧸ I))).obj
      (ModuleCat.of R (R ⧸ J)))

/-- **Serre's intersection multiplicity** `χ(R/I, R/J) = ∑_l (-1)^l length_R Tor_l^R(R/I, R/J)`.
It is used for local rings of smooth schemes at generic points of components of proper
intersections, where all the lengths are finite and only finitely many are non-zero.  The value
is meaningless (junk) otherwise. -/
def serreMultiplicity (R : CommRingCat.{u}) (I J : Ideal R) : ℤ :=
  ∑ᶠ l : ℕ, (-1 : ℤ) ^ l * ((torLength R I J l).toNat : ℤ)

end LocalAlgebra

/-! ## Algebraic cycles and intersections -/

section Cycles

variable {X : Scheme.{u}}

/-- The cycle `[closure {v}]` of the integral closed subscheme with generic point `v`.
(Mathlib represents cycles by their coefficients at generic points.) -/
def cycleOf (v : X) : AlgebraicCycle X ℚ := by
  classical
  exact Function.locallyFinsuppWithin.single v 1

lemma cycleOf_apply_self (v : X) : cycleOf v v = 1 := by
  classical
  simp [cycleOf, Function.locallyFinsuppWithin.single_apply]

/-- A cycle is of pure codimension `i`: it is a combination of integral subschemes of
codimension `i`.  These form the `ℚ`-vector space `Zⁱ(X)`. -/
def IsPureCodim (c : AlgebraicCycle X ℚ) (i : ℕ) : Prop :=
  ∀ x, c x ≠ 0 → coheight x = i

lemma isPureCodim_zero (i : ℕ) : IsPureCodim (0 : AlgebraicCycle X ℚ) i := by
  intro x hx
  simp at hx

lemma isPureCodim_cycleOf {v : X} {i : ℕ} (hv : coheight v = i) : IsPureCodim (cycleOf v) i := by
  classical
  intro x hx
  by_cases h : x = v
  · rw [h, hv]
  · simp [cycleOf, Function.locallyFinsuppWithin.single_apply, h] at hx

/-- The integral subschemes `closure {v}` and `closure {w}` of a smooth variety *intersect
properly*: every point of the intersection has codimension at least `codim v + codim w`.  On a
smooth variety every component of the intersection has codimension at most this, so this says
every component has codimension exactly `codim v + codim w`, as in Kleiman §1.1. -/
def MeetProperly (v w : X) : Prop :=
  ∀ x, v ⤳ x → w ⤳ x → coheight v + coheight w ≤ coheight x

lemma MeetProperly.symm {v w : X} (h : MeetProperly v w) : MeetProperly w v := by
  intro x hw hv
  rw [add_comm]
  exact h x hv hw

/-- Two cycles meet properly: every component of one meets every component of the other
properly. -/
def CyclesMeetProperly (z z' : AlgebraicCycle X ℚ) : Prop :=
  ∀ v w, z v ≠ 0 → z' w ≠ 0 → MeetProperly v w

/-- The coefficient of the point `x` in the intersection product `[closure v] · [closure w]`
(Kleiman §1.1).  It is non-zero only at generic points `x` of components of the intersection,
which (for a proper intersection) are the points of the intersection of codimension
`codim v + codim w`.  There it is Serre's multiplicity `χ(𝒪_{X,x}/𝔭_v, 𝒪_{X,x}/𝔭_w)`. -/
def intersectionCoeff (v w x : X) : ℤ := by
  classical
  exact if v ⤳ x ∧ w ⤳ x ∧ coheight x = coheight v + coheight w then
    serreMultiplicity (X.presheaf.stalk x) (localPrime X v x) (localPrime X w x) else 0

end Cycles

section VarietyCycles

variable {k : Type u} [Field k]

/-- The **intersection number** `deg(z · z')` of cycles on a variety `X` meeting properly: the
degree over `k` of the zero-cycle `z · z'`.  It is `∑ z(v) z'(w) [κ(x) : k] i(x; V · W)` over
generic points `v, w` of components of `z, z'` and points `x` of `V ∩ W`.  For cycles of
complementary codimension meeting properly, these `x` are closed points. -/
def intersectionDegree (X : SmProjVariety k) (z z' : AlgebraicCycle X.toScheme ℚ) : ℚ :=
  ∑ᶠ (v : X.toScheme) (w : X.toScheme) (x : X.toScheme),
    z v * z' w * (X.obj.hom.residueDegree x : ℚ) * (intersectionCoeff v w x : ℚ)

lemma intersectionDegree_zero_left (X : SmProjVariety k) (z' : AlgebraicCycle X.toScheme ℚ) :
    intersectionDegree X 0 z' = 0 := by
  simp [intersectionDegree]

/-- `c` is the **exterior product** `[closure v] × [closure w]` on `Z = X ×_k Y`.  Its
components are the points `z` of `p⁻¹(closure v) ∩ q⁻¹(closure w)` of codimension
`codim v + codim w`.  Each multiplicity is Serre's multiplicity of the ideals of
`closure v × Y` and `X × closure w` in `𝒪_{Z,z}` (the length of the local ring of
`closure v ×_k closure w` at `z`; it is `1` when `k` is perfect). -/
def IsExteriorProductCycle {X Y Z : SmProjVariety k} (p : Z ⟶ X) (q : Z ⟶ Y)
    (v : X.toScheme) (w : Y.toScheme) (c : AlgebraicCycle Z.toScheme ℚ) : Prop := by
  classical
  exact ∀ z : Z.toScheme, c z =
    if v ⤳ (schemeHom p) z ∧ w ⤳ (schemeHom q) z ∧ coheight z = coheight v + coheight w then
      ((serreMultiplicity (Z.toScheme.presheaf.stalk z)
        (Ideal.map ((schemeHom p).stalkMap z).hom (localPrime _ v ((schemeHom p) z)))
        (Ideal.map ((schemeHom q).stalkMap z).hom (localPrime _ w ((schemeHom q) z))) : ℤ) : ℚ)
    else 0

/-- The inverse image `f⁻¹(closure v)` is *proper*: all of its points have codimension at least
`codim v`.  (Each component has codimension at most `codim v` since the target is smooth.) -/
def ProperPreimage {X Y : SmProjVariety k} (f : X ⟶ Y) (v : Y.toScheme) : Prop :=
  ∀ x : X.toScheme, v ⤳ (schemeHom f) x → coheight v ≤ coheight x

/-- `c = f*[closure v]` is the **intersection-theoretic inverse image** (Kleiman §1.1), computed
on the graph `g : X → X ×_k Y` of `f`, `f*V = p_*(Γ_f · (X × V))` (Serre's multiplicity on the
smooth variety `Z = X ×_k Y`, of the ideal of the graph and the ideal of `X × closure v`).  It is
meant for proper inverse images (`ProperPreimage`).  The data `p, q, g` are supposed to satisfy
`IsProductCone p q`, `g ≫ p = 𝟙`, `g ≫ q = f`. -/
def IsPullbackCycle {X Y Z : SmProjVariety k} (f : X ⟶ Y) (q : Z ⟶ Y) (g : X ⟶ Z)
    (v : Y.toScheme) (c : AlgebraicCycle X.toScheme ℚ) : Prop := by
  classical
  exact ∀ x : X.toScheme, c x =
    if v ⤳ (schemeHom f) x ∧ coheight x = coheight v then
      ((serreMultiplicity (Z.toScheme.presheaf.stalk ((schemeHom g) x))
        (RingHom.ker ((schemeHom g).stalkMap x).hom)
        (Ideal.map ((schemeHom q).stalkMap ((schemeHom g) x)).hom
          (localPrime _ v ((schemeHom q) ((schemeHom g) x)))) : ℤ) : ℚ)
    else 0

/-- A point `η` of `ℙᴺ_k` is the generic point of a **hyperplane** `H = V₊(ℓ)`: its homogeneous
prime ideal is generated by a non-zero linear form `ℓ`. -/
def IsHyperplane {N : ℕ} (η : projSpace k N) : Prop :=
  letI := MvPolynomial.gradedAlgebra (σ := Fin (N + 1)) (R := k)
  ∃ ℓ ∈ projCoordGrading k N 1, ℓ ≠ 0 ∧ η.asHomogeneousIdeal.toIdeal = Ideal.span {ℓ}

/-- `c` is the cycle of the **hyperplane section** `X ∩ H`.  Here `i : X → ℙᴺ_k` is a closed
`k`-immersion and `H` a hyperplane with generic point `η` not containing `X`.  The cycle is
`i*[H] = ∑ i(x; X · H) [closure x]`, over the codimension-one points `x` of `X` with
`i x ∈ H`, with Serre's multiplicities computed in `𝒪_{ℙᴺ, i x}`. -/
def IsHyperplaneSectionCycle (X : SmProjVariety k) {N : ℕ} (i : X.toScheme ⟶ projSpace k N)
    (η : projSpace k N) (c : AlgebraicCycle X.toScheme ℚ) : Prop := by
  classical
  exact IsClosedImmersion i ∧ i ≫ projSpace.toSpec k N = X.obj.hom ∧ IsHyperplane η ∧
    (∀ x : X.toScheme, η ⤳ i x → 1 ≤ coheight x) ∧
    ∀ x : X.toScheme, c x =
      if η ⤳ i x ∧ coheight x = 1 then
        ((serreMultiplicity ((projSpace k N).presheaf.stalk (i x))
          (RingHom.ker (i.stalkMap x).hom) (localPrime _ η (i x)) : ℤ) : ℚ)
      else 0

/-- `c` is the cycle of some hyperplane section of `X` (for some projective embedding). -/
def IsHyperplaneSection (X : SmProjVariety k) (c : AlgebraicCycle X.toScheme ℚ) : Prop :=
  ∃ (N : ℕ) (i : X.toScheme ⟶ projSpace k N) (η : projSpace k N), IsHyperplaneSectionCycle X i η c

end VarietyCycles

/-! ## Weil cohomology theories (Kleiman 1968, §1.2, with strong Lefschetz from §1.4) -/

/-- A **Weil cohomology theory** on smooth projective varieties over `k` with coefficients in a
field `F` of characteristic `0`, following Kleiman, *Algebraic cycles and the Weil conjectures*
(1968), §1.2, axioms A (Poincaré duality), B (Künneth), C (cycle map), together with the strong
Lefschetz "theorem" of §1.4.  `H X` is the total cohomology `H*(X)`, graded by `grading X`. -/
structure WeilCohomology (k : Type u) [Field k] (F : Type v) [Field F] [CharZero F] where
  /-- The total cohomology `H*(X)`. -/
  H : SmProjVariety k → Type w
  [ring : ∀ X, Ring (H X)]
  [algebra : ∀ X, Algebra F (H X)]
  /-- The graded pieces `Hⁱ(X)`. -/
  grading : ∀ X, ℕ → Submodule F (H X)
  [gradedAlgebra : ∀ X, GradedAlgebra (grading X)]
  /-- Each `Hⁱ(X)` is finite-dimensional. -/
  finiteDimensional : ∀ X i, FiniteDimensional F (grading X i)
  /-- Graded commutativity: `a b = (-1)^{ij} b a` for `a ∈ Hⁱ`, `b ∈ Hʲ`. -/
  graded_comm : ∀ X (i j : ℕ) (a b : H X), a ∈ grading X i → b ∈ grading X j →
    a * b = (-1 : F) ^ (i * j) • (b * a)
  /-- Pullback `f* : H*(Y) → H*(X)`, a homomorphism of `F`-algebras. -/
  pullback : ∀ {X Y : SmProjVariety k}, (X ⟶ Y) → (H Y →ₐ[F] H X)
  pullback_id : ∀ X, pullback (𝟙 X) = AlgHom.id F (H X)
  pullback_comp : ∀ {X Y Z : SmProjVariety k} (f : X ⟶ Y) (g : Y ⟶ Z),
    pullback (f ≫ g) = (pullback f).comp (pullback g)
  pullback_mem : ∀ {X Y : SmProjVariety k} (f : X ⟶ Y) (i : ℕ) (a : H Y),
    a ∈ grading Y i → pullback f a ∈ grading X i
  /-- The degree map `⟨ ⟩ : H*(X) → F`. -/
  degree : ∀ X, H X →ₗ[F] F
  /-- A(i): `Hⁱ(X) = 0` for `i > 2n`. -/
  grading_eq_bot : ∀ X n, HasDim X n → ∀ i, 2 * n < i → grading X i = ⊥
  /-- The degree map vanishes on `Hⁱ(X)` for `i ≠ 2n`. -/
  degree_eq_zero : ∀ X n, HasDim X n → ∀ i, i ≠ 2 * n → ∀ a ∈ grading X i, degree X a = 0
  /-- A(ii): the degree map restricts to an isomorphism (orientation) `H²ⁿ(X) ≅ F`. -/
  degree_bijective : ∀ X n, HasDim X n →
    Function.Bijective ((degree X).domRestrict (grading X (2 * n)))
  /-- A(iii): the pairing `Hⁱ(X) × H²ⁿ⁻ⁱ(X) → F`, `(a, b) ↦ ⟨a b⟩`, is non-singular.  (By graded
  commutativity, non-degeneracy on the left in every degree also gives it on the right.) -/
  poincare : ∀ X n, HasDim X n → ∀ i, i ≤ 2 * n → ∀ a ∈ grading X i,
    (∀ b ∈ grading X (2 * n - i), degree X (a * b) = 0) → a = 0
  /-- B: the Künneth map `H*(X) ⊗ H*(Y) → H*(X × Y)`, `a ⊗ b ↦ p*a · q*b`, is bijective. -/
  kunneth : ∀ {X Y Z : SmProjVariety k} (p : Z ⟶ X) (q : Z ⟶ Y), IsProductCone p q →
    Function.Bijective (TensorProduct.lift
      ((LinearMap.mul F (H Z)).compl₁₂ (pullback p).toLinearMap (pullback q).toLinearMap))
  /-- C: the cycle map `γ_X` on cycles with rational coefficients. -/
  cycleClass : ∀ X, AlgebraicCycle X.toScheme ℚ →+ H X
  /-- `γ_X` sends `Zⁱ(X)` into `H²ⁱ(X)` (Tate twists suppressed). -/
  cycleClass_mem : ∀ X (c : AlgebraicCycle X.toScheme ℚ) (i : ℕ), IsPureCodim c i →
    cycleClass X c ∈ grading X (2 * i)
  /-- C(i), `f*γ_Y = γ_X f*`: for a proper inverse image, `f*γ_Y[V] = γ_X(f*V)`. -/
  pullback_cycleClass : ∀ {X Y Z : SmProjVariety k} (f : X ⟶ Y) (p : Z ⟶ X) (q : Z ⟶ Y)
    (g : X ⟶ Z) (v : Y.toScheme) (c : AlgebraicCycle X.toScheme ℚ),
    IsProductCone p q → g ≫ p = 𝟙 X → g ≫ q = f → ProperPreimage f v →
    IsPullbackCycle f q g v c → pullback f (cycleClass Y (cycleOf v)) = cycleClass X c
  /-- C(i), `f_*γ_X = γ_Y f_*`: with `f_*` on cohomology the transpose of `f*`
  (`⟨a · f_*b⟩_Y = ⟨f*a · b⟩_X`), and `f_*` on cycles the proper push-forward
  `[Z] ↦ [k(Z) : k(f Z)] [f Z]` (zero if `dim f Z < dim Z`), i.e. `AlgebraicCycle.map` weighted
  by dimension `Order.height`. -/
  pushforward_cycleClass : ∀ {X Y : SmProjVariety k} (f : X ⟶ Y) [QuasiCompact (schemeHom f)]
    (c : AlgebraicCycle X.toScheme ℚ) (a : H Y),
    degree Y (a * cycleClass Y
        (AlgebraicCycle.map (schemeHom f) (fun x => height x) (fun y => height y) c)) =
      degree X (pullback f a * cycleClass X c)
  /-- C(ii), multiplicativity: `γ_{X×Y}(V × W) = p*γ_X(V) · q*γ_Y(W)`. -/
  cycleClass_exteriorProduct : ∀ {X Y Z : SmProjVariety k} (p : Z ⟶ X) (q : Z ⟶ Y),
    IsProductCone p q → ∀ (v : X.toScheme) (w : Y.toScheme) (c : AlgebraicCycle Z.toScheme ℚ),
    IsExteriorProductCycle p q v w c →
    cycleClass Z c = pullback p (cycleClass X (cycleOf v)) * pullback q (cycleClass Y (cycleOf w))
  /-- C(iii), non-triviality: on a point `P` (a variety of dimension `0`), `γ_P[P] = 1`. -/
  cycleClass_point : ∀ X, HasDim X 0 → ∀ x : X.toScheme, cycleClass X (cycleOf x) = 1
  /-- C(iii), normalization of the orientation: on a point `P`, `⟨1⟩_P = 1`.  With
  `cycleClass_point` this is Kleiman's "`γ_P : C*(P) = ℤ → H*(P) = K` is the canonical
  inclusion", where `H*(P)` is identified with `K` by the orientation A(ii); that is,
  `⟨γ_P[P]⟩ = 1`.

  *Why it is stated for every `X` with `HasDim X 0`.*  Each such `X` is `Spec k`, a single
  `k`-rational point, for any field `k` (algebraically closed or not).  `X` is geometrically
  integral, so it is integral; integral of dimension `0` means one point, so `X = Spec L` with
  `L` finite over `k` (`X` is of finite type).  Geometric integrality makes `L ⊗_k k̄` a domain;
  it is finite-dimensional over `k̄`, so it is a field finite over `k̄`, hence `k̄`, and
  `[L : k] = 1`.  So a disconnected `X` or a point `Spec L` with `[L : k] > 1` never occurs
  here.  Closed points of degree `[κ(y) : k] > 1` occur only as cycles on larger varieties.

  *Why it fixes the degree map of every variety.*  Without it, `degree ↦ λ • degree`
  (`λ ∈ Fˣ`) preserves all the other axioms.  With it, `pushforward_cycleClass` for the
  structure map `Y → Spec k` and a closed point `y` gives `⟨γ_Y[y]⟩_Y = [κ(y) : k]`.  This is
  the usual degree formula and is consistent with that axiom.  It is non-zero, so it
  determines `⟨ ⟩_Y` on the line `H²ⁿ(Y)`.  It is also consistent with
  `cycleClass_exteriorProduct`: `P ×_k P ≅ P`, the exterior product `[P] × [P]` is `[P]`
  (Serre multiplicity `length k = 1`), and both sides are `1`.  Every standard theory satisfies
  it (the trace on `H⁰(Spec k̄) = F` is the identity). -/
  degree_point : ∀ X, HasDim X 0 → degree X 1 = 1
  /-- Strong Lefschetz (Kleiman §1.4): for a hyperplane section `Y` of `X` and `i ≤ n = dim X`,
  `L^{n-i} : Hⁱ(X) → H²ⁿ⁻ⁱ(X)`, `a ↦ a · γ_X(Y)^{n-i}`, is bijective. -/
  hardLefschetz : ∀ X n, HasDim X n → ∀ c, IsHyperplaneSection X c → ∀ i, i ≤ n →
    (∀ a ∈ grading X i, a * cycleClass X c ^ (n - i) = 0 → a = 0) ∧
    ∀ b ∈ grading X (2 * n - i), ∃ a ∈ grading X i, a * cycleClass X c ^ (n - i) = b

attribute [instance] WeilCohomology.ring WeilCohomology.algebra WeilCohomology.gradedAlgebra

/-! ## Lefschetz operators, correspondences and the conjectures -/

namespace WeilCohomology

variable {k : Type u} [Field k] {F : Type v} [Field F] [CharZero F]
variable (H : WeilCohomology.{u, v, w} k F)

/-- The Lefschetz operator `Lʲ(a) = a · γ_X(Y)ʲ` of a hyperplane-section cycle `c = [Y]`. -/
def lefschetzOp (X : SmProjVariety k) (c : AlgebraicCycle X.toScheme ℚ) (j : ℕ) :
    H.H X →ₗ[F] H.H X :=
  LinearMap.mulRight F (H.cycleClass X c ^ j)

/-- Sanity check of the normalization C(iii): on a point `P`, `⟨γ_P[P]⟩ = 1`. -/
lemma degree_cycleClass_point (X : SmProjVariety k) (hX : HasDim X 0) (x : X.toScheme) :
    H.degree X (H.cycleClass X (cycleOf x)) = 1 := by
  rw [H.cycleClass_point X hX x, H.degree_point X hX]

lemma lefschetzOp_zero (X : SmProjVariety k) (c : AlgebraicCycle X.toScheme ℚ) (a : H.H X) :
    H.lefschetzOp X c 0 a = a := by
  simp [lefschetzOp]

/-- The primitive part `Pᵐ(X) = ker(L^{n-m+1} : Hᵐ(X) → H²ⁿ⁻ᵐ⁺²(X))` (for `m ≤ n = dim X`). -/
def primitive (X : SmProjVariety k) (n : ℕ) (c : AlgebraicCycle X.toScheme ℚ) (m : ℕ) :
    Submodule F (H.H X) :=
  H.grading X m ⊓ LinearMap.ker (H.lefschetzOp X c (n - m + 1))

/-- `φ` is the **Lefschetz operator `Λ`** of `(X, L)`: for `m ≤ n` and `a ∈ Pᵐ(X)`, `Λ a = 0`
and `Λ (Lʲ a) = L^{j-1} a` for `1 ≤ j ≤ n - m` (Kleiman 1.4.2.1, with `i₁ = max(i-n, 1)`).
The pieces `Lʲ Pᵐ`, `j ≤ n - m`, span `H*(X)` (Lefschetz decomposition, a consequence of strong
Lefschetz), so at most one linear map satisfies this.  The rule is not imposed at
`j = n - m + 1`, where `Lʲ a = 0` but `L^{j-1} a` may be non-zero (see the source's note). -/
def IsLefschetzLambda (X : SmProjVariety k) (n : ℕ) (c : AlgebraicCycle X.toScheme ℚ)
    (φ : H.H X →ₗ[F] H.H X) : Prop :=
  ∀ m, m ≤ n → ∀ a ∈ H.primitive X n c m,
    φ a = 0 ∧ ∀ j, 1 ≤ j → j ≤ n - m → φ (H.lefschetzOp X c j a) = H.lefschetzOp X c (j - 1) a

/-- The cycle `Γ` on `Z = X × X` (projections `p, q`) **induces** `φ` (Kleiman §1.3):
`φ(x) = q_*(p*x · γ(Γ))`, i.e. `⟨y · φ(x)⟩_X = ⟨q*y · p*x · γ(Γ)⟩_{X×X}` for all `x, y`.  This is
the source's `φ(x) = p_{2*}(γ_{X×X}(Γ) ∪ p_1^* x)`. -/
def IsInducedByCycle {X Z : SmProjVariety k} (p q : Z ⟶ X) (Γ : AlgebraicCycle Z.toScheme ℚ)
    (φ : H.H X →ₗ[F] H.H X) : Prop :=
  ∀ x y : H.H X,
    H.degree X (y * φ x) = H.degree Z (H.pullback q y * (H.pullback p x * H.cycleClass Z Γ))

lemma isInducedByCycle_zero {X Z : SmProjVariety k} (p q : Z ⟶ X) :
    H.IsInducedByCycle p q 0 0 := by
  intro x y
  simp

/-- A linear endomorphism of `H*(X)` is **algebraic**: it is induced by a cycle with rational
coefficients on `X × X`.  This is required for every product `X ×_k X` (all of them are
isomorphic, and `X ×_k X` is again a smooth projective geometrically integral variety). -/
def IsAlgebraicEndo (X : SmProjVariety k) (φ : H.H X →ₗ[F] H.H X) : Prop :=
  ∀ (Z : SmProjVariety k) (p q : Z ⟶ X), IsProductCone p q →
    ∃ Γ : AlgebraicCycle Z.toScheme ℚ, H.IsInducedByCycle p q Γ φ

/-- `x ∈ Aⁱ(X)`: `x` is the class of a cycle in `Zⁱ(X)` (with rational coefficients).  The set
of such classes is the `ℚ`-span of the classes of codimension-`i` subvarieties. -/
def IsAlgebraicClass (X : SmProjVariety k) (i : ℕ) (x : H.H X) : Prop :=
  ∃ z : AlgebraicCycle X.toScheme ℚ, IsPureCodim z i ∧ H.cycleClass X z = x

/-- **`B(X)`, Lefschetz type.**  For every hyperplane section of `X` (`dim X = n`), the operator
`Λ` is algebraic. -/
def ConjectureB (X : SmProjVariety k) (n : ℕ) : Prop :=
  ∀ c, IsHyperplaneSection X c →
    ∃ φ : H.H X →ₗ[F] H.H X, H.IsLefschetzLambda X n c φ ∧ H.IsAlgebraicEndo X φ

/-- **`C(X)`, Künneth type.**  For `0 ≤ m ≤ 2n`, the projector `πᵐ : H*(X) → Hᵐ(X) ⊆ H*(X)` is
algebraic. -/
def ConjectureC (X : SmProjVariety k) (n : ℕ) : Prop :=
  ∀ m, m ≤ 2 * n → H.IsAlgebraicEndo X (GradedAlgebra.proj (H.grading X) m)

/-- **`D(X)`, homological equals numerical.**  For `z ∈ Zⁱ(X)`, `γ_X(z) = 0` iff
`deg(z · z') = 0` for every `z' ∈ Zⁿ⁻ⁱ(X)`.  Here `z'` ranges over cycles meeting `z` properly,
which is equivalent by Chow's moving lemma. -/
def ConjectureD (X : SmProjVariety k) (n : ℕ) : Prop :=
  ∀ i, i ≤ n → ∀ z : AlgebraicCycle X.toScheme ℚ, IsPureCodim z i →
    (H.cycleClass X z = 0 ↔
      ∀ z' : AlgebraicCycle X.toScheme ℚ, IsPureCodim z' (n - i) → CyclesMeetProperly z z' →
        intersectionDegree X z z' = 0)

/-- **`Hdg(X)`, Hodge type.**  For every hyperplane section and `2i ≤ n`, the form
`⟨x, y⟩ = (-1)ⁱ ⟨L^{n-2i}(x y)⟩` is positive definite on `Aⁱ_prim(X) = Aⁱ(X) ∩ P²ⁱ(X)`.  That
is, `⟨x, x⟩` is a positive rational number for every non-zero `x` (which also makes the form
`ℚ`-valued, by polarization). -/
def ConjectureHdg (X : SmProjVariety k) (n : ℕ) : Prop :=
  ∀ c, IsHyperplaneSection X c → ∀ i, 2 * i ≤ n → ∀ x : H.H X,
    H.IsAlgebraicClass X i x → x ∈ H.primitive X n c (2 * i) → x ≠ 0 →
      ∃ r : ℚ, 0 < r ∧ (-1 : F) ^ i * H.degree X (H.lefschetzOp X c (n - 2 * i) (x * x)) = r

end WeilCohomology

end StandardConjectures

open StandardConjectures

universe u v w

/-- **Grothendieck's standard conjectures.**  For every field `k`, every Weil cohomology theory
`H*` on smooth projective `k`-varieties with coefficients in a field `F` of characteristic `0`,
and every smooth projective variety `X` of dimension `n`, the conjectures `B(X)`, `C(X)`, `D(X)`
and `Hdg(X)` hold.

[MathDB problem 315943](https://mathdb.com/p/315943) -/
abbrev Target : Prop :=
  ∀ (k : Type u) [Field k] (F : Type v) [Field F] [CharZero F]
    (H : WeilCohomology.{u, v, w} k F) (X : SmProjVariety k) (n : ℕ), HasDim X n →
    H.ConjectureB X n ∧ H.ConjectureC X n ∧ H.ConjectureD X n ∧ H.ConjectureHdg X n

end Problem
