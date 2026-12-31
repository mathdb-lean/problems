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

import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.AlgebraicGeometry.OrderOfVanishing
import Mathlib.Data.Real.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.RingTheory.Kaehler.Basic
import Mathlib.Topology.KrullDimension

/-!
# Termination of flips

- problem_id: ATerminationOfFlips
- collection: authored
- question_id: authored:TerminationOfFlips
- source: mathdb-lean
- source_locator: problems/394012/ATerminationOfFlips.lean#Problem.Target
- track: open
- answer_shape: proof

MathDB record: [Termination of flips (number 394012)](https://mathdb.com/p/394012)

Source kind: open conjecture

References:
* C. Birkar, P. Cascini, C. D. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*, J. Amer. Math. Soc. 23 (2010), 405–468, arXiv:math/0610203: section 3.1
  (`ℝ`-divisors, relative ampleness, klt pairs) and Definition 3.10.1 (flips).
  <https://arxiv.org/abs/math/0610203>
* C. Birkar, *ACC for log canonical thresholds and termination of log flips*,
  arXiv:math/0502116: Conjecture 1.1 (termination, there for lc pairs).
  <https://arxiv.org/abs/math/0502116>

## Statement and modelling choices

Let `k` be an algebraically closed field of characteristic `0`, `S` a variety over `k`, and
`(X₀, B₀)` a `ℚ`-factorial klt pair, projective over `S`, where `B₀` is an effective `ℝ`-divisor.
There is no infinite sequence `X₀ ⇢ X₁ ⇢ X₂ ⇢ ⋯` of `(K_{Xᵢ} + Bᵢ)`-flips over `S`. The dimension
is arbitrary. This is the klt conjecture stated on the MathDB page, not its variant for dlt or lc
pairs.

* **A. Divisors.** Varieties are schemes, and prime divisors are points of codimension one.
  Orders of vanishing are Mathlib's `Scheme.ord`. Coefficients are real. On a normal variety a
  divisor is Cartier if it is locally principal, and `ℝ`-Cartier if locally it is a real
  combination of principal divisors; as divisors have finitely many components, this is the same
  as being an `ℝ`-combination of Cartier divisors.
* **B. The canonical divisor** is the divisor of a nonzero rational top form `dt₁ ∧ ⋯ ∧ dtₙ`. It
  is unique up to linear equivalence, and every condition below is invariant under this.
* **C. Klt.** All coefficients of `B_Y` are `< 1`, for every normal variety `Y` with a proper
  birational morphism `f : Y → X`. The page uses only log resolutions; by Hironaka's theorem this
  is the same condition.
* **D. Relative ampleness** is that of the invertible sheaf `𝒪(D)` (Stacks 01VH, 01PS). A morphism
  is projective if it is proper and has a relatively ample Cartier divisor (as in EGA). An
  `ℝ`-divisor is relatively ample if it is a positive real combination of relatively ample Cartier
  divisors; BCHM allow in addition an `ℝ`-linear equivalence, which can be absorbed in the sum.
* **E. Relative Picard number one** is defined with intersection numbers of Cartier divisors with
  contracted curves.
* **F. Flips.** `φ : X → Z` is the contraction of a `(K_X + B)`-negative extremal ray of
  `NE(X/S)`. By the contraction theorem this means: `φ` is projective with connected fibres, `Z`
  is projective over `S`, `-(K_X + B)` is `φ`-ample and `ρ(X/Z) = 1`. This is the form used here
  and, except for the projectivity of `Z` over `S`, in BCHM, Definition 3.10.1. An isomorphism is
  never a flipping contraction because then `ρ(X/Z) = 0`.

That later pairs `(Xᵢ, Bᵢ)` are again `ℚ`-factorial, klt and projective over `S` is a theorem, so
these conditions are imposed on `(X₀, B₀)` only.
-/

open AlgebraicGeometry CategoryTheory

noncomputable section

namespace Problem

/-! ## A. Varieties and divisors -/

/-- `s : X ⟶ Spec k` makes the integral scheme `X` a variety over `k`: it is separated and of
finite type. -/
def IsVariety {k : Type} [Field k] {X : Scheme.{0}} (s : X ⟶ Spec (.of k)) : Prop :=
  IsSeparated s ∧ LocallyOfFiniteType s ∧ QuasiCompact s

/-- `X` is normal: its local rings are integrally closed domains. -/
def IsNormalScheme (X : Scheme.{0}) [IsIntegral X] : Prop :=
  ∀ x : X, IsIntegrallyClosed (X.presheaf.stalk x)

/-- The prime divisors of `X`, given by their generic points: the points of codimension one. -/
abbrev PrimeDivisor (X : Scheme.{0}) : Type := {x : X // Order.coheight x = 1}

/-- `ℝ`-divisors: finite real combinations of prime divisors. -/
abbrev RDivisor (X : Scheme.{0}) : Type := PrimeDivisor X →₀ ℝ

section Divisors

variable {X : Scheme.{0}} [IsIntegral X] [IsLocallyNoetherian X]

/-- `D` is a Cartier divisor: near every point it is the divisor of a rational function. -/
def IsCartier (D : RDivisor X) : Prop :=
  ∀ x : X, ∃ U : X.Opens, x ∈ U ∧ ∃ g : X.functionField, g ≠ 0 ∧
    ∀ y : PrimeDivisor X, y.1 ∈ U → D y = Scheme.ord g y.1

/-- The order at the codimension one point `y` of the formal product `∏ g ^ r_g` of rational
functions with real exponents, i.e. the real number `∑ r_g ord_y(g)`. -/
def realOrd (l : X.functionField →₀ ℝ) (y : X) : ℝ := l.sum fun g r => r * Scheme.ord g y

/-- `l` is a real local equation of the `ℝ`-divisor `D` at the point `x`: if `l = ∏ g ^ r_g` then
`D = ∑ r_g div(g)` near `x`. -/
def IsLocalEquation (D : RDivisor X) (x : X) (l : X.functionField →₀ ℝ) : Prop :=
  ∃ U : X.Opens, x ∈ U ∧ ∀ y : PrimeDivisor X, y.1 ∈ U → D y = realOrd l y.1

/-- `D` is an `ℝ`-Cartier divisor. -/
def IsRCartier (D : RDivisor X) : Prop := ∀ x : X, ∃ l, IsLocalEquation D x l

variable (X) in
/-- `X` is `ℚ`-factorial: every Weil divisor with integral coefficients has a positive multiple
which is Cartier. -/
def IsQFactorial : Prop :=
  ∀ D : RDivisor X, (∀ y, ∃ n : ℤ, D y = n) → ∃ m : ℕ, 0 < m ∧ IsCartier (m • D)

end Divisors

/-! ## B. Canonical divisors -/

section Canonical

variable {k : Type} [Field k] {X : Scheme.{0}}

/-- The homomorphism from `k` to the local ring of the `k`-scheme `X` at `x`. -/
def scalars (s : X ⟶ Spec (.of k)) (x : X) : k →+* X.presheaf.stalk x :=
  ((Scheme.ΓSpecIso (.of k)).inv ≫ s.appTop ≫ X.presheaf.germ ⊤ x trivial).hom

variable [IsIntegral X]

/-- `dt₁ ∧ ⋯ ∧ dtₙ` is a nonzero rational differential form of top degree on `X`: the `dtᵢ` form
a basis of the differentials of the function field over `k`. In particular `n = dim X`. -/
def IsTopForm (s : X ⟶ Spec (.of k)) {n : ℕ} (t : Fin n → X.functionField) : Prop :=
  letI : Algebra k X.functionField := (scalars s (genericPoint X)).toAlgebra
  LinearIndependent X.functionField (fun i => KaehlerDifferential.D k X.functionField (t i)) ∧
    Submodule.span X.functionField
      (Set.range fun i => KaehlerDifferential.D k X.functionField (t i)) = ⊤

variable [IsLocallyNoetherian X]

/-- `m` is the order of vanishing of the form `dt₁ ∧ ⋯ ∧ dtₙ` at the codimension one point `x` of
`X`. If `da₁, …, daₙ` is a basis of the differentials of the local ring at `x`, and
`dtᵢ = ∑ⱼ Jᵢⱼ daⱼ`, then `dt₁ ∧ ⋯ ∧ dtₙ = det J · da₁ ∧ ⋯ ∧ daₙ`, and `m = ord_x(det J)`. Such a
basis exists if `X` is a normal variety in characteristic `0`, because the local ring at `x` is
then smooth over `k`, and `m` does not depend on it. -/
def IsFormOrder (s : X ⟶ Spec (.of k)) {n : ℕ} (t : Fin n → X.functionField) (x : X)
    (m : ℤ) : Prop :=
  letI : Algebra k X.functionField := (scalars s (genericPoint X)).toAlgebra
  letI : Algebra k (X.presheaf.stalk x) := (scalars s x).toAlgebra
  ∃ (a : Fin n → X.presheaf.stalk x) (J : Matrix (Fin n) (Fin n) X.functionField),
    LinearIndependent (X.presheaf.stalk x)
      (fun j => KaehlerDifferential.D k (X.presheaf.stalk x) (a j)) ∧
    Submodule.span (X.presheaf.stalk x)
      (Set.range fun j => KaehlerDifferential.D k (X.presheaf.stalk x) (a j)) = ⊤ ∧
    (∀ i, KaehlerDifferential.D k X.functionField (t i) = ∑ j, J i j •
      KaehlerDifferential.D k X.functionField
        (algebraMap (X.presheaf.stalk x) X.functionField (a j))) ∧
    m = Scheme.ord J.det x

/-- `K` is the canonical divisor `div(dt₁ ∧ ⋯ ∧ dtₙ)` of `X`. -/
def IsCanonicalDivisor (s : X ⟶ Spec (.of k)) {n : ℕ} (t : Fin n → X.functionField)
    (K : RDivisor X) : Prop :=
  IsTopForm s t ∧ ∀ y : PrimeDivisor X, ∃ m : ℤ, IsFormOrder s t y.1 m ∧ K y = m

end Canonical

/-! ## C. Birational morphisms and klt pairs -/

/-- `f` is an isomorphism over a nonempty open subset of its target. For integral schemes this
says that `f` is birational. -/
def IsBirational {Y X : Scheme.{0}} (f : Y ⟶ X) : Prop :=
  ∃ U : X.Opens, (U : Set X).Nonempty ∧ IsIso (f ∣_ U)

/-- The homomorphism of function fields `f^*` induced by a morphism `f` which maps the generic
point to the generic point. -/
def pullbackFunction {Y X : Scheme.{0}} [IsIntegral Y] [IsIntegral X] (f : Y ⟶ X)
    (h : f (genericPoint Y) = genericPoint X) : X.functionField →+* Y.functionField :=
  (X.presheaf.stalkSpecializes (specializes_of_eq h) ≫ f.stalkMap (genericPoint Y)).hom

/-- The pair `(X, B)` is klt: `K_X + B` is `ℝ`-Cartier and for every normal variety `Y` and every
proper birational morphism `f : Y → X`, all coefficients of the divisor `B_Y` defined by
`K_Y + B_Y = f^*(K_X + B)` are `< 1`. Here `K_X = div ω` and `K_Y = div f^*ω` for the same form
`ω = dt₁ ∧ ⋯ ∧ dtₙ`; the coefficient of `f^*(K_X + B)` at `y` is the order at `y` of the pullback
of a real local equation `l` of `K_X + B` at `f(y)`, and `m` is the coefficient of `K_Y`. Taking
`f` to be the identity shows that the coefficients of `B` are `< 1`. -/
def IsKlt {k : Type} [Field k] {X : Scheme.{0}} [IsIntegral X] [IsLocallyNoetherian X]
    (s : X ⟶ Spec (.of k)) (B : RDivisor X) : Prop :=
  ∃ (n : ℕ) (t : Fin n → X.functionField) (K : RDivisor X),
    IsCanonicalDivisor s t K ∧ IsRCartier (K + B) ∧
      ∀ (Y : Scheme.{0}) [IsIntegral Y] [IsLocallyNoetherian Y] (f : Y ⟶ X)
        (h : f (genericPoint Y) = genericPoint X),
        IsNormalScheme Y → IsProper f → IsBirational f →
        ∀ (y : PrimeDivisor Y) (l : X.functionField →₀ ℝ) (m : ℤ),
          IsLocalEquation (K + B) (f y.1) l →
          IsFormOrder (f ≫ s) (fun i => pullbackFunction f h (t i)) y.1 m →
            realOrd (l.mapDomain (pullbackFunction f h)) y.1 - m < 1

/-! ## D. Relative ampleness -/

section Ample

variable {X Z : Scheme.{0}} [IsIntegral X] [IsLocallyNoetherian X]

/-- The Cartier divisor `D` on the normal variety `X` is ample over `Z`, for `f : X → Z`: for
every affine open `V ⊆ Z`, the open set `f⁻¹(V)` is covered by affine open sets `W` which are the
nonvanishing loci of sections `g ∈ H⁰(f⁻¹(V), 𝒪(mD))` with `m ≥ 1`. Such a section is a rational
function `g` with `div(g) + mD ≥ 0` on `f⁻¹(V)`, and its nonvanishing locus is the complement of
the support of the divisor `div(g) + mD`. -/
def IsAmpleCartier (f : X ⟶ Z) (D : RDivisor X) : Prop :=
  IsCartier D ∧ ∀ V : Z.Opens, IsAffineOpen V → ∀ x : X, f x ∈ V →
    ∃ (m : ℕ) (g : X.functionField), 0 < m ∧ g ≠ 0 ∧
      (∀ y : PrimeDivisor X, f y.1 ∈ V → 0 ≤ Scheme.ord g y.1 + m * D y) ∧
      ∃ W : X.Opens, IsAffineOpen W ∧ x ∈ W ∧ ∀ w : X, w ∈ W ↔
        f w ∈ V ∧ ∀ y : PrimeDivisor X, y.1 ⤳ w → Scheme.ord g y.1 + m * D y = 0

/-- The `ℝ`-divisor `D` is ample over `Z`: it is a linear combination, with positive real
coefficients, of Cartier divisors which are ample over `Z`. -/
def IsAmple (f : X ⟶ Z) (D : RDivisor X) : Prop :=
  ∃ (N : ℕ) (a : Fin N → ℝ) (A : Fin N → RDivisor X), 0 < N ∧ (∀ i, 0 < a i) ∧
    (∀ i, IsAmpleCartier f (A i)) ∧ D = ∑ i, a i • A i

/-- The morphism `f` from a normal variety `X` is projective: it is proper and there is a Cartier
divisor on `X` which is ample over `Z`. -/
def IsProjective (f : X ⟶ Z) : Prop := IsProper f ∧ ∃ H : RDivisor X, IsAmpleCartier f H

end Ample

/-! ## E. The relative Picard number -/

section Picard

variable {X Z C : Scheme.{0}} [IsIntegral X] [IsLocallyNoetherian X] [IsIntegral C]
  [IsLocallyNoetherian C]

/-- The integral scheme `C`, embedded in `X` by `ν`, is a curve contracted to a point by `φ`. -/
def IsContractedCurve (φ : X ⟶ Z) (ν : C ⟶ X) : Prop :=
  IsClosedImmersion ν ∧ topologicalKrullDim C = 1 ∧ ∃ z : Z, ∀ c : C, φ (ν c) = z

/-- `m` is the intersection number `D · C` of the Cartier divisor `D` on the normal variety `X`
with the complete curve `ν : C → X`, i.e. the degree of the line bundle `ν^* 𝒪(D)`.

Choose a rational function `g` on `X` such that the support of `D' = D + div(g)` does not contain
`C`. For every `c ∈ C`, a local equation of `D'` at `ν(c)` is then a unit `u c` of the local ring
of `X` at the generic point of `C`, and `m = ∑_c ord_c(u c|_C)`. (The residue fields of closed
points are `k`, which is algebraically closed.) -/
def IsIntersectionNumber (D : RDivisor X) (ν : C ⟶ X) (m : ℤ) : Prop :=
  ∃ (g : X.functionField) (u : C → (X.presheaf.stalk (ν (genericPoint C)))ˣ), g ≠ 0 ∧
    (∀ c : C, ∃ U : X.Opens, ν c ∈ U ∧ ∀ y : PrimeDivisor X, y.1 ∈ U →
      D y + Scheme.ord g y.1 =
        Scheme.ord (algebraMap (X.presheaf.stalk (ν (genericPoint C))) X.functionField (u c))
          y.1) ∧
    m = ∑ᶠ c : C, Scheme.ord (X := C) ((ν.stalkMap (genericPoint C)).hom (u c)) c

/-- The Cartier divisor `D` is numerically trivial over `Z`: `D · C = 0` for every curve `C`
contracted by `φ`. -/
def IsNumericallyTrivial (φ : X ⟶ Z) (D : RDivisor X) : Prop :=
  ∀ (C : Scheme.{0}) [IsIntegral C] [IsLocallyNoetherian C] (ν : C ⟶ X),
    IsContractedCurve φ ν → IsIntersectionNumber D ν 0

/-- The relative Picard number `ρ(X/Z)` is one: the group of Cartier divisors modulo numerical
equivalence over `Z` has rank one. That is, some Cartier divisor is not numerically trivial over
`Z`, and any two Cartier divisors satisfy a nontrivial integral linear relation up to numerical
equivalence over `Z`. (The group is torsion free.) -/
def HasPicardNumberOne (φ : X ⟶ Z) : Prop :=
  (∃ D : RDivisor X, IsCartier D ∧ ¬ IsNumericallyTrivial φ D) ∧
    ∀ D D' : RDivisor X, IsCartier D → IsCartier D' →
      ∃ a b : ℤ, (a ≠ 0 ∨ b ≠ 0) ∧ IsNumericallyTrivial φ (a • D + b • D')

end Picard

/-! ## F. Flips and the conjecture -/

/-- The proper birational morphism `φ : X → Z` of normal varieties is small, i.e. an isomorphism
in codimension one: no prime divisor of `X` is mapped to a subset of codimension `≥ 2`. -/
def IsSmall {X Z : Scheme.{0}} (φ : X ⟶ Z) : Prop :=
  ∀ y : PrimeDivisor X, Order.coheight (φ y.1) = 1

/-- The diagram `X —φ→ Z ←φ'— X'` over `S`, with structure morphisms `p`, `q`, `p'`, is a
`(K_X + B)`-flip over `S`, and `B'` is the strict transform of `B`. Here `X`, `Z` and `X'` are
assumed to be normal varieties and `S` a variety. -/
structure IsFlip {k : Type} [Field k] {S X Z X' : Scheme.{0}} [IsIntegral X]
    [IsLocallyNoetherian X] [IsIntegral Z] [IsLocallyNoetherian Z] [IsIntegral X']
    [IsLocallyNoetherian X'] (s : S ⟶ Spec (.of k)) (p : X ⟶ S) (q : Z ⟶ S) (p' : X' ⟶ S)
    (φ : X ⟶ Z) (φ' : X' ⟶ Z) (B : RDivisor X) (B' : RDivisor X') : Prop where
  /-- `φ` is a morphism over `S`. -/
  over : φ ≫ q = p
  /-- `φ'` is a morphism over `S`. -/
  over' : φ' ≫ q = p'
  /-- `Z` is projective over `S`. -/
  projective_base : IsProjective q
  /-- `φ` is projective. -/
  projective : IsProjective φ
  /-- `φ` is birational. -/
  birational : IsBirational φ
  /-- `φ` is small. -/
  small : IsSmall φ
  /-- `ρ(X/Z) = 1`. -/
  picard : HasPicardNumberOne φ
  /-- `-(K_X + B)` is ample over `Z`. -/
  negative : ∃ (n : ℕ) (t : Fin n → X.functionField) (K : RDivisor X),
    IsCanonicalDivisor (p ≫ s) t K ∧ IsAmple φ (-(K + B))
  /-- `φ'` is projective. -/
  projective' : IsProjective φ'
  /-- `φ'` is birational. -/
  birational' : IsBirational φ'
  /-- `φ'` is small. -/
  small' : IsSmall φ'
  /-- `K_{X'} + B'` is ample over `Z`. -/
  positive : ∃ (n : ℕ) (t : Fin n → X'.functionField) (K' : RDivisor X'),
    IsCanonicalDivisor (p' ≫ s) t K' ∧ IsAmple φ' (K' + B')
  /-- `B'` is the strict transform of `B`: as `φ` and `φ'` are small, the prime divisors of `X`
  and of `X'` correspond to those of `Z`. -/
  strict_transform : ∀ (y : PrimeDivisor X) (y' : PrimeDivisor X'), φ y.1 = φ' y'.1 → B' y' = B y

/-- **Termination of flips.** Let `S` be a variety over an algebraically closed field `k` of
characteristic `0`, and let `(X₀, B₀)` be a `ℚ`-factorial klt pair, projective over `S`, with `B₀`
an effective `ℝ`-divisor. Then there is no infinite sequence
`(X₀, B₀) ⇢ (X₁, B₁) ⇢ (X₂, B₂) ⇢ ⋯` of `(K_{Xᵢ} + Bᵢ)`-flips `Xᵢ → Zᵢ ← Xᵢ₊₁` over `S`.

[MathDB problem 394012](https://mathdb.com/p/394012) -/
abbrev Target : Prop :=
  ∀ (k : Type) [Field k] [IsAlgClosed k] [CharZero k]
    (S : Scheme.{0}) [IsIntegral S] (s : S ⟶ Spec (.of k)), IsVariety s →
  ∀ (X Z : ℕ → Scheme.{0}) [∀ i, IsIntegral (X i)] [∀ i, IsLocallyNoetherian (X i)]
    [∀ i, IsIntegral (Z i)] [∀ i, IsLocallyNoetherian (Z i)],
    (∀ i, IsNormalScheme (X i)) → (∀ i, IsNormalScheme (Z i)) →
  ∀ (p : ∀ i, X i ⟶ S) (q : ∀ i, Z i ⟶ S) (φ : ∀ i, X i ⟶ Z i) (φ' : ∀ i, X (i + 1) ⟶ Z i)
    (B : ∀ i, RDivisor (X i)),
    IsProjective (p 0) → IsQFactorial (X 0) → (∀ y, 0 ≤ B 0 y) → IsKlt (p 0 ≫ s) (B 0) →
      ¬ ∀ i, IsFlip s (p i) (q i) (p (i + 1)) (φ i) (φ' i) (B i) (B (i + 1))

end Problem
