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

import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.MFDeriv.Defs
import Mathlib.LinearAlgebra.Projectivization.Basic
import Mathlib.NumberTheory.Bernoulli
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.MvPolynomial.Symmetric.FundamentalTheorem
import Mathlib.Topology.CWComplex.Classical.Basic
import Mathlib.Topology.Homotopy.Equiv
import Mathlib.Topology.Homotopy.HomotopyGroup

/-!
# Novikov conjecture

- problem_id: ANovikovConjecture
- collection: authored
- question_id: authored:NovikovConjecture
- source: mathdb-lean
- source_locator: problems/316146/ANovikovConjecture.lean#Problem.Target
- track: open
- answer_shape: proof

MathDB record: [Novikov conjecture (number 316146)](https://mathdb.com/p/316146)

Source kind: open conjecture

References:
* S. C. Ferry, A. Ranicki, J. Rosenberg, *A history and survey of the Novikov conjecture*, in:
  Novikov conjectures, index theorems and rigidity I, LMS Lecture Note Ser. 226 (1995), 7–66:
  section "Higher signatures" (p. 12) and "Novikov Conjecture for `Γ`" (p. 17).
  <https://webhomes.maths.ed.ac.uk/~v1ranick/papers/history.pdf>
* A. Hatcher, *Vector bundles and K-theory*, §3.1 (Theorem 3.2 and its proof: Chern classes from
  the projective bundle) and §3.2 (Pontryagin classes).
  <https://pi.math.cornell.edu/~hatcher/VBKT/VB.pdf>

## Statement and modelling choices

For every discrete group `G`, every CW complex `B` of type `K(G, 1)`, every `x ∈ H^*(B; ℚ)`, all
closed connected oriented smooth manifolds `M`, `M'`, every continuous `f : M → B` and every
orientation-preserving homotopy equivalence `h : M' → M`,
`⟨L(M') ∪ (f ∘ h)^* x, [M']⟩ = ⟨L(M) ∪ f^* x, [M]⟩` in `ℚ`. All these objects are defined here.

* **A. Singular (co)homology** is written at the level of singular chains and cochains, because
  cup products are needed. A cohomology class is given by a cocycle, equality of classes is
  `Cohomologous`. Cochains are families over all degrees, so `x` may be inhomogeneous, and even have
  infinitely many nonzero components; this is harmless, as only degrees up to `dim M` matter in the
  pairing with `[M]`.
* **B. Orientation.** An orientation of a closed connected `n`-manifold is a generator
  `[M]` of `H_n(M; ℤ) ≅ ℤ`, given by a cycle. A nonorientable `M` has none, as `H_n(M; ℤ) = 0`.
  A map `h` preserves orientation if `h_*[M'] = [M]`.
* **C. Pontryagin classes** are `p_i(M) = (-1)^i c_{2i}(TM ⊗ ℂ)` in `H^{4i}(M; ℚ)`, with Chern
  classes defined by the projective bundle relation as in Hatcher. The fibrewise linear injection
  into `ℂ^∞` which Hatcher uses to define the tautological class is here the complexified
  derivative of an immersion `M → ℝᴺ`.
* **D. The `L`-class** is the value of Hirzebruch's polynomials, which are defined by the power
  series `√z / tanh √z`. So `L₁ = p₁/3` and `L₂ = (7p₂ - p₁²)/45`.
* **E. The conjecture.** `f` and `h` are only continuous. `G` is arbitrary, not only finitely
  presented, and `f` need not be an isomorphism on `π₁`. `M` and `M'` have the same dimension `n`,
  which is automatic for homotopy equivalent closed connected orientable manifolds. The case
  `n = 0` (a point) is allowed and harmless. `M` is connected as on the MathDB page; the survey
  does not ask for this, but the general case follows componentwise.

The cocycle representing the total Pontryagin class exists and is unique up to coboundaries (Whitney,
Leray–Hirsch); the immersion and the generator used to define it do not matter. None of this is
assumed. The higher signature does not depend on the representatives, and `Target` quantifies over
all of them.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Problem

/-! ## A. Singular chains and cochains -/

section Singular

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

/-- Singular `n`-simplices of `X`: continuous maps from the standard `n`-simplex to `X`. -/
abbrev Simplex (X : Type) [TopologicalSpace X] (n : ℕ) : Type :=
  C(stdSimplex ℝ (Fin (n + 1)), X)

/-- The composite of a singular `n`-simplex `σ` with the affine map of standard simplices sending
the vertex `i` to the vertex `θ i`. -/
def restrict {m n : ℕ} (θ : Fin (m + 1) → Fin (n + 1)) (σ : Simplex X n) : Simplex X m :=
  σ.comp ⟨stdSimplex.map θ, stdSimplex.continuous_map θ⟩

/-- The `i`-th face of a singular simplex, opposite to the vertex `i`. -/
def face {n : ℕ} (i : Fin (n + 2)) (σ : Simplex X (n + 1)) : Simplex X n :=
  restrict i.succAbove σ

/-- Integral singular `n`-chains. -/
abbrev Chain (X : Type) [TopologicalSpace X] (n : ℕ) : Type := Simplex X n →₀ ℤ

/-- The boundary of a singular chain: `∂σ = ∑ᵢ (-1)ⁱ (i-th face of σ)`. -/
def boundary {n : ℕ} (c : Chain X (n + 1)) : Chain X n :=
  ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) • c.mapDomain (face i)

/-- `c` is a cycle: its boundary is zero. Every `0`-chain is a cycle. -/
def IsCycle : {n : ℕ} → Chain X n → Prop
  | 0, _ => True
  | _ + 1, c => boundary c = 0

/-- Two chains are homologous if their difference is a boundary. -/
def Homologous {n : ℕ} (c c' : Chain X n) : Prop :=
  ∃ b : Chain X (n + 1), c - c' = boundary b

/-- The chain `f_* c`. -/
def pushforward (f : C(X, Y)) {n : ℕ} (c : Chain X n) : Chain Y n :=
  c.mapDomain fun σ => f.comp σ

/-- Singular cochains of `X` with coefficients in `A`, in all degrees at once: the component of
`φ` in degree `n` is the function `φ n` on singular `n`-simplices. -/
abbrev Cochain (X : Type) [TopologicalSpace X] (A : Type) : Type := ∀ n : ℕ, Simplex X n → A

variable {A : Type} [CommRing A]

/-- The coboundary: `(δφ)(σ) = ∑ᵢ (-1)ⁱ φ(i-th face of σ)`. It raises degrees by one. -/
def coboundary (φ : Cochain X A) : Cochain X A
  | 0, _ => 0
  | n + 1, σ => ∑ i : Fin (n + 2), (-1 : A) ^ (i : ℕ) * φ n (face i σ)

/-- `φ` is a cocycle, that is, it represents a class in `H^*(X; A)`. -/
def IsCocycle (φ : Cochain X A) : Prop := coboundary φ = 0

/-- Two cochains are cohomologous if their difference is a coboundary. -/
def Cohomologous (φ ψ : Cochain X A) : Prop := ∃ θ : Cochain X A, φ - ψ = coboundary θ

/-- The homogeneous part of degree `k` of a cochain. -/
def part (k : ℕ) (φ : Cochain X A) : Cochain X A := fun n σ => if n = k then φ n σ else 0

/-- The unit cochain: the constant `1` in degree `0`. -/
def unit : Cochain X A := fun n _ => if n = 0 then 1 else 0

/-- The cup product: `(φ ∪ ψ)(σ) = ∑_{p + q = n} φ(σ|[v₀, …, v_p]) ψ(σ|[v_p, …, v_n])` for a
singular `n`-simplex `σ`. -/
def cup (φ ψ : Cochain X A) : Cochain X A := fun n σ =>
  ∑ p : Fin (n + 1),
    φ p (restrict (fun i : Fin (p + 1) => ⟨i, by omega⟩) σ) *
      ψ (n - p) (restrict (fun i : Fin (n - p + 1) => ⟨p + i, by omega⟩) σ)

/-- The `m`-fold cup power. -/
def cupPow (φ : Cochain X A) : ℕ → Cochain X A
  | 0 => unit
  | m + 1 => cup (cupPow φ m) φ

/-- The cochain `f^* φ`. -/
def pullback (f : C(X, Y)) (φ : Cochain Y A) : Cochain X A := fun n σ => φ n (f.comp σ)

/-- The image of an integral cochain in rational cochains. -/
def toRat (φ : Cochain X ℤ) : Cochain X ℚ := fun n σ => (φ n σ : ℚ)

/-- The pairing `⟨φ, c⟩ ∈ ℚ` of a rational cochain with an integral `n`-chain. Only the
part of `φ` of degree `n` matters. -/
def pairing (φ : Cochain X ℚ) {n : ℕ} (c : Chain X n) : ℚ := c.sum fun σ a => (a : ℚ) * φ n σ

end Singular

/-! ## B. Orientations and fundamental classes -/

/-- `c` is a fundamental cycle of the closed connected `n`-manifold `M`: it is an `n`-cycle and
every `n`-cycle is homologous to `k • c` for a unique integer `k`. In other words, `[c]` is a
generator of `H_n(M; ℤ) ≅ ℤ`. The choice of its class `[M]` is an orientation of `M`. -/
def IsFundamentalCycle {M : Type} [TopologicalSpace M] {n : ℕ} (c : Chain M n) : Prop :=
  IsCycle c ∧ ∀ z : Chain M n, IsCycle z → ∃! k : ℤ, Homologous z (k • c)

/-! ## C. Pontryagin classes -/

/-- Complex projective space `ℂPᴺ⁻¹`, the space of lines through `0` in `ℂᴺ`, with the quotient
topology from `ℂᴺ ∖ {0}`. (This is the quotient which defines Mathlib's `Projectivization`.) -/
abbrev CP (N : ℕ) : Type := Quotient (projectivizationSetoid ℂ (Fin N → ℂ))

/-- `u` is an integral `2`-cocycle whose class generates `H²(ℂPᴺ⁻¹; ℤ)`. For `N ≥ 2` there are two
such classes, `c₁` of the tautological line bundle and its negative. -/
def IsHyperplaneCocycle {N : ℕ} (u : Cochain (CP N) ℤ) : Prop :=
  part 2 u = u ∧ IsCocycle u ∧
    ∀ z : Cochain (CP N) ℤ, part 2 z = z → IsCocycle z → ∃ k : ℤ, Cohomologous z (k • u)

section Pontryagin

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]

/-- `e : M → ℝᴺ` is a smooth immersion: smooth with injective derivative at every point. -/
def IsSmoothImmersion {N : ℕ} (e : M → EuclideanSpace ℝ (Fin N)) : Prop :=
  ContMDiff (𝓡 n) (𝓡 N) ∞ e ∧ ∀ x, Function.Injective (mfderiv (𝓡 n) (𝓡 N) e x)

/-- For an immersion `e : M → ℝᴺ`, the vector of `ℂᴺ` which is the image of the element
`a ⊗ 1 + b ⊗ i` of `T_xM ⊗ ℂ` under the complexification of the derivative `T_xM → ℝᴺ`. -/
def complexDeriv {N : ℕ} (e : M → EuclideanSpace ℝ (Fin N)) (x : M)
    (a b : TangentSpace (𝓡 n) x) : Fin N → ℂ := fun j =>
  let da : EuclideanSpace ℝ (Fin N) := mfderiv (𝓡 n) (𝓡 N) e x a
  let db : EuclideanSpace ℝ (Fin N) := mfderiv (𝓡 n) (𝓡 N) e x b
  (da j : ℂ) + (db j : ℂ) * Complex.I

/-- The projective bundle `P(TM ⊗ ℂ)` of complex lines in the fibres of the complexified tangent
bundle of `M`, embedded in `M × ℂPᴺ⁻¹` by means of an immersion `e : M → ℝᴺ`: the pairs `(x, ℓ)`
with `ℓ` a line in `T_xM ⊗ ℂ ⊆ ℂᴺ`. -/
abbrev ProjTangent (n : ℕ) {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] {N : ℕ} (e : M → EuclideanSpace ℝ (Fin N)) :
    Type :=
  {q : M × CP N // ∃ (a b : TangentSpace (𝓡 n) q.1) (hv : complexDeriv e q.1 a b ≠ 0),
    q.2 = Quotient.mk _ ⟨complexDeriv e q.1 a b, hv⟩}

/-- The projection `π : P(TM ⊗ ℂ) → M`. -/
def projBase {N : ℕ} (e : M → EuclideanSpace ℝ (Fin N)) : C(ProjTangent n e, M) :=
  ⟨fun q => q.1.1, by fun_prop⟩

/-- The tautological map `P(TM ⊗ ℂ) → ℂPᴺ⁻¹`, `(x, ℓ) ↦ ℓ`. -/
def projLine {N : ℕ} (e : M → EuclideanSpace ℝ (Fin N)) : C(ProjTangent n e, CP N) :=
  ⟨fun q => q.1.2, by fun_prop⟩

/-- `p = 1 + p₁ + p₂ + ⋯` is a cocycle representing the total rational Pontryagin class of the
tangent bundle of the `n`-manifold `M`, with `p_i ∈ H^{4i}(M; ℚ)` the part of degree `4i`.

By definition `p_i = (-1)^i c_{2i}(TM ⊗ ℂ)`. The Chern classes of a complex vector bundle `E` of
rank `n` are the unique classes `cⱼ`, `0 ≤ j ≤ n`, with `c₀ = 1` and
`∑ⱼ π^*(cⱼ) ∪ h^{n - j} = 0` on `P(E)`, where `h ∈ H²(P(E))` is the pullback of a fixed generator
of `H²(ℂPᴺ⁻¹; ℤ)` under a map which is linear and injective on the fibres of `E`; the other
generator changes the sign of `cⱼ` for odd `j`. For `E = TM ⊗ ℂ` the odd classes `cⱼ` vanish
rationally, and the relation becomes `∑ᵢ (-1)^i π^*(p_i) ∪ h^{n - 2i} = 0`, which does not depend
on the generator. For `4i > n` the class `p_i` is zero because `H^{4i}(M; ℚ) = 0`. -/
def IsPontryaginCocycle (n : ℕ) {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] (p : Cochain M ℚ) : Prop :=
  IsCocycle p ∧ (∀ k, ¬ 4 ∣ k → part k p = 0) ∧ part 0 p = unit ∧
    ∃ (N : ℕ) (e : M → EuclideanSpace ℝ (Fin N)) (u : Cochain (CP N) ℤ),
      IsSmoothImmersion (n := n) e ∧ IsHyperplaneCocycle u ∧
        Cohomologous
          (∑ i ∈ Finset.range (n / 2 + 1), (-1 : ℚ) ^ i •
            cup (pullback (projBase (n := n) e) (part (4 * i) p))
              (cupPow (pullback (projLine (n := n) e) (toRat u)) (n - 2 * i)))
          0

end Pontryagin

/-! ## D. The Hirzebruch `L`-class -/

/-- The coefficient `2^{2j} B_{2j} / (2j)!` of `z^j` in the power series
`√z / tanh √z = 1 + z/3 - z²/45 + ⋯`. -/
def lCoeff (j : ℕ) : ℚ := 2 ^ (2 * j) * bernoulli (2 * j) / (2 * j).factorial

/-- The part of degree `k` of `∏ᵢ Q(zᵢ)`, for `Q(z) = √z / tanh √z` and `k` variables `zᵢ` of
degree one. (Terms of `Q` of degree larger than `k` do not contribute.) -/
def lSymmetric (k : ℕ) : MvPolynomial (Fin k) ℚ :=
  MvPolynomial.homogeneousComponent k
    (∏ i : Fin k, ∑ j ∈ Finset.range (k + 1), MvPolynomial.C (lCoeff j) * MvPolynomial.X i ^ j)

/-- `lSymmetric k` is a symmetric polynomial. -/
lemma lSymmetric_isSymmetric (k : ℕ) : (lSymmetric k).IsSymmetric := by
  intro s
  rw [lSymmetric, MvPolynomial.rename_homogeneousComponent]
  congr 1
  simp only [map_prod, map_sum, map_mul, map_pow, MvPolynomial.rename_C, MvPolynomial.rename_X]
  exact Fintype.prod_equiv s _ _ fun _ => rfl

/-- Hirzebruch's polynomial `L_k(p₁, …, p_k)`, with the variable `X i` standing for `p_{i+1}`: the
unique polynomial which gives `lSymmetric k` when `p_i` is replaced by the `i`-th elementary
symmetric polynomial in the variables `z₁, …, z_k`. -/
def lPolynomial (k : ℕ) : MvPolynomial (Fin k) ℚ :=
  (MvPolynomial.esymmAlgEquiv (Fin k) ℚ (Fintype.card_fin k)).symm
    ⟨lSymmetric k, lSymmetric_isSymmetric k⟩

section LClass

variable {X : Type} [TopologicalSpace X]

/-- The value of a polynomial `P(p₁, …, p_k)` at the parts `p_i` of degree `4i` of a cocycle `p`,
with products given by the cup product. (Classes of even degree commute, so the order of the
factors does not affect the cohomology class.) -/
def evalPolynomial {k : ℕ} (P : MvPolynomial (Fin k) ℚ) (p : Cochain X ℚ) : Cochain X ℚ :=
  ∑ m ∈ P.support, P.coeff m •
    (List.ofFn fun i : Fin k => cupPow (part (4 * (i + 1)) p) (m i)).foldr cup unit

/-- The total `L`-class `L = ∑_k L_k(p₁, …, p_k)` for `p = 1 + p₁ + p₂ + ⋯`. The summand `L_k` has
degree `4k`. -/
def lClass (p : Cochain X ℚ) : Cochain X ℚ := fun d σ =>
  ∑ k ∈ Finset.range (d + 1), evalPolynomial (lPolynomial k) p d σ

end LClass

/-! ## E. The conjecture -/

/-- `B` is a classifying space of the discrete group `G`: a CW complex of type `K(G, 1)`, that is,
a path connected CW complex with fundamental group `G` and trivial higher homotopy groups. -/
def IsClassifyingSpace (G : Type) [Group G] (B : Type) [TopologicalSpace B] : Prop :=
  T2Space B ∧ Nonempty (Topology.CWComplex (Set.univ : Set B)) ∧ PathConnectedSpace B ∧
    ∀ b : B, Nonempty (FundamentalGroup B b ≃* G) ∧
      ∀ m, 2 ≤ m → Subsingleton (HomotopyGroup.Pi m B b)

/-- The higher signature `sign_x(M, f) = ⟨L(M) ∪ f^* x, [M]⟩ ∈ ℚ`, where `p` represents the total
Pontryagin class of `M` and `c` represents the fundamental class `[M]`. -/
def higherSignature {M B : Type} [TopologicalSpace M] [TopologicalSpace B] {n : ℕ}
    (p : Cochain M ℚ) (c : Chain M n) (f : C(M, B)) (x : Cochain B ℚ) : ℚ :=
  pairing (cup (lClass p) (pullback f x)) c

/-- **The Novikov conjecture.** For every discrete group `G` and every `x ∈ H^*(BG; ℚ)` the higher
signature `sign_x(M, f) = ⟨L(M) ∪ f^* x, [M]⟩` is an oriented homotopy invariant: if `M` and `M'`
are closed connected oriented smooth manifolds, `f : M → BG` is continuous, and `h : M' → M` is an
orientation-preserving homotopy equivalence, then `sign_x(M', f ∘ h) = sign_x(M, f)`.

[MathDB problem 316146](https://mathdb.com/p/316146) -/
abbrev Target : Prop :=
  ∀ (G : Type) [Group G] (B : Type) [TopologicalSpace B], IsClassifyingSpace G B →
  ∀ x : Cochain B ℚ, IsCocycle x →
  ∀ (n : ℕ)
    (M : Type) [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    (M' : Type) [TopologicalSpace M'] [T2Space M'] [CompactSpace M'] [ConnectedSpace M']
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M'] [IsManifold (𝓡 n) ∞ M']
    (c : Chain M n) (c' : Chain M' n), IsFundamentalCycle c → IsFundamentalCycle c' →
  ∀ (p : Cochain M ℚ) (p' : Cochain M' ℚ),
    IsPontryaginCocycle n p → IsPontryaginCocycle n p' →
  ∀ (f : C(M, B)) (h : ContinuousMap.HomotopyEquiv M' M),
    Homologous (pushforward h.toFun c') c →
      higherSignature p' c' (f.comp h.toFun) x = higherSignature p c f x

end Problem
