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

import Mathlib.AlgebraicTopology.SingularSet
import Mathlib.Analysis.Calculus.DifferentialForm.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Geometry.Convex.ConvexSpace.Defs
import Mathlib.Geometry.Manifold.ContMDiff.Defs
import Mathlib.Geometry.Manifold.MFDeriv.Defs
import Mathlib.LinearAlgebra.Projectivization.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-!
# Every Hodge class is absolute Hodge

- problem_id: AHodgeClassesAbsolute
- collection: authored
- question_id: authored:HodgeClassesAbsolute
- source: mathdb-lean
- source_locator: problems/370916/AHodgeClassesAbsolute.lean#Problem.Target
- track: open
- answer_shape: proof

MathDB record: [problem 370916](https://mathdb.com/p/370916)

Source kind: open question (P. Deligne). Definition of absolute Hodge classes as in P. Deligne
(notes by J. S. Milne), "Hodge cycles on abelian varieties", §2, with the group `Aut(ℂ)`.

## The statement

Let `X` be a non-singular complex projective variety and `x ∈ H^{2p}(X(ℂ); ℚ)` a Hodge class. For
`σ ∈ Aut(ℂ)` let `X^σ` be the conjugate variety. Applying `σ` gives semilinear isomorphisms

  `H_dR^{2p}(X/ℂ)(p) → H_dR^{2p}(X^σ/ℂ)(p)` and `H_ét^{2p}(X, 𝔸_f(p)) → H_ét^{2p}(X^σ, 𝔸_f(p))`.

The class `x` is *absolute Hodge* if for every `σ` the images of its de Rham and étale components
are the components of one rational Hodge class `x'` on `X^σ`. The statement says that every Hodge
class is absolute Hodge.

## How the objects are defined

Mathlib has no algebraic de Rham cohomology of varieties, no étale cohomology with coefficients in
`𝔸_f(p)`, and no comparison isomorphisms. Here the action of `σ` on classes is described on explicit
representatives, on the Čech nerve of an algebraic étale cover `U → X` with `U` affine.

* **A. Simplicial (co)chains.** Singular cohomology of a space.
* **C. Differential forms.** Smooth forms, type `(p,q)`, integration, Hodge classes.
* **D. Projective varieties.** The Zariski topology on `ℙ^N(ℂ)` and projective embeddings.
* **E. Étale covers.** `U ⊆ ℂ^r` is given by polynomial equations and `U → X ⊆ ℙᴺ` by polynomial
  homogeneous coordinates. Applying `σ` to all coefficients gives `U^σ → X^σ`.
* **F. Comparison.** A singular cochain on `X(ℂ)` and a family of cochains on the Čech nerve
  represent the same class if they differ by a total coboundary of the Čech double complex.
* **G. De Rham component.** A class is represented by algebraic (polynomial) forms on the nerve,
  compared with singular cochains by integration; `σ` acts on coefficients.
* **H. Étale component.** A class modulo `m` is represented by a locally constant `ℤ/m`-valued
  function on the nerve; `σ` acts on points and, by the cyclotomic character, on `μ_m^{⊗p}`.
* **I. Absolute Hodge classes and the statement.**

## Theorems behind the definitions

The following classical theorems are *not* assumed anywhere in the code. They are the reason why
the conditions in F, G and H express the usual definitions.

* Cohomological descent for surjective local homeomorphisms, and de Rham's theorem.
* Grothendieck, "On the de Rham cohomology of algebraic varieties": algebraic de Rham cohomology of
  a smooth complex variety is its singular cohomology with complex coefficients, by integration.
* Artin, SGA 4, Exposé XI: étale and singular cohomology with finite coefficients agree.
* Artin, "On the joins of Hensel rings": on a quasi-projective variety, étale cohomology is Čech
  cohomology, so every class is given by a Čech cocycle on one étale cover.
-/

open CategoryTheory Simplicial Manifold ContDiff Topology Convexity

noncomputable section

namespace Problem

/-! ## A. Chains and cochains of a simplicial set -/

namespace SSet

universe u

variable (K : SSet.{u})

/-- The integral `m`-chains of a simplicial set `K`: finitely supported `ℤ`-linear combinations
of `m`-simplices. -/
abbrev Chains (m : ℕ) : Type u := K _⦋m⦌ →₀ ℤ

/-- The simplicial boundary `∂ σ = ∑ᵢ (-1)ⁱ dᵢ σ` on integral chains. -/
def chainBoundary (m : ℕ) : Chains K (m + 1) →ₗ[ℤ] Chains K m :=
  Finsupp.linearCombination ℤ fun σ =>
    ∑ i : Fin (m + 2), ((-1 : ℤ) ^ (i : ℕ)) • Finsupp.single (K.δ i σ) (1 : ℤ)

/-- A chain is a cycle if its boundary vanishes (every `0`-chain is a cycle). -/
def IsCycle {m : ℕ} (z : Chains K m) : Prop :=
  match m, z with
  | 0, _ => True
  | m + 1, z => chainBoundary K m z = 0

variable (R : Type*) [CommRing R]

/-- The `m`-cochains of `K` with coefficients in `R`: arbitrary functions on `m`-simplices. -/
abbrev Cochains (m : ℕ) : Type _ := K _⦋m⦌ → R

/-- The simplicial coboundary `(δ c)(σ) = ∑ᵢ (-1)ⁱ c(dᵢ σ)`. -/
def coboundary (m : ℕ) : Cochains K R m →ₗ[R] Cochains K R (m + 1) where
  toFun c σ := ∑ i : Fin (m + 2), (-1 : R) ^ (i : ℕ) * c (K.δ i σ)
  map_add' c c' := by
    funext σ
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' r c := by
    funext σ
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring

/-- The `m`-cocycles: cochains with vanishing coboundary. -/
def cocycles (m : ℕ) : Submodule R (Cochains K R m) := LinearMap.ker (coboundary K R m)

/-- The `m`-coboundaries, as a submodule of the `m`-cocycles (zero in degree `0`). -/
def coboundaries (m : ℕ) : Submodule R (cocycles K R m) :=
  match m with
  | 0 => ⊥
  | m + 1 => (LinearMap.range (coboundary K R m)).comap (cocycles K R (m + 1)).subtype

/-- The `m`-th cohomology `Hᵐ(K; R)` = cocycles modulo coboundaries. -/
abbrev Cohomology (m : ℕ) : Type _ := cocycles K R m ⧸ coboundaries K R m

variable {K R}

/-- The Kronecker pairing `⟨c, z⟩ = ∑_σ z(σ) c(σ)` of a cochain with an integral chain. -/
def Cochains.eval {m : ℕ} (c : Cochains K R m) (z : Chains K m) : R :=
  z.sum fun σ a => (a : R) * c σ

/-! ### Sanity checks for part A -/

lemma Cochains.eval_single {m : ℕ} (c : Cochains K R m) (σ : K _⦋m⦌) (a : ℤ) :
    c.eval (Finsupp.single σ a) = (a : R) * c σ := by
  simp [Cochains.eval]

lemma Cochains.eval_add_chain {m : ℕ} (c : Cochains K R m) (z z' : Chains K m) :
    c.eval (z + z') = c.eval z + c.eval z' := by
  unfold Cochains.eval
  rw [Finsupp.sum_add_index'] <;> simp [add_mul]

/-- Kronecker duality between `δ` and `∂`: `⟨δ c, z⟩ = ⟨c, ∂ z⟩`. -/
lemma Cochains.eval_coboundary {m : ℕ} (c : Cochains K R m) (z : Chains K (m + 1)) :
    (coboundary K R m c).eval z = c.eval (chainBoundary K m z) := by
  induction z using Finsupp.induction_linear with
  | zero => simp [Cochains.eval]
  | add z z' hz hz' =>
    rw [Cochains.eval_add_chain, hz, hz', map_add, Cochains.eval_add_chain]
  | single σ a =>
    rw [Cochains.eval_single]
    simp only [chainBoundary, Finsupp.linearCombination_single, Finset.smul_sum,
      Finsupp.smul_single, smul_eq_mul, mul_one]
    unfold Cochains.eval
    rw [← Finsupp.sum_finsetSum_index (by simp) (by intros; simp [add_mul])]
    simp only [Finsupp.sum_single_index, Int.cast_zero, zero_mul]
    change (a : R) * ∑ i : Fin (m + 2), (-1 : R) ^ (i : ℕ) * c (K.δ i σ) = _
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by push_cast; ring

/-- A cocycle pairs to zero with the boundary of a chain. -/
lemma Cochains.eval_chainBoundary_of_mem_cocycles {m : ℕ} {c : Cochains K R m}
    (hc : c ∈ cocycles K R m) (z : Chains K (m + 1)) :
    c.eval (chainBoundary K m z) = 0 := by
  rw [← Cochains.eval_coboundary]
  have : coboundary K R m c = 0 := hc
  simp [this, Cochains.eval]

end SSet

/-! ## Singular simplices of a space -/

section Singular

variable (M : Type) [TopologicalSpace M]

/-- The singular simplicial set of a space `M` (Mathlib's `TopCat.toSSet`): its `m`-simplices
are the continuous maps from the standard topological `m`-simplex to `M`. -/
abbrev singularSSet : SSet := TopCat.toSSet.obj (TopCat.of M)

/-- A singular `m`-simplex of `M`. -/
abbrev SingularSimplex (m : ℕ) : Type := (singularSSet M) _⦋m⦌

/-- Integral singular `m`-chains of `M`. -/
abbrev SingularChains (m : ℕ) : Type := SSet.Chains (singularSSet M) m

/-- Singular `m`-cochains of `M` with coefficients in `R`. -/
abbrev SingularCochains (R : Type) [CommRing R] (m : ℕ) : Type :=
  SSet.Cochains (singularSSet M) R m

/-- Singular cohomology `Hᵐ(M; R)`. -/
abbrev SingularCohomology (R : Type) [CommRing R] (m : ℕ) : Type :=
  SSet.Cohomology (singularSSet M) R m

variable {M}

/-- The underlying map `Δᵐ → M` of a singular simplex, where `Δᵐ = StdSimplex ℝ (Fin (m+1))`
is the set of barycentric weight vectors (non-negative, summing to `1`). -/
def SingularSimplex.toMap {m : ℕ} (σ : SingularSimplex M m) :
    StdSimplex ℝ (Fin (m + 1)) → M :=
  fun t => TopCat.toSSetObjEquiv (TopCat.of M) (Opposite.op ⦋m⦌) σ
    ⟨fun i => t.weights i, fun i => t.nonneg i, by
      have h := t.total
      rwa [Finsupp.sum_fintype _ _ (by simp)] at h⟩

end Singular

/-! ## C. Complex-valued differential forms on a complex manifold -/

section ComplexManifold

variable (n : ℕ) {M : Type} [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M]

/-- The coordinate expression of an `m`-form `α` in the chart `e`. An `m`-form is a function
`α : M → (ℂⁿ [⋀^Fin m]→L[ℝ] ℂ)`, `α x` acting on tangent vectors at `x` written in the
chart `chartAt x` (Mathlib's convention `TangentSpace = ℂⁿ`); the coordinate expression is
`y ↦ α(e⁻¹ y) ∘ D(e⁻¹)(y)`. -/
def formCoordExpr {m : ℕ} (α : M → (Fin n → ℂ) [⋀^Fin m]→L[ℝ] ℂ)
    (e : OpenPartialHomeomorph M (Fin n → ℂ)) : (Fin n → ℂ) → (Fin n → ℂ) [⋀^Fin m]→L[ℝ] ℂ :=
  fun y => (α (e.symm y)).compContinuousLinearMap
    (mfderiv 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ, Fin n → ℂ) e.symm y)

/-- An `m`-form is `C^∞` if all its coordinate expressions are `C^∞` on the chart targets. -/
def IsSmoothForm {m : ℕ} (α : M → (Fin n → ℂ) [⋀^Fin m]→L[ℝ] ℂ) : Prop :=
  ∀ e ∈ atlas (Fin n → ℂ) M, ContDiffOn ℝ ∞ (formCoordExpr n α e) e.target

/-- An `m`-form is closed if the exterior derivative of each coordinate expression vanishes. -/
def IsClosedForm {m : ℕ} (α : M → (Fin n → ℂ) [⋀^Fin m]→L[ℝ] ℂ) : Prop :=
  ∀ e ∈ atlas (Fin n → ℂ) M, ∀ y ∈ e.target, extDeriv (formCoordExpr n α e) y = 0

/-- An `m`-form has *type `(p,q)`* if `α_x(λv₁, …, λv_m) = λ^p λ̄^q α_x(v₁, …, v_m)` for all
`λ ∈ ℂ`. Since `dz_j(λv) = λ dz_j(v)` and `dz̄_j(λv) = λ̄ dz̄_j(v)`, and the characters
`λ ↦ λ^p λ̄^q` (`p + q = m`) of `U(1)` are distinct, these are exactly the forms that in
holomorphic coordinates are sums of `a dz_{i₁} ∧ ⋯ ∧ dz_{i_p} ∧ dz̄_{j₁} ∧ ⋯ ∧ dz̄_{j_q}`.
This is chart independent because holomorphic transition maps have `ℂ`-linear derivatives. -/
def IsFormOfType {m : ℕ} (p q : ℕ) (α : M → (Fin n → ℂ) [⋀^Fin m]→L[ℝ] ℂ) : Prop :=
  ∀ (x : M) (c : ℂ) (v : Fin m → Fin n → ℂ),
    α x (c • v) = c ^ p * (starRingEnd ℂ c) ^ q * α x v

end ComplexManifold

/-! ### Sanity checks for types `(p,q)` on `ℂ¹` -/

/-- The holomorphic `1`-form `dz` on `ℂ¹`. -/
def dzOne : (Fin 1 → ℂ) [⋀^Fin 1]→L[ℝ] ℂ :=
  ContinuousAlternatingMap.ofSubsingleton ℝ (Fin 1 → ℂ) ℂ (0 : Fin 1)
    ((ContinuousLinearMap.proj 0 : (Fin 1 → ℂ) →L[ℂ] ℂ).restrictScalars ℝ)

/-- The antiholomorphic `1`-form `dz̄` on `ℂ¹`. -/
def dzbarOne : (Fin 1 → ℂ) [⋀^Fin 1]→L[ℝ] ℂ :=
  ContinuousAlternatingMap.ofSubsingleton ℝ (Fin 1 → ℂ) ℂ (0 : Fin 1)
    (Complex.conjCLE.toContinuousLinearMap.comp
      ((ContinuousLinearMap.proj 0 : (Fin 1 → ℂ) →L[ℂ] ℂ).restrictScalars ℝ))

lemma isFormOfType_dzOne : IsFormOfType (M := Fin 1 → ℂ) 1 1 0 fun _ => dzOne := by
  intro x c v
  simp [dzOne]

lemma isFormOfType_dzbarOne : IsFormOfType (M := Fin 1 → ℂ) 1 0 1 fun _ => dzbarOne := by
  intro x c v
  simp [dzbarOne]

lemma not_isFormOfType_dzOne : ¬ IsFormOfType (M := Fin 1 → ℂ) 1 0 1 fun _ => dzOne := by
  intro h
  have h' := h 0 Complex.I fun _ _ => 1
  simp only [dzOne, ContinuousAlternatingMap.ofSubsingleton_apply_apply] at h'
  have := congrArg Complex.im h'
  norm_num at this


/-! ### Smooth singular simplices and integration -/

/-- The standard `m`-simplex as a subset of `ℝ^m`:
`{s | 0 ≤ sᵢ, ∑ sᵢ ≤ 1}` = convex hull of `0, e₁, …, e_m`. -/
def stdSimplexDomain (m : ℕ) : Set (Fin m → ℝ) := {s | (∀ i, 0 ≤ s i) ∧ ∑ i, s i ≤ 1}

lemma zero_mem_stdSimplexDomain (m : ℕ) : (0 : Fin m → ℝ) ∈ stdSimplexDomain m :=
  ⟨fun _ => le_rfl, by simp⟩

/-- The point of `Δᵐ` with barycentric weights `(1 - ∑ sᵢ, s₁, …, s_m)`; this identifies
`stdSimplexDomain m` with `Δᵐ`, vertex `i` corresponding to `e_i` (and vertex `0` to `0`). -/
def stdSimplexPoint {m : ℕ} (s : Fin m → ℝ) (hs : s ∈ stdSimplexDomain m) :
    StdSimplex ℝ (Fin (m + 1)) where
  weights := Finsupp.equivFunOnFinite.symm (Fin.cons (1 - ∑ i, s i) s)
  nonneg := by
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa using hs.2
    · simpa using hs.1 j
  total := by
    rw [Finsupp.sum_fintype _ _ (by simp)]
    simp [Fin.sum_univ_succ]

section Integration

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M]

open scoped Classical in
/-- A singular simplex as a map on `stdSimplexDomain m ⊆ ℝ^m` (extended by a constant). -/
def SingularSimplex.param {m : ℕ} (σ : SingularSimplex M m) (s : Fin m → ℝ) : M :=
  if hs : s ∈ stdSimplexDomain m then SingularSimplex.toMap σ (stdSimplexPoint s hs)
  else SingularSimplex.toMap σ (stdSimplexPoint 0 (zero_mem_stdSimplexDomain m))

variable (n) in
/-- A singular simplex is smooth if it is `C^∞` on the closed simplex `stdSimplexDomain m`
(derivatives taken within the simplex). -/
def SingularSimplex.IsSmooth {m : ℕ} (σ : SingularSimplex M m) : Prop :=
  ContMDiffOn 𝓘(ℝ, Fin m → ℝ) 𝓘(ℝ, Fin n → ℂ) ∞ (SingularSimplex.param σ) (stdSimplexDomain m)

variable (n) in
/-- The integral `∫_σ α = ∫_{Δᵐ} α(σ s)(∂₁σ, …, ∂_mσ) ds` of an `m`-form over a singular
`m`-simplex, with `Δᵐ ⊆ ℝ^m` carrying the standard orientation. -/
def SingularSimplex.integral {m : ℕ} (α : M → (Fin n → ℂ) [⋀^Fin m]→L[ℝ] ℂ)
    (σ : SingularSimplex M m) : ℂ :=
  ∫ s in stdSimplexDomain m, α (SingularSimplex.param σ s) fun i =>
    mfderivWithin 𝓘(ℝ, Fin m → ℝ) 𝓘(ℝ, Fin n → ℂ) (SingularSimplex.param σ) (stdSimplexDomain m) s
      (Pi.single i 1)

variable (n) in
/-- The integral of an `m`-form over an integral singular `m`-chain. -/
def chainIntegral {m : ℕ} (α : M → (Fin n → ℂ) [⋀^Fin m]→L[ℝ] ℂ) (z : SingularChains M m) :
    ℂ :=
  z.sum fun σ a => (a : ℂ) * SingularSimplex.integral n α σ

variable (n) in
/-- The rational cochain `c` and the closed form `α` define the same class in `Hᵐ(M; ℂ)`:
`⟨c, z⟩ = ∫_z α` for every integral cycle `z` made of smooth simplices. (By de Rham's theorem,
the universal coefficient theorem and smooth approximation of cycles, this says exactly that
`c ⊗ 1 = [α]` under `Hᵐ(M; ℚ) ⊗ ℂ ≅ Hᵐ(M; ℂ) ≅ H^m_{dR}(M; ℂ)`.) -/
def IsDeRhamRepresentative {m : ℕ} (c : SingularCochains M ℚ m)
    (α : M → (Fin n → ℂ) [⋀^Fin m]→L[ℝ] ℂ) : Prop :=
  ∀ z : SingularChains M m, SSet.IsCycle _ z → (∀ σ ∈ z.support, SingularSimplex.IsSmooth n σ) →
    ((c.eval z : ℚ) : ℂ) = chainIntegral n α z

variable (n) in
/-- A class `x ∈ H^{2k}(M; ℚ)` is a *Hodge class* if its image in `H^{2k}(M; ℂ)` is
represented by a closed `C^∞` form of type `(k,k)`, i.e. `x ∈ H^{2k}(M; ℚ) ∩ H^{k,k}(M)`. -/
def IsHodgeClass {k : ℕ} (x : SingularCohomology M ℚ (2 * k)) : Prop :=
  ∃ c : SSet.cocycles (singularSSet M) ℚ (2 * k), Submodule.Quotient.mk c = x ∧
    ∃ α : M → (Fin n → ℂ) [⋀^Fin (2 * k)]→L[ℝ] ℂ,
      IsSmoothForm n α ∧ IsClosedForm n α ∧ IsFormOfType n k k α ∧
        IsDeRhamRepresentative n c.1 α

end Integration

/-! ## D. Projective space and projective varieties -/

/-- Complex projective space `ℙ^N(ℂ) = ℙ(ℂ^{N+1})`, to be equipped with the Zariski topology. -/
def ProjZariski (N : ℕ) : Type := Projectivization ℂ (Fin (N + 1) → ℂ)

/-- The basic open set `D(f) = {[v] | f(v) ≠ 0}` (well defined for homogeneous `f`). -/
def ProjZariski.basicOpen {N : ℕ} (f : MvPolynomial (Fin (N + 1)) ℂ) : Set (ProjZariski N) :=
  {x | MvPolynomial.eval (Projectivization.rep (K := ℂ) (V := Fin (N + 1) → ℂ) x) f ≠ 0}

/-- The Zariski topology on `ℙ^N(ℂ)`: generated by the `D(f)`, `f` homogeneous; its closed sets
are the zero loci `V(S)` of sets `S` of homogeneous polynomials (algebraic sets). -/
instance (N : ℕ) : TopologicalSpace (ProjZariski N) :=
  TopologicalSpace.generateFrom
    {U | ∃ (f : MvPolynomial (Fin (N + 1)) ℂ) (d : ℕ), f.IsHomogeneous d ∧
      U = ProjZariski.basicOpen f}

lemma ProjZariski.isClosed_zeroLocus {N d : ℕ} {f : MvPolynomial (Fin (N + 1)) ℂ}
    (hf : f.IsHomogeneous d) :
    IsClosed ({x | MvPolynomial.eval (Projectivization.rep (K := ℂ) (V := Fin (N + 1) → ℂ) x)
      f = 0} : Set (ProjZariski N)) := by
  rw [← isOpen_compl_iff]
  exact TopologicalSpace.isOpen_generateFrom_of_mem ⟨f, d, hf, rfl⟩

section Projective

variable (n : ℕ) {M : Type} [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M]

/-- `ι : M → ℙ^N(ℂ)` is a *projective embedding* of the complex `n`-manifold `M` whose image is
an algebraic set: `ι` is injective, locally of the form `y ↦ [g y]` with `g` holomorphic and
nowhere zero, an immersion (`D g(x) v ∈ ℂ · g(x)` only for `v = 0`), and `ι(M)` is Zariski
closed. For compact connected `M` this says precisely that `ι(M)` is a non-singular projective
variety `X ⊆ ℙ^N` and `M ≅ X(ℂ)` as complex manifolds. -/
def IsProjectiveEmbedding {N : ℕ} (ι : M → ProjZariski N) : Prop :=
  Function.Injective ι ∧
    (∀ x : M, ∃ U ∈ 𝓝 x, ∃ g : M → Fin (N + 1) → ℂ,
      MDifferentiableOn 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin (N + 1) → ℂ) g U ∧
      (∀ y ∈ U, ∃ hy : g y ≠ 0,
        (ι y : Projectivization ℂ (Fin (N + 1) → ℂ)) = Projectivization.mk ℂ (g y) hy) ∧
      ∀ v : Fin n → ℂ,
        (∃ c : ℂ, mfderiv 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin (N + 1) → ℂ) g x v = c • g x) → v = 0) ∧
    IsClosed (Set.range ι)

end Projective

/-! ## E. Algebraic étale covers and their Čech nerves -/

section Covers

/-- Polynomial data `(S, P)` in `r` affine coordinates: equations `S` cutting out an affine
algebraic set `U ⊆ ℂ^r`, and an `(N+1)`-tuple `P` of polynomials giving a map
`u ↦ [P₀(u) : ⋯ : P_N(u)]` to projective space. -/
structure CoverData (r N : ℕ) where
  /-- The equations of the affine algebraic set `U`. -/
  equations : Set (MvPolynomial (Fin r) ℂ)
  /-- Homogeneous coordinates of the map `U → ℙᴺ`. -/
  coords : Fin (N + 1) → MvPolynomial (Fin r) ℂ

variable {r N : ℕ}

/-- The affine algebraic set `U ⊆ ℂ^r`. -/
def CoverData.locus (D : CoverData r N) : Set (Fin r → ℂ) :=
  {u | ∀ f ∈ D.equations, MvPolynomial.eval u f = 0}

/-- The vector `(P₀(u), …, P_N(u))` of homogeneous coordinates. -/
def CoverData.vec (D : CoverData r N) (u : Fin r → ℂ) : Fin (N + 1) → ℂ :=
  fun i => MvPolynomial.eval u (D.coords i)

/-- `σ` applied to the coefficients of all the polynomials in the data. This describes the base
change `U^σ → ℙᴺ` along `σ : ℂ → ℂ`. -/
def CoverData.conj (σ : ℂ ≃+* ℂ) (D : CoverData r N) : CoverData r N where
  equations := MvPolynomial.map (σ : ℂ →+* ℂ) '' D.equations
  coords i := MvPolynomial.map (σ : ℂ →+* ℂ) (D.coords i)

/-- The `j`-th term `U ×_X ⋯ ×_X U` (`j + 1` factors) of the Čech nerve of `U → X ⊆ ℙᴺ`: tuples of
points of `U` with the same image in `ℙᴺ`, i.e. with proportional coordinate vectors. -/
def CoverData.nerve (D : CoverData r N) (j : ℕ) : Set (Fin (j + 1) → Fin r → ℂ) :=
  {u | (∀ a, u a ∈ D.locus) ∧
    ∀ a b i k, D.vec (u a) i * D.vec (u b) k = D.vec (u a) k * D.vec (u b) i}

/-- The face map of the Čech nerve that omits the `i`-th factor. -/
def CoverData.face (D : CoverData r N) (j : ℕ) (i : Fin (j + 2)) :
    C(D.nerve (j + 1), D.nerve j) where
  toFun u := ⟨fun a => u.1 (i.succAbove a), fun _ => u.2.1 _, fun _ _ => u.2.2 _ _⟩
  continuous_toFun := Continuous.subtype_mk
    (f := fun u : D.nerve (j + 1) => fun a => u.1 (i.succAbove a))
    (continuous_pi fun a => (continuous_apply (i.succAbove a)).comp continuous_subtype_val) _

/-- The unique factor of a point in the zeroth term of the Čech nerve. -/
def CoverData.nerveZero (D : CoverData r N) : C(D.nerve 0, D.locus) where
  toFun u := ⟨u.1 0, u.2.1 0⟩
  continuous_toFun := Continuous.subtype_mk
    ((continuous_apply 0).comp continuous_subtype_val) _

/-- `π : U → M` is the **étale cover** described by the data `D` of the projective manifold
`ι : M → ℙᴺ`: it is surjective, `ι ∘ π = [P₀ : ⋯ : P_N]`, and it is a local homeomorphism for the
classical topologies.

This says that `U → X = ι(M)` is a surjective étale morphism of complex varieties. An étale map is
a local homeomorphism by the inverse function theorem. Conversely, near each point such a `π` is a
holomorphic homeomorphism from the reduced space `U` onto the manifold `M`. It is finite and
bimeromorphic and `M` is normal, so it is a local isomorphism. -/
def CoverData.IsEtaleCover (D : CoverData r N) {M : Type} [TopologicalSpace M]
    (ι : M → ProjZariski N) (π : C(D.locus, M)) : Prop :=
  Function.Surjective π ∧ IsLocalHomeomorph π ∧
    ∀ u : D.locus, ∃ hu : D.vec u.1 ≠ 0,
      (ι (π u) : Projectivization ℂ (Fin (N + 1) → ℂ)) = Projectivization.mk ℂ (D.vec u.1) hu

lemma CoverData.eval_conj (σ : ℂ ≃+* ℂ) (f : MvPolynomial (Fin r) ℂ) (u : Fin r → ℂ) :
    MvPolynomial.eval (fun i => σ (u i)) (MvPolynomial.map (σ : ℂ →+* ℂ) f) =
      σ (MvPolynomial.eval u f) := by
  rw [MvPolynomial.eval_map, MvPolynomial.eval, MvPolynomial.coe_eval₂Hom]
  exact (MvPolynomial.hom_eval₂ f (RingHom.id ℂ) (σ : ℂ →+* ℂ) u).symm

/-- Applying `σ` to coordinates identifies the points of `U` with the points of `U^σ`. -/
lemma CoverData.mem_locus_conj (σ : ℂ ≃+* ℂ) (D : CoverData r N) (u : Fin r → ℂ) :
    (fun i => σ (u i)) ∈ (D.conj σ).locus ↔ u ∈ D.locus := by
  simp only [CoverData.locus, CoverData.conj, Set.mem_ofPred_eq, Set.forall_mem_image,
    CoverData.eval_conj, map_eq_zero_iff σ σ.injective]

/-- Applying `σ` to coordinates identifies the points of the two Čech nerves. -/
lemma CoverData.mem_nerve_conj (σ : ℂ ≃+* ℂ) (D : CoverData r N) (j : ℕ)
    (u : Fin (j + 1) → Fin r → ℂ) :
    (fun a i => σ (u a i)) ∈ (D.conj σ).nerve j ↔ u ∈ D.nerve j := by
  have hv : ∀ a i, (D.conj σ).vec (fun i => σ (u a i)) i = σ (D.vec (u a) i) :=
    fun a i => CoverData.eval_conj σ (D.coords i) (u a)
  simp only [CoverData.nerve, Set.mem_ofPred_eq, CoverData.mem_locus_conj, hv, ← map_mul,
    σ.injective.eq_iff]

/-- The bijection `u ↦ σ(u)` from the Čech nerve of `U` to that of `U^σ`. It is not continuous
for the classical topology in general. -/
def CoverData.conjPoint (σ : ℂ ≃+* ℂ) (D : CoverData r N) (j : ℕ) (u : D.nerve j) :
    (D.conj σ).nerve j :=
  ⟨fun a i => σ (u.1 a i), (D.mem_nerve_conj σ j u.1).2 u.2⟩

end Covers

/-! ## F. Comparing singular classes with cochains on the Čech nerve -/

section Comparison

/-- Composition of a singular simplex with a continuous map. -/
def SingularSimplex.push {A B : Type} [TopologicalSpace A] [TopologicalSpace B] (f : C(A, B))
    {m : ℕ} (s : SingularSimplex A m) : SingularSimplex B m :=
  (TopCat.toSSet.map (TopCat.ofHom f)).app _ s

variable {r N : ℕ} (D : CoverData r N)

/-- A singular simplex of the Čech nerve is *smooth* if it is `C^∞` on the closed simplex as a map
into the ambient complex vector space. -/
def CoverData.IsSmoothSimplex {j q : ℕ} (s : SingularSimplex (D.nerve j) q) : Prop :=
  ContDiffOn ℝ ∞ (fun t => (SingularSimplex.param s t).1) (stdSimplexDomain q)

variable {R : Type} [CommRing R]

/-- Families of cochains `β_{j,q} ∈ C^q(U_j; R)` on the terms `U_j` of the Čech nerve. -/
abbrev CoverData.CechCochains (R : Type) [CommRing R] : Type :=
  ∀ j q : ℕ, SingularCochains (D.nerve j) R q

/-- The Čech differential `C^q(U_{j-1}) → C^q(U_j)`, the alternating sum of the pullbacks along the
face maps (zero for `j = 0`). -/
def CoverData.cechDiff (β : D.CechCochains R) : D.CechCochains R := fun j q =>
  match j with
  | 0 => 0
  | j + 1 => fun s => ∑ i : Fin (j + 2),
      (-1 : R) ^ (i : ℕ) * β j q (SingularSimplex.push (D.face j i) s)

/-- The singular coboundary `C^{q-1}(U_j) → C^q(U_j)` (zero for `q = 0`). -/
def CoverData.singularDiff (β : D.CechCochains R) : D.CechCochains R := fun j q =>
  match q with
  | 0 => 0
  | q + 1 => SSet.coboundary _ R q (β j q)

/-- The differential `δ + (-1)^j d` of the total complex of the Čech double complex. -/
def CoverData.totalDiff (β : D.CechCochains R) : D.CechCochains R := fun j q =>
  D.cechDiff β j q + (-1 : R) ^ j • D.singularDiff β j q

/-- The pullback `π^* c` of a cochain of degree `m` on `M`, placed in bidegree `(0, m)`. -/
def CoverData.pullback {M : Type} [TopologicalSpace M] (π : C(D.locus, M)) {m : ℕ}
    (c : SingularCochains M R m) : D.CechCochains R := fun j q =>
  if h : j = 0 ∧ m = q then
    fun s => c (h.2 ▸ SingularSimplex.push (π.comp D.nerveZero) (h.1 ▸ s))
  else 0

lemma CoverData.pullback_apply {M : Type} [TopologicalSpace M] (π : C(D.locus, M)) {m : ℕ}
    (c : SingularCochains M R m) (s : SingularSimplex (D.nerve 0) m) :
    D.pullback π c 0 m s = c (SingularSimplex.push (π.comp D.nerveZero) s) := by
  simp [CoverData.pullback]

/-- The degree-`m` cochain `c` on `M` and the family `e` on the Čech nerve of `U → M` *represent
the same class*: `π^* c - e` is the total coboundary of some `β`, in all bidegrees `(j, q)` with
`j + q = m`, on smooth simplices.

The space `M` and the realization of the nerve of a surjective local homeomorphism `U → M` have
the same cohomology (cohomological descent), and smooth simplices suffice to compute it. So this
relation says that the class of `e` in the total complex is the class of `c` in `Hᵐ(M; R)`. -/
def CoverData.RepresentsSameClass {M : Type} [TopologicalSpace M] (π : C(D.locus, M)) (m : ℕ)
    (c : SingularCochains M R m) (e : D.CechCochains R) : Prop :=
  ∃ β : D.CechCochains R, ∀ j q : ℕ, j + q = m →
    ∀ s : SingularSimplex (D.nerve j) q, D.IsSmoothSimplex s →
      D.pullback π c j q s - e j q s = D.totalDiff β j q s

/-- Sanity check: in degree `0` there are no coboundaries, so the relation is equality of functions
on the points of `U`. -/
lemma CoverData.representsSameClass_zero {M : Type} [TopologicalSpace M] (π : C(D.locus, M))
    (c : SingularCochains M R 0) (e : D.CechCochains R) :
    D.RepresentsSameClass π 0 c e ↔ ∀ s : SingularSimplex (D.nerve 0) 0, D.IsSmoothSimplex s →
      c (SingularSimplex.push (π.comp D.nerveZero) s) = e 0 0 s := by
  constructor
  · rintro ⟨β, hβ⟩ s hs
    have h := hβ 0 0 rfl s hs
    rw [D.pullback_apply] at h
    simpa [CoverData.totalDiff, CoverData.cechDiff, CoverData.singularDiff, sub_eq_zero] using h
  · intro h
    refine ⟨0, fun j q hjq s hs => ?_⟩
    obtain ⟨rfl, rfl⟩ : j = 0 ∧ q = 0 := by omega
    rw [D.pullback_apply, h s hs]
    simp [CoverData.totalDiff, CoverData.cechDiff, CoverData.singularDiff]

end Comparison

/-! ## G. The de Rham component -/

section DeRham

variable {r N : ℕ}

/-- Algebraic differential `q`-forms `∑_I a_I dz_{I 0} ∧ ⋯ ∧ dz_{I (q-1)}` with polynomial
coefficients, on the ambient space `(ℂ^r)^{j+1}` of the `j`-th term of a Čech nerve, for all `j`
and `q`. Every algebraic form on a smooth closed subvariety is the restriction of one of these. -/
abbrev AlgebraicForms (r : ℕ) : Type :=
  ∀ j q : ℕ, (Fin q → Fin (j + 1) × Fin r) → MvPolynomial (Fin (j + 1) × Fin r) ℂ

/-- `σ` applied to the coefficients of algebraic forms. -/
def AlgebraicForms.conj (σ : ℂ ≃+* ℂ) (η : AlgebraicForms r) : AlgebraicForms r :=
  fun j q I => MvPolynomial.map (σ : ℂ →+* ℂ) (η j q I)

/-- The integral of an algebraic form over a singular simplex `s` of the Čech nerve:
`∫_{Δ^q} ∑_I a_I(s(t)) det(∂ s_{I a} / ∂ t_b) dt`. -/
def AlgebraicForms.integral (η : AlgebraicForms r) (D : CoverData r N) : D.CechCochains ℂ :=
  fun j q s => ∫ t in stdSimplexDomain q, ∑ I : Fin q → Fin (j + 1) × Fin r,
    MvPolynomial.eval (fun x => (SingularSimplex.param s t).1 x.1 x.2) (η j q I) *
      Matrix.det (Matrix.of fun a b : Fin q =>
        fderivWithin ℝ (fun t' => (SingularSimplex.param s t').1) (stdSimplexDomain q) t
          (Pi.single b 1) (I a).1 (I a).2)

/-- Sanity check: the integral of an algebraic `0`-form over a `0`-simplex is its value at the
point. -/
lemma AlgebraicForms.integral_zero (η : AlgebraicForms r) (D : CoverData r N) (j : ℕ)
    (s : SingularSimplex (D.nerve j) 0) :
    η.integral D j 0 s =
      MvPolynomial.eval (fun x => (SingularSimplex.param s 0).1 x.1 x.2) (η j 0 Fin.elim0) := by
  have h : stdSimplexDomain 0 = Set.univ := by
    ext t; simp [stdSimplexDomain]
  simp only [AlgebraicForms.integral, h, MeasureTheory.Measure.restrict_univ,
    Matrix.det_isEmpty, mul_one]
  rw [MeasureTheory.integral_unique, Fintype.sum_unique]
  have h0 : ∀ a : Fin 0 → ℝ, SingularSimplex.param s a = SingularSimplex.param s 0 :=
    fun a => by rw [Subsingleton.elim a 0]
  have h1 : ∀ I : Fin 0 → Fin (j + 1) × Fin r, η j 0 I = η j 0 Fin.elim0 :=
    fun I => by rw [Subsingleton.elim I Fin.elim0]
  rw [h0, h1]
  simp [MeasureTheory.Measure.real, MeasureTheory.volume_pi]

/-- Sanity check: the conjugate `0`-form at the conjugate point has the conjugate value. -/
lemma AlgebraicForms.integral_conj_zero (σ : ℂ ≃+* ℂ) (η : AlgebraicForms r) (D : CoverData r N)
    (j : ℕ) (s : SingularSimplex (D.nerve j) 0) (s' : SingularSimplex ((D.conj σ).nerve j) 0)
    (h : SingularSimplex.param s' 0 = D.conjPoint σ j (SingularSimplex.param s 0)) :
    (η.conj σ).integral (D.conj σ) j 0 s' = σ (η.integral D j 0 s) := by
  rw [AlgebraicForms.integral_zero, AlgebraicForms.integral_zero, h, AlgebraicForms.conj,
    MvPolynomial.eval_map, MvPolynomial.eval, MvPolynomial.coe_eval₂Hom]
  exact (MvPolynomial.hom_eval₂ (η j 0 Fin.elim0) (RingHom.id ℂ) (σ : ℂ →+* ℂ) _).symm

variable {M M' : Type} [TopologicalSpace M] [TopologicalSpace M']

/-- The rational classes `x ∈ H^{2p}(M; ℚ)` and `x' ∈ H^{2p}(M'; ℚ)`, with `M = X(ℂ)` and
`M' = X^σ(ℂ)`, have **conjugate de Rham components**: the isomorphism
`H_dR^{2p}(X/ℂ) → H_dR^{2p}(X^σ/ℂ)` given by applying `σ` to algebraic forms sends `(2πi)^p x` to
`(2πi)^p x'`.

`H_dR^{2p}(X/ℂ)` is computed by the total complex of algebraic forms on the Čech nerve of an affine
étale cover `U → X`, and Grothendieck's comparison with singular cohomology is integration. The
forms `η` represent `(2πi)^p x`. That `η` is a cocycle need not be stated: it follows from the
relation, by Stokes' theorem. The factor `(2πi)^p` is the Tate twist `ℚ(p) = (2πi)^p ℚ`. -/
def HaveConjugateDeRham (σ : ℂ ≃+* ℂ) (ι : M → ProjZariski N) (ι' : M' → ProjZariski N) (p : ℕ)
    (x : SingularCohomology M ℚ (2 * p)) (x' : SingularCohomology M' ℚ (2 * p)) : Prop :=
  ∃ c : SSet.cocycles (singularSSet M) ℚ (2 * p), Submodule.Quotient.mk c = x ∧
    ∃ c' : SSet.cocycles (singularSSet M') ℚ (2 * p), Submodule.Quotient.mk c' = x' ∧
      ∃ (r : ℕ) (D : CoverData r N) (π : C(D.locus, M)) (π' : C((D.conj σ).locus, M')),
        D.IsEtaleCover ι π ∧ (D.conj σ).IsEtaleCover ι' π' ∧
        ∃ η : AlgebraicForms r,
          D.RepresentsSameClass π (2 * p)
            (fun s => (2 * Real.pi * Complex.I) ^ p * (c.1 s : ℂ)) (η.integral D) ∧
          (D.conj σ).RepresentsSameClass π' (2 * p)
            (fun s => (2 * Real.pi * Complex.I) ^ p * (c'.1 s : ℂ))
            ((η.conj σ).integral (D.conj σ))

end DeRham

/-! ## H. The étale component -/

section Etale

variable {r N : ℕ}

/-- A function `f` on the `m`-th term of the Čech nerve, as a family of cochains concentrated in
bidegree `(m, 0)`: its value on a `0`-simplex is the value of `f` at that point. -/
def CoverData.cechFunction (D : CoverData r N) {R : Type} [CommRing R] {m : ℕ}
    (f : D.nerve m → R) : D.CechCochains R := fun j q =>
  if h : j = m ∧ q = 0 then fun s => f (h.1 ▸ SingularSimplex.param s 0) else 0

lemma CoverData.cechFunction_apply (D : CoverData r N) {R : Type} [CommRing R] {m : ℕ}
    (f : D.nerve m → R) (s : SingularSimplex (D.nerve m) 0) :
    D.cechFunction f m 0 s = f (SingularSimplex.param s 0) := by
  simp [CoverData.cechFunction]

variable {M M' : Type} [TopologicalSpace M] [TopologicalSpace M']

/-- The classes of the integral cochains `a` on `M = X(ℂ)` and `a'` on `M' = X^σ(ℂ)`, of degree
`2p`, are **conjugate modulo `m`**: the isomorphism
`H^{2p}_ét(X, μ_m^{⊗p}) → H^{2p}_ét(X^σ, μ_m^{⊗p})` induced by `σ` sends `a mod m` to `a' mod m`,
where `ℤ/m ≅ μ_m`, `1 ↦ exp(2πi/m)`, is used on both sides.

By Artin, a class in étale cohomology of the projective variety `X` is given by a Čech cocycle on
an étale cover `U → X`, i.e. a locally constant function `f` on `U ×_X ⋯ ×_X U`, and its image in
singular cohomology is compared through the Čech double complex. `f` is constant on the
connected components, which are algebraic, so transport by `σ` is `u ↦ f(σ⁻¹ u)`. If
`σ(exp(2πi/m)) = exp(2πi/m)^χ`, then `σ` acts on the coefficients `μ_m^{⊗p}` as `χ^p`. -/
def AreConjugateMod (σ : ℂ ≃+* ℂ) (ι : M → ProjZariski N) (ι' : M' → ProjZariski N) (p m : ℕ)
    (a : SingularCochains M ℤ (2 * p)) (a' : SingularCochains M' ℤ (2 * p)) : Prop :=
  ∃ (r : ℕ) (D : CoverData r N) (π : C(D.locus, M)) (π' : C((D.conj σ).locus, M')),
    D.IsEtaleCover ι π ∧ (D.conj σ).IsEtaleCover ι' π' ∧
    ∃ (χ : ℕ) (f : D.nerve (2 * p) → ZMod m) (f' : (D.conj σ).nerve (2 * p) → ZMod m),
      σ (Complex.exp (2 * Real.pi * Complex.I / m)) =
        Complex.exp (2 * Real.pi * Complex.I / m) ^ χ ∧
      IsLocallyConstant f ∧ IsLocallyConstant f' ∧
      (∀ u, f' (D.conjPoint σ (2 * p) u) = (χ : ZMod m) ^ p * f u) ∧
      D.RepresentsSameClass π (2 * p) (fun s => (a s : ZMod m)) (D.cechFunction f) ∧
      (D.conj σ).RepresentsSameClass π' (2 * p) (fun s => (a' s : ZMod m))
        ((D.conj σ).cechFunction f')

/-- The rational classes `x` on `M = X(ℂ)` and `x'` on `M' = X^σ(ℂ)` have **conjugate étale
components**: the isomorphism `H^{2p}_ét(X, 𝔸_f(p)) → H^{2p}_ét(X^σ, 𝔸_f(p))` induced by `σ` sends
`x` to `x'`. Here `H_ét(X, 𝔸_f(p)) = (lim_m H_ét(X, μ_m^{⊗p})) ⊗ ℚ`, so the condition is that for
some `d ≠ 0` the classes `d x` and `d x'` lift to integral classes that are conjugate modulo every
`m ≥ 1`. -/
def HaveConjugateEtale (σ : ℂ ≃+* ℂ) (ι : M → ProjZariski N) (ι' : M' → ProjZariski N) (p : ℕ)
    (x : SingularCohomology M ℚ (2 * p)) (x' : SingularCohomology M' ℚ (2 * p)) : Prop :=
  ∃ (d : ℕ) (a : SSet.cocycles (singularSSet M) ℤ (2 * p))
    (a' : SSet.cocycles (singularSSet M') ℤ (2 * p)), d ≠ 0 ∧
    (∃ c : SSet.cocycles (singularSSet M) ℚ (2 * p),
      (∀ s, c.1 s = (a.1 s : ℚ)) ∧ Submodule.Quotient.mk c = (d : ℚ) • x) ∧
    (∃ c' : SSet.cocycles (singularSSet M') ℚ (2 * p),
      (∀ s, c'.1 s = (a'.1 s : ℚ)) ∧ Submodule.Quotient.mk c' = (d : ℚ) • x') ∧
    ∀ m : ℕ, 0 < m → AreConjugateMod σ ι ι' p m a.1 a'.1

end Etale

/-! ## I. Absolute Hodge classes -/

/-- The action of `σ ∈ Aut(ℂ)` on the points of `ℙᴺ(ℂ)` through homogeneous coordinates. -/
def ProjZariski.conj (σ : ℂ ≃+* ℂ) {N : ℕ} : ProjZariski N → ProjZariski N :=
  Projectivization.map (K := ℂ) (L := ℂ) (σ := (σ : ℂ →+* ℂ))
    { toFun := fun (v : Fin (N + 1) → ℂ) i => σ (v i)
      map_add' := fun v w => by funext i; simp
      map_smul' := fun a v => by funext i; simp }
    (fun v w h => by
      funext i
      exact σ.injective (congrFun h i))

/-- The identity automorphism fixes every point of projective space. -/
lemma ProjZariski.conj_refl {N : ℕ} (x : ProjZariski N) :
    ProjZariski.conj (RingEquiv.refl ℂ) x = x := by
  induction x using Projectivization.ind with
  | h v hv => rfl

/-- The class `x ∈ H^{2p}(M; ℚ)` on the projective manifold `ι : M → ℙᴺ`, `M = X(ℂ)`, is an
**absolute Hodge class** if for every `σ ∈ Aut(ℂ)` the conjugate under `σ` of its de Rham and étale
components in `(H_dR^{2p}(X/ℂ) × H^{2p}_ét(X, 𝔸_f))(p)` is the pair of components of a rational
Hodge class `x'` on `X^σ`. The same `x'` serves both components. The conjugate variety `X^σ` is
presented as any projective manifold `ι' : M' → ℙᴺ` whose image is `σ(ι(M))`. -/
def IsAbsoluteHodgeClass (n : ℕ) {N p : ℕ} {M : Type} [TopologicalSpace M]
    (ι : M → ProjZariski N) (x : SingularCohomology M ℚ (2 * p)) : Prop :=
  ∀ (σ : ℂ ≃+* ℂ) (M' : Type) [TopologicalSpace M'] [T2Space M'] [CompactSpace M']
    [ConnectedSpace M'] [ChartedSpace (Fin n → ℂ) M'] [IsManifold 𝓘(ℂ, Fin n → ℂ) ω M']
    (ι' : M' → ProjZariski N), IsProjectiveEmbedding n ι' →
      Set.range ι' = ProjZariski.conj σ '' Set.range ι →
      ∃ x' : SingularCohomology M' ℚ (2 * p), IsHodgeClass n x' ∧
        HaveConjugateDeRham σ ι ι' p x x' ∧ HaveConjugateEtale σ ι ι' p x x'

/-- **Every Hodge class is absolute Hodge.** For every non-singular complex projective variety `X`,
presented as a compact connected complex manifold `M` with a projective embedding
`ι : M → ℙᴺ`, and every `p`, each Hodge class in `H^{2p}(X; ℚ)` is an absolute Hodge class.

[MathDB problem 370916](https://mathdb.com/p/370916) -/
abbrev Target : Prop :=
  ∀ (n N p : ℕ) (M : Type) [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
    [ChartedSpace (Fin n → ℂ) M] [IsManifold 𝓘(ℂ, Fin n → ℂ) ω M]
    (ι : M → ProjZariski N), IsProjectiveEmbedding n ι →
      ∀ x : SingularCohomology M ℚ (2 * p), IsHodgeClass n x → IsAbsoluteHodgeClass n ι x

end Problem
