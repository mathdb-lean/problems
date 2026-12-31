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
import Mathlib.Topology.KrullDimension

/-!
# Hodge conjecture

- problem_id: AHodgeConjecture
- collection: authored
- question_id: authored:HodgeConjecture
- source: mathdb-lean
- source_locator: problems/315851/AHodgeConjecture.lean#Problem.Target
- track: open
- answer_shape: proof

MathDB record: [Hodge conjecture (number 315851)](https://mathdb.com/p/315851)

Source kind: open conjecture

Wording formalized: P. Deligne, "The Hodge Conjecture", official Clay Mathematics Institute
problem description (statement as recorded on MathDB problem 315851).

## Overview

Mathlib has neither singular cohomology, cup products, fundamental classes, differential
forms on manifolds, integration of forms, nor a topology on projective space.  This file builds
all objects used in the statement, in four parts.

* **A. Simplicial (co)chains.**  Integral chains, cochains with coefficients in a commutative
  ring, cohomology (cocycles modulo coboundaries), the Kronecker pairing and the
  Alexander–Whitney cup product, for an arbitrary simplicial set.  Singular (co)homology of a
  space `M` is the case `K = TopCat.toSSet.obj (TopCat.of M)` (Mathlib's singular simplicial set).
* **B. Fundamental cycles and cycle classes.**  The complex orientation of `ℂ^d`, regular
  points of a subset of a complex manifold, fundamental cycles (characterised by the local
  orientation class at every regular point) and Poincaré duals via the cup-product pairing.
* **C. Differential forms.**  Complex-valued `C^∞` forms on a complex manifold, closedness,
  type `(p,q)`, integration over smooth singular simplices, and de Rham representatives.
* **D. Projective varieties.**  The Zariski topology on `ℙ^N(ℂ)`, projective embeddings of
  complex manifolds, and irreducible algebraic subvarieties of a given codimension.

All classes are characterised by explicit conditions on representatives; the existence and
uniqueness facts that make these characterisations well defined (de Rham's theorem, Poincaré
duality, existence of fundamental classes) are classical theorems and are *not* assumed
anywhere.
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

/-- Transport of a chain along an equality of degrees. -/
def Chains.cast {m m' : ℕ} (h : m = m') (z : Chains K m) : Chains K m' := h ▸ z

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

/-- The front face `⦋p⦌ ⟶ ⦋p+q⦌`, `i ↦ i`. -/
def frontFace (p q : ℕ) : ⦋p⦌ ⟶ ⦋p + q⦌ :=
  SimplexCategory.mkHom ⟨fun i => ⟨i, by omega⟩, fun a b h => by
    change (a : ℕ) ≤ b
    exact h⟩

/-- The back face `⦋q⦌ ⟶ ⦋p+q⦌`, `i ↦ p + i`. -/
def backFace (p q : ℕ) : ⦋q⦌ ⟶ ⦋p + q⦌ :=
  SimplexCategory.mkHom ⟨fun i => ⟨p + i, by omega⟩, fun a b h => by
    change p + (a : ℕ) ≤ p + b
    exact Nat.add_le_add_left h p⟩

/-- The Alexander–Whitney cup product of cochains:
`(c ∪ b)(σ) = c(σ|front p-face) · b(σ|back q-face)`. -/
def Cochains.cup {p q : ℕ} (c : Cochains K R p) (b : Cochains K R q) : Cochains K R (p + q) :=
  fun σ => c (K.map (frontFace p q).op σ) * b (K.map (backFace p q).op σ)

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

/-- A chain is supported in `S` if every simplex occurring in it has image inside `S`. -/
def IsSupportedIn {m : ℕ} (z : SingularChains M m) (S : Set M) : Prop :=
  ∀ σ ∈ z.support, Set.range (SingularSimplex.toMap σ) ⊆ S

end Singular

/-! ## B. Orientation, fundamental cycles, Poincaré duals -/

section Orientation

/-- `ℂ^d` embedded in `ℂ^n` as the first `d` coordinates (other coordinates `0`). -/
def inclFirst (d n : ℕ) (v : Fin d → ℂ) : Fin n → ℂ :=
  fun j => if h : (j : ℕ) < d then v ⟨j, h⟩ else 0

/-- The real `2d × 2d` matrix whose `i`-th column lists the real coordinates of `w i ∈ ℂ^d` in
the real basis `(e₁, i e₁, e₂, i e₂, …, e_d, i e_d)`: row `2j` is `Re(w i)_j`, row `2j+1` is
`Im(w i)_j`. -/
def realCoordMatrix (d : ℕ) (w : Fin (2 * d) → Fin d → ℂ) :
    Matrix (Fin (2 * d)) (Fin (2 * d)) ℝ :=
  Matrix.of fun r i =>
    let jb := finProdFinEquiv.symm (finCongr (Nat.mul_comm 2 d) r)
    if jb.2 = 0 then (w i jb.1).re else (w i jb.1).im

/-- An affine `2d`-simplex in `ℂ^d` with vertices `v 0, …, v (2d)` is *positively oriented*
for the canonical complex orientation of `ℂ^d` (the one given by the real basis
`(e₁, i e₁, …, e_d, i e_d)`, preserved by every `ℂ`-linear automorphism) if the edge vectors
`v i - v 0` form a positively oriented real basis. -/
def IsPosOrientedSimplex {d : ℕ} (v : Fin (2 * d + 1) → Fin d → ℂ) : Prop :=
  0 < (realCoordMatrix d fun i => v i.succ - v 0).det

lemma isPosOrientedSimplex_zero_one_I :
    IsPosOrientedSimplex (d := 1) ![0, fun _ => 1, fun _ => Complex.I] := by
  simp [IsPosOrientedSimplex, realCoordMatrix, Matrix.det_succ_row_zero, Fin.sum_univ_succ,
    finProdFinEquiv, Fin.modNat, Fin.divNat]

lemma not_isPosOrientedSimplex_zero_I_one :
    ¬ IsPosOrientedSimplex (d := 1) ![0, fun _ => Complex.I, fun _ => 1] := by
  simp [IsPosOrientedSimplex, realCoordMatrix, Matrix.det_succ_row_zero, Fin.sum_univ_succ,
    finProdFinEquiv, Fin.modNat, Fin.divNat]

end Orientation

section ComplexManifold

variable (n : ℕ) {M : Type} [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M]

/-- `ψ` is a *regular chart* for `Z ⊆ M` of dimension `d` at `x ∈ Z`: a biholomorphic chart
of the complex `n`-manifold `M` around `x` (with `ψ` and `ψ⁻¹` holomorphic) in which `Z` is
the linear subspace `ℂ^d × 0`, i.e. `Z` is a `d`-dimensional complex submanifold near `x`. -/
def IsRegularChart (Z : Set M) (d : ℕ) (x : M) (ψ : OpenPartialHomeomorph M (Fin n → ℂ)) :
    Prop :=
  d ≤ n ∧ x ∈ Z ∧ x ∈ ψ.source ∧
    MDifferentiableOn 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin n → ℂ) ψ ψ.source ∧
    MDifferentiableOn 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin n → ℂ) ψ.symm ψ.target ∧
    Z ∩ ψ.source = {y | y ∈ ψ.source ∧ ∀ j : Fin n, d ≤ (j : ℕ) → ψ y j = 0}

/-- `x` is a regular (smooth) point of `Z` of complex dimension `d`. -/
def IsRegularPoint (Z : Set M) (d : ℕ) (x : M) : Prop :=
  ∃ ψ, IsRegularChart n Z d x ψ

/-- `σ` is a *local orientation simplex* of `Z` at the regular point `x`: in a regular chart
`ψ`, `σ = ψ⁻¹ ∘ (affine 2d-simplex in ℂ^d × 0)`, the affine simplex being positively oriented,
contained in the chart, and containing `ψ x` in its interior. Its class generates the local
homology `H_{2d}(Z, Z ∖ {x}; ℤ) ≅ ℤ` with the complex orientation. -/
def IsLocalOrientationSimplex (Z : Set M) (d : ℕ) (x : M) (σ : SingularSimplex M (2 * d)) :
    Prop :=
  ∃ ψ, IsRegularChart n Z d x ψ ∧ ∃ v : Fin (2 * d + 1) → Fin d → ℂ, IsPosOrientedSimplex v ∧
    (∀ t : StdSimplex ℝ (Fin (2 * d + 1)), ∑ i, t.weights i • inclFirst d n (v i) ∈ ψ.target) ∧
    (∃ t : Fin (2 * d + 1) → ℝ, (∀ i, 0 < t i) ∧ ∑ i, t i = 1 ∧
      ψ x = ∑ i, t i • inclFirst d n (v i)) ∧
    ∀ t, SingularSimplex.toMap σ t = ψ.symm (∑ i, t.weights i • inclFirst d n (v i))

/-- `z` is a *fundamental cycle* of the (compact, irreducible) `d`-dimensional set `Z ⊆ M`:
an integral `2d`-cycle supported in `Z` whose image in the local homology
`H_{2d}(Z, Z ∖ {x}; ℤ)` is the complex local orientation class at every regular point `x` of
`Z` of dimension `d`, i.e. `z = σ + ∂w + u` with `σ` a local orientation simplex at `x`,
`w` supported in `Z` and `u` supported in `Z ∖ {x}`.  The homology class of such `z` is the
fundamental class `[Z] ∈ H_{2d}(Z; ℤ)`; for `Z = M` it is the fundamental class `[M]`. -/
def IsFundamentalCycle (Z : Set M) (d : ℕ) (z : SingularChains M (2 * d)) : Prop :=
  SSet.IsCycle _ z ∧ IsSupportedIn z Z ∧
    ∀ x, IsRegularPoint n Z d x → ∃ σ, IsLocalOrientationSimplex n Z d x σ ∧
      ∃ w : SingularChains M (2 * d + 1), IsSupportedIn w Z ∧
      ∃ u : SingularChains M (2 * d), IsSupportedIn u (Z \ {x}) ∧
        z = Finsupp.single σ 1 + SSet.chainBoundary _ (2 * d) w + u

/-- The rational cochain `c` of degree `p` represents the *Poincaré dual* of the fundamental
class of the `d`-dimensional set `Z` in the compact complex `n`-manifold `M`
(`p + 2d = 2n`): `⟨c ∪ b, [M]⟩ = ⟨b, [Z]⟩` for every rational `2d`-cocycle `b`.
Since the cup-product pairing on `H^*(M; ℚ)` is perfect, this determines the class of `c`;
for an algebraic subvariety `Z` it is the cycle class `cl(Z)`. -/
def IsPoincareDualOf (Z : Set M) (d : ℕ) {p : ℕ} (c : SingularCochains M ℚ p) : Prop :=
  ∃ h : 2 * n = p + 2 * d, ∃ zM : SingularChains M (2 * n),
    IsFundamentalCycle n Set.univ n zM ∧ ∃ zZ : SingularChains M (2 * d),
      IsFundamentalCycle n Z d zZ ∧
      ∀ b ∈ SSet.cocycles (singularSSet M) ℚ (2 * d),
        (c.cup b).eval (zM.cast _ h) = b.eval zZ

/-! ## C. Complex-valued differential forms on a complex manifold -/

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

/-- `Z ⊆ M` is a closed irreducible algebraic subvariety of codimension `k`: `ι(Z)` is a
Zariski-closed irreducible subset `W ⊆ ι(M)` of (Krull) dimension `n - k`. -/
def IsSubvarietyOfCodim {N : ℕ} (ι : M → ProjZariski N) (k : ℕ) (Z : Set M) : Prop :=
  ∃ W : Set (ProjZariski N), IsClosed W ∧ IsIrreducible W ∧ W ⊆ Set.range ι ∧
    topologicalKrullDim W = ((n - k : ℕ) : WithBot ℕ∞) ∧ Z = ι ⁻¹' W

/-- `A^k(X)`: the `ℚ`-span in `H^{2k}(M; ℚ)` of the cycle classes `cl(Z)` of the irreducible
algebraic subvarieties `Z` of codimension `k`. -/
def algebraicClasses {N : ℕ} (ι : M → ProjZariski N) (k : ℕ) :
    Submodule ℚ (SingularCohomology M ℚ (2 * k)) :=
  Submodule.span ℚ {x | ∃ Z, IsSubvarietyOfCodim n ι k Z ∧
    ∃ c : SSet.cocycles (singularSSet M) ℚ (2 * k), Submodule.Quotient.mk c = x ∧
      IsPoincareDualOf n Z (n - k) c.1}

end Projective

/-- **The Hodge conjecture.** For every non-singular complex projective variety `X`
(presented as a compact connected complex manifold `M` of dimension `n` with a projective
embedding `ι : M → ℙ^N` whose image is an algebraic set) and every `0 ≤ k ≤ n`, the Hodge classes
`Hdg^k(X) = H^{2k}(X; ℚ) ∩ H^{k,k}(X)` are exactly the `ℚ`-linear combinations of the classes
of algebraic subvarieties of codimension `k`.

[MathDB problem 315851](https://mathdb.com/p/315851) -/
abbrev Target : Prop :=
  ∀ (n N k : ℕ) (M : Type) [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
    [ChartedSpace (Fin n → ℂ) M] [IsManifold 𝓘(ℂ, Fin n → ℂ) ω M]
    (ι : M → ProjZariski N), IsProjectiveEmbedding n ι → k ≤ n →
      ({x | IsHodgeClass n x} : Set (SingularCohomology M ℚ (2 * k))) =
        (algebraicClasses n ι k : Set (SingularCohomology M ℚ (2 * k)))

end Problem
