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

import FormalConjecturesUtil

/-!
Stated in this library, not converted from another corpus: `source` is this
repository, `source_locator` this file, and `source_version` the commit that
holds it.

# The Penrose inequality for general initial data

Problem P3 of *Open problems in mathematical physics* (Coley, arXiv:1710.02105):
"Find a proof of the Penrose inequality or present a counterexample in the general case."
The Riemannian (time-symmetric, `K = 0`) case is a theorem (Huisken–Ilmanen 2001,
Bray 2001); the general case is open.

## The statement formalized

We follow M. Mars, *Present status of the Penrose inequality*, Class. Quantum Grav. 26
(2009) 193001 (arXiv:0906.5566), §2 and inequality (21), which is equivalent to his (22):

> Let `(Σ, g, K)` be an asymptotically flat initial data set satisfying the dominant energy
> condition, and `S` a weakly outer trapped surface (`θ₊ = H + tr_S K ≤ 0`) bounding,
> together with infinity, the exterior region. Then
> `M_ADM ≥ √(A_min(S) / 16π)`,
> where `A_min(S)` is the least area of a surface enclosing `S`.

Equivalence of (21) and (22): every weakly outer trapped boundary `S` is enclosed by the
outermost MOTS `∂T⁺`, so every enclosure of `∂T⁺` encloses `S` and `A_min(S) ≤ A_min(∂T⁺)`;
conversely `∂T⁺` is itself weakly outer trapped.

The version with the horizon area `|∂T⁺|` in place of `A_min` is false (Ben-Dov 2004), and so
are the Bray–Khuri generalized-horizon version (Carrasco–Mars 2010) and the version with charge
conjectured by Gibbons (Dain–Weinstein–Yamada 2011). None of those is stated here.

## Modelling choices

* **Coordinates.** Everything is written in one Cartesian chart `x ∈ ℝ³`, with `g` and `K`
  fields of `3 × 3` matrices. Curvature, divergence and mean curvature use the standard
  coordinate formulas. `ℝ³` is modelled as `Fin 3 → ℝ`; its norm (the sup norm) is never used,
  only derivatives, Lebesgue measure and the explicit Euclidean radius `rad`.
* **Topology (a restriction).** The data live on `ℝ³`, and only the exterior region
  `{f ≥ 0}` of `S = {f = 0}` matters: the dominant energy condition is assumed there only,
  and the data inside `S` are arbitrary. This covers Penrose's original setting (data on
  `ℝ³`, e.g. collapsing matter) and data with an inner trapped boundary and other ends cut
  away, but not exterior regions with nontrivial topology (handles outside `S`). A
  counterexample here is a counterexample to the general conjecture; a proof here proves the
  conjecture for exterior regions embedded in `ℝ³`.
* **Surfaces** are regular level sets `{f = 0}` of smooth `f` with `{f ≤ 0}` bounded: the
  region inside is `{f < 0}`, the outward normal is `∇f / |∇f|_g`, and the mean curvature is
  `H = div_g(∇f / |∇f|_g)`.
* **Area** of the boundary of a smooth bounded region `U` is its `g`-perimeter,
  `sup { ∫_U div_g X dV_g : X smooth, compactly supported, |X|_g ≤ 1 }`, which equals the
  Riemannian area of `∂U` when `∂U` is smooth. Since `dV_g = √det g dx`,
  `∫_U div_g X dV_g = ∫_U ∂ᵢ(√det g Xⁱ) dx`.
* **Minimal enclosure.** `A_min(S)` is the infimum of the areas of smooth surfaces `S'` whose
  exterior lies in that of `S`. Mars' minimizing enclosure is `C^{1,1}` and is approximated in
  area from outside by smooth enclosures, so the infimum is his `A_min`.
* **ADM energy–momentum** are defined by the usual flux integrals over coordinate spheres,
  averaged over the shell `R < |x| < 2R` (by Fubini, `∫_shell F·x/|x| dx = ∫_R^{2R} ∮_{S_ρ} F·ν dρ`),
  which has the same limit whenever the sphere fluxes converge. Decay rates are Mars' (19)–(20).
  The conclusion `0 ≤ E ∧ A_min ≤ 16π (E² − |P|²)` is `M_ADM = √(E² − |P|²) ≥ √(A_min/16π)`
  with `(E, P)` future-directed; `E ≥ |P|` alone is the (proved) spacetime positive mass theorem.
* **Sign conventions.** The statement quantifies over all `K`, and replacing `K` by `−K` fixes
  the dominant energy condition, `E` and `|P|` while exchanging `θ₊` and `θ₋`, so the choice of
  sign convention for `K` does not change the meaning.

- problem_id: APenroseInequality_refute
- collection: authored
- question_id: authored:PenroseInequality
- source: mathdb-lean
- source_locator: authored/PenroseInequality.lean#Target
- prose: The Penrose inequality for general (non-time-symmetric) initial data. If (M, g, K) is an asymptotically flat initial data set satisfying the dominant energy condition and S is a weakly outer trapped surface (outer null expansion θ₊ = H + tr_S K ≤ 0) bounding the exterior region, then the ADM mass satisfies M_ADM ≥ √(A_min(S)/16π), where A_min(S) is the least area of a surface enclosing S. Proved in the Riemannian case K = 0 (Huisken–Ilmanen, Bray); open in general. Prove it or give a counterexample.
- notes: Problem P3 of Coley, Open problems in mathematical physics -- https://arxiv.org/abs/1710.02105 ; statement after Mars, Present status of the Penrose inequality, §2, (21)–(22) -- https://arxiv.org/abs/0906.5566
- track: open
- answer_shape: refute
- pair_id: APenroseInequality
- pair_role: refute
- source_category: research open
- source_ams: 83
-/

open MeasureTheory Filter Topology

namespace Problem

/-- Cartesian coordinates on `ℝ³`. -/
abbrev E3 : Type := Fin 3 → ℝ

/-- A field of `3 × 3` real matrices on `ℝ³` (a metric or a second fundamental form in
coordinates). -/
abbrev MatrixField : Type := E3 → Matrix (Fin 3) (Fin 3) ℝ

/-- The Euclidean radius `r = |x|`. -/
noncomputable def rad (x : E3) : ℝ := Real.sqrt (∑ i, x i ^ 2)

/-- The coordinate partial derivative `∂ₖ f (x)`. -/
noncomputable def pd (f : E3 → ℝ) (k : Fin 3) (x : E3) : ℝ :=
  fderiv ℝ f x (Pi.single k 1)

/-- The inverse metric `g^{ij}`. -/
noncomputable def ginv (g : MatrixField) (x : E3) : Matrix (Fin 3) (Fin 3) ℝ := (g x)⁻¹

/-- The Riemannian volume density `√det g`. -/
noncomputable def volDensity (g : MatrixField) (x : E3) : ℝ := Real.sqrt (g x).det

/-- Christoffel symbols `Γᵏᵢⱼ = ½ gᵏˡ (∂ᵢ gⱼₗ + ∂ⱼ gᵢₗ − ∂ₗ gᵢⱼ)`. -/
noncomputable def christoffel (g : MatrixField) (k i j : Fin 3) (x : E3) : ℝ :=
  (1 / 2) * ∑ l, ginv g x k l *
    (pd (fun y => g y j l) i x + pd (fun y => g y i l) j x - pd (fun y => g y i j) l x)

/-- Ricci curvature `Rᵢⱼ = ∂ₖΓᵏᵢⱼ − ∂ⱼΓᵏᵢₖ + ΓᵏₖₗΓˡᵢⱼ − ΓᵏⱼₗΓˡᵢₖ`. -/
noncomputable def ricci (g : MatrixField) (i j : Fin 3) (x : E3) : ℝ :=
  ∑ k, (pd (christoffel g k i j) k x - pd (christoffel g k i k) j x +
    ∑ l, (christoffel g k k l x * christoffel g l i j x -
      christoffel g k j l x * christoffel g l i k x))

/-- Scalar curvature `R = gⁱʲ Rᵢⱼ`. -/
noncomputable def scalarCurvature (g : MatrixField) (x : E3) : ℝ :=
  ∑ i, ∑ j, ginv g x i j * ricci g i j x

/-- `tr_g K = gⁱʲ Kᵢⱼ`. -/
noncomputable def traceK (g K : MatrixField) (x : E3) : ℝ :=
  ∑ i, ∑ j, ginv g x i j * K x i j

/-- `|K|²_g = gⁱᵏ gʲˡ Kᵢⱼ Kₖₗ`. -/
noncomputable def normSqK (g K : MatrixField) (x : E3) : ℝ :=
  ∑ i, ∑ j, ∑ k, ∑ l, ginv g x i k * ginv g x j l * K x i j * K x k l

/-- The energy density `μ = ½ (R + (tr K)² − |K|²)` (the Hamiltonian constraint). -/
noncomputable def energyDensity (g K : MatrixField) (x : E3) : ℝ :=
  (scalarCurvature g x + traceK g K x ^ 2 - normSqK g K x) / 2

/-- `πᵢⱼ = Kᵢⱼ − (tr K) gᵢⱼ`. -/
noncomputable def momentumTensor (g K : MatrixField) (i j : Fin 3) (x : E3) : ℝ :=
  K x i j - traceK g K x * g x i j

/-- The momentum density `Jᵢ = gʲᵏ ∇ₖ πᵢⱼ` (the momentum constraint), with
`∇ₖ πᵢⱼ = ∂ₖ πᵢⱼ − Γˡₖᵢ πₗⱼ − Γˡₖⱼ πᵢₗ`. -/
noncomputable def momentumDensity (g K : MatrixField) (i : Fin 3) (x : E3) : ℝ :=
  ∑ j, ∑ k, ginv g x j k *
    (pd (momentumTensor g K i j) k x -
      ∑ l, (christoffel g l k i x * momentumTensor g K l j x +
        christoffel g l k j x * momentumTensor g K i l x))

/-- `|J|_g = √(gⁱʲ Jᵢ Jⱼ)`. -/
noncomputable def momentumDensityNorm (g K : MatrixField) (x : E3) : ℝ :=
  Real.sqrt (∑ i, ∑ j, ginv g x i j * momentumDensity g K i x * momentumDensity g K j x)

/-- The dominant energy condition `μ ≥ |J|_g` at `x`. -/
def DominantEnergyAt (g K : MatrixField) (x : E3) : Prop :=
  momentumDensityNorm g K x ≤ energyDensity g K x

/-- A bounded region of `ℝ³` with smooth boundary, given as `{f < 0}` for a smooth `f` having
`0` as a regular value and `{f ≤ 0}` bounded. Its boundary surface is `{f = 0}`. -/
structure SmoothDomain where
  /-- The defining function. -/
  f : E3 → ℝ
  smooth : ContDiff ℝ (⊤ : ℕ∞) f
  regular : ∀ x, f x = 0 → fderiv ℝ f x ≠ 0
  bounded : Bornology.IsBounded {x | f x ≤ 0}

/-- The region inside the surface, `{f < 0}`. -/
def SmoothDomain.inside (D : SmoothDomain) : Set E3 := {x | D.f x < 0}

/-- The region outside the surface, `{f > 0}`, which contains the asymptotic end. -/
def SmoothDomain.outside (D : SmoothDomain) : Set E3 := {x | 0 < D.f x}

/-- The boundary surface `{f = 0}`. -/
def SmoothDomain.surface (D : SmoothDomain) : Set E3 := {x | D.f x = 0}

/-- `|df|_g = √(gⁱʲ ∂ᵢf ∂ⱼf)`. -/
noncomputable def gradNorm (g : MatrixField) (f : E3 → ℝ) (x : E3) : ℝ :=
  Real.sqrt (∑ i, ∑ j, ginv g x i j * pd f i x * pd f j x)

/-- The `g`-unit normal `νⁱ = gⁱʲ ∂ⱼf / |df|_g` to the level sets of `f`, pointing towards
increasing `f`, i.e. out of `{f < 0}`. It is smooth near any regular level set. -/
noncomputable def unitNormal (g : MatrixField) (f : E3 → ℝ) (i : Fin 3) (x : E3) : ℝ :=
  (∑ j, ginv g x i j * pd f j x) / gradNorm g f x

/-- Mean curvature of the level set of `f` through `x`, with respect to the outward normal:
`H = div_g ν = (√det g)⁻¹ ∂ᵢ(√det g νⁱ)`. Positive (`2/r`) on round spheres in flat space. -/
noncomputable def meanCurvature (g : MatrixField) (f : E3 → ℝ) (x : E3) : ℝ :=
  (volDensity g x)⁻¹ * ∑ i, pd (fun y => volDensity g y * unitNormal g f i y) i x

/-- The trace of `K` over the tangent plane of the level set: `tr_S K = tr_g K − K(ν, ν)`. -/
noncomputable def tangentialTraceK (g K : MatrixField) (f : E3 → ℝ) (x : E3) : ℝ :=
  traceK g K x - ∑ i, ∑ j, K x i j * unitNormal g f i x * unitNormal g f j x

/-- The outer null expansion `θ₊ = H + tr_S K` of the level set of `f` through `x`. -/
noncomputable def outerExpansion (g K : MatrixField) (f : E3 → ℝ) (x : E3) : ℝ :=
  meanCurvature g f x + tangentialTraceK g K f x

/-- A vector field admissible in the definition of perimeter: smooth, compactly supported,
with `|X|_g ≤ 1` everywhere. -/
def AdmissibleField (g : MatrixField) (X : E3 → E3) : Prop :=
  ContDiff ℝ (⊤ : ℕ∞) X ∧ HasCompactSupport X ∧ ∀ x, ∑ i, ∑ j, g x i j * X x i * X x j ≤ 1

/-- The `g`-area of the boundary of `U`, as its perimeter:
`sup { ∫_U ∂ᵢ(√det g Xⁱ) dx : X admissible } = sup { ∫_U div_g X dV_g }`. -/
noncomputable def area (g : MatrixField) (U : Set E3) : ℝ :=
  ⨆ X : {X : E3 → E3 // AdmissibleField g X},
    ∫ x in U, ∑ i, pd (fun y => volDensity g y * X.1 y i) i x

/-- `A_min(S)`: the infimum of the areas of smooth surfaces enclosing `S = ∂D`, i.e. whose
exterior region lies in that of `S`. -/
noncomputable def minEnclosureArea (g : MatrixField) (D : SmoothDomain) : ℝ :=
  ⨅ D' : {D' : SmoothDomain // D'.outside ⊆ D.outside}, area g D'.1.inside

/-- The coordinate shell `R < |x| < 2R`. -/
def shell (R : ℝ) : Set E3 := {x | R < rad x ∧ rad x < 2 * R}

/-- The ADM energy flux `(16π)⁻¹ ∮_{S_ρ} (∂ⱼgᵢⱼ − ∂ᵢgⱼⱼ) νⁱ dA`, averaged over `ρ ∈ (R, 2R)`. -/
noncomputable def energyFlux (g : MatrixField) (R : ℝ) : ℝ :=
  (16 * Real.pi * R)⁻¹ * ∫ x in shell R,
    ∑ i, ∑ j, (pd (fun y => g y i j) j x - pd (fun y => g y j j) i x) * x i / rad x

/-- The ADM momentum flux `(8π)⁻¹ ∮_{S_ρ} (Kᵢⱼ − (tr K) gᵢⱼ) νʲ dA`, averaged over
`ρ ∈ (R, 2R)`. -/
noncomputable def momentumFlux (g K : MatrixField) (i : Fin 3) (R : ℝ) : ℝ :=
  (8 * Real.pi * R)⁻¹ * ∫ x in shell R, ∑ j, momentumTensor g K i j x * x j / rad x

/-- Asymptotic flatness in the sense of Mars (19)–(20): for `|x| ≥ r₀`,
`gᵢⱼ − δᵢⱼ = O(r⁻¹)`, `∂g = O(r⁻²)`, `∂∂g = O(r⁻³)`, `K = O(r⁻²)`, `∂K = O(r⁻³)`, and the
constraints `R(g) = O(r⁻⁴)`, `J = O(r⁻⁴)`. -/
def AsymptoticallyFlat (g K : MatrixField) : Prop :=
  ∃ C r₀ : ℝ, 0 < r₀ ∧ ∀ x, r₀ ≤ rad x → ∀ i j k l : Fin 3,
    |g x i j - (1 : Matrix (Fin 3) (Fin 3) ℝ) i j| ≤ C / rad x ∧
    |pd (fun y => g y i j) k x| ≤ C / rad x ^ 2 ∧
    |pd (pd (fun y => g y i j) k) l x| ≤ C / rad x ^ 3 ∧
    |K x i j| ≤ C / rad x ^ 2 ∧
    |pd (fun y => K y i j) k x| ≤ C / rad x ^ 3 ∧
    |scalarCurvature g x| ≤ C / rad x ^ 4 ∧
    |momentumDensity g K i x| ≤ C / rad x ^ 4

/-- Smooth asymptotically flat initial data `(g, K)` on `ℝ³`: `g` a Riemannian metric and `K` a
symmetric 2-tensor. -/
structure InitialData where
  /-- The Riemannian metric `gᵢⱼ`. -/
  g : MatrixField
  /-- The second fundamental form `Kᵢⱼ` of the slice in spacetime. -/
  K : MatrixField
  g_smooth : ∀ i j, ContDiff ℝ (⊤ : ℕ∞) (fun x => g x i j)
  K_smooth : ∀ i j, ContDiff ℝ (⊤ : ℕ∞) (fun x => K x i j)
  g_posDef : ∀ x, (g x).PosDef
  K_symm : ∀ x, (K x).IsSymm
  asymptoticallyFlat : AsymptoticallyFlat g K

/-- **The Penrose inequality.** For asymptotically flat initial data satisfying the dominant
energy condition outside a weakly outer trapped surface `S = ∂D` (`θ₊ ≤ 0` on `S`, the
exterior of `S` connected), with ADM energy `E` and momentum `P`:
`E ≥ 0` and `16π (E² − |P|²) ≥ A_min(S)`, i.e. `M_ADM ≥ √(A_min(S) / 16π)`. -/
abbrev Target : Prop :=
  ¬ (
    ∀ (data : InitialData) (D : SmoothDomain),
      IsPreconnected D.outside →
      (∀ x, 0 ≤ D.f x → DominantEnergyAt data.g data.K x) →
      (∀ x ∈ D.surface, outerExpansion data.g data.K D.f x ≤ 0) →
      ∀ (E : ℝ) (P : Fin 3 → ℝ),
        Tendsto (energyFlux data.g) atTop (𝓝 E) →
        (∀ i, Tendsto (momentumFlux data.g data.K i) atTop (𝓝 (P i))) →
        0 ≤ E ∧ minEnclosureArea data.g D ≤ 16 * Real.pi * (E ^ 2 - ∑ i, P i ^ 2)
  )

end Problem

/-
- source_version: (unreleased)
-/
