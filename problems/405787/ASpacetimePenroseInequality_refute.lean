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

# The spacetime Penrose inequality (MathDB 405787)

MathDB's statement (https://mathdb.com/p/405787): let `(M, g, k)` be an asymptotically flat
initial data set satisfying the dominant energy condition, whose compact boundary `∂M` is
outermost and has every component marginally outer trapped (`θ₊ = 0`) or marginally inner
trapped (`θ₋ = 0`). Then the ADM mass satisfies `m ≥ √(A_min / 16π)`, where `A_min` is the least
area of a closed surface in `M` enclosing `∂M`, and equality holds only if `(M, g, k)` arises as
a spacelike hypersurface in a Schwarzschild spacetime of mass `m`. The problem is to prove the
inequality with its rigidity statement, or to give data satisfying the hypotheses that violate
it. This is Problem P3 of Coley, *Open problems in mathematical physics* (arXiv:1710.02105).

`Target` below is the inequality together with the rigidity statement; the refute obligation is
its negation, so a counterexample to either part refutes it.

## Modelling choices

* **Coordinates.** `M` is written in one Cartesian chart of `ℝ³` (`Fin 3 → ℝ`), with `g` and `k`
  fields of `3 × 3` matrices; curvature, divergence and mean curvature use the standard coordinate
  formulas. The sup norm of `Fin 3 → ℝ` is never used, only derivatives, Lebesgue measure and the
  explicit Euclidean radius `rad`.
* **Topology (a restriction).** `M` is the closed region `{f ≥ 0}` of `ℝ³` outside a bounded
  smooth domain `{f < 0}`, so `∂M = {f = 0}` (possibly disconnected) and `M` has one asymptotically
  flat end. MathDB allows any 3-manifold with compact boundary and one such end; exterior regions
  with handles are not covered here. A counterexample here refutes MathDB's conjecture; a proof
  here proves it for exterior regions in `ℝ³`. Data inside `{f < 0}` are arbitrary smooth
  extensions and play no role.
* **Surfaces** are regular level sets `{h = 0}` of smooth `h` with `{h ≤ 0}` bounded; the outward
  normal is `∇h / |∇h|_g`, the mean curvature `H = div_g(∇h / |∇h|_g)`, and `θ± = H ± tr_Σ k`.
  Components of a surface are its connected components (`connectedComponentIn`).
* **Area** of the boundary of a smooth bounded region `U` is its `g`-perimeter
  `sup { ∫_U ∂ᵢ(√det g Xⁱ) dx : X smooth, compactly supported, |X|_g ≤ 1 }`, which equals the
  Riemannian area of `∂U` when `∂U` is smooth (divergence theorem and Cauchy–Schwarz).
* **ADM energy–momentum** are MathDB's flux integrals over coordinate spheres, averaged over the
  shell `R < |x| < 2R`; whenever the sphere fluxes converge the averages converge to the same
  limit. The conclusion `0 ≤ E ∧ A_min ≤ 16π (E² − |P|²)` is `m = √(E² − |P|²) ≥ √(A_min/16π)`
  together with `E ≥ |P|`, which MathDB notes holds under the dominant energy condition.
* **Schwarzschild spacetime of mass `m > 0`** is its maximal (Kruskal) extension, in coordinates
  `(T, Y) ∈ ℝ × (ℝ³ ∖ 0)` with Kruskal `X = log |Y|` and the angular directions `Y / |Y|`:
  `ds² = F(r) (−dT² + dX²) + r² dΩ²`, `F(r) = (32 m³ / r) e^{−r/2m}`, where the areal radius `r > 0`
  solves `(r/2m − 1) e^{r/2m} = X² − T²`. These coordinates cover the whole maximal extension
  (both exteriors, the black and white hole regions and all horizons). Mass `0` is Minkowski
  space. "Arises as a spacelike hypersurface" means: a smooth map `Φ`, injective on `M`, with
  `Φ*(ds²) = g` on `M` and second fundamental form `k` with respect to the future unit normal.
* **Sign conventions.** Time reversal `T ↦ −T` is an isometry of both model spacetimes; it
  exchanges `θ₊` and `θ₋` and replaces `k` by `−k`, which leaves the hypotheses, `E`, `|P|` and the
  rigidity conclusion unchanged. So the sign convention for `k` does not affect the statement.

- problem_id: ASpacetimePenroseInequality_refute
- collection: authored
- question_id: authored:SpacetimePenroseInequality
- mathdb_number: 405787
- source: mathdb-lean
- source_locator: authored/SpacetimePenroseInequality.lean#Target
- prose: Spacetime Penrose inequality. For an asymptotically flat initial data set (M, g, k) satisfying the dominant energy condition, whose compact boundary is outermost and has every component marginally outer trapped (θ₊ = 0) or marginally inner trapped (θ₋ = 0), the ADM mass satisfies m ≥ √(A_min/16π), where A_min is the least area of a closed surface enclosing ∂M; equality holds only if (M, g, k) is a spacelike hypersurface in a Schwarzschild spacetime of mass m. Prove it with its rigidity statement, or give data satisfying the hypotheses that violate it.
- notes: MathDB 405787 -- https://mathdb.com/p/405787/spacetime-penrose-inequality ; Problem P3 of Coley, Open problems in mathematical physics -- https://arxiv.org/abs/1710.02105 ; Mars, Present status of the Penrose inequality -- https://arxiv.org/abs/0906.5566
- track: open
- answer_shape: refute
- pair_id: ASpacetimePenroseInequality
- pair_role: refute
- source_category: research open
- source_ams: 83
-/

open MeasureTheory Filter Topology

namespace Problem

/- ### Initial data in coordinates -/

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

/-- The energy density `μ = ½ (R + (tr K)² − |K|²)`. -/
noncomputable def energyDensity (g K : MatrixField) (x : E3) : ℝ :=
  (scalarCurvature g x + traceK g K x ^ 2 - normSqK g K x) / 2

/-- `πᵢⱼ = Kᵢⱼ − (tr K) gᵢⱼ`. -/
noncomputable def momentumTensor (g K : MatrixField) (i j : Fin 3) (x : E3) : ℝ :=
  K x i j - traceK g K x * g x i j

/-- The momentum density `J = div_g (K − (tr K) g)`, i.e. `Jᵢ = gʲᵏ ∇ₖ πᵢⱼ` with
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

/- ### Surfaces, expansions and area -/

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

/-- The closed exterior region `{f ≥ 0}`: the manifold `M`, with boundary `∂M = {f = 0}`. -/
def SmoothDomain.exterior (D : SmoothDomain) : Set E3 := {x | 0 ≤ D.f x}

/-- `|df|_g = √(gⁱʲ ∂ᵢf ∂ⱼf)`. -/
noncomputable def gradNorm (g : MatrixField) (f : E3 → ℝ) (x : E3) : ℝ :=
  Real.sqrt (∑ i, ∑ j, ginv g x i j * pd f i x * pd f j x)

/-- The `g`-unit normal `νⁱ = gⁱʲ ∂ⱼf / |df|_g` to the level sets of `f`, pointing towards
increasing `f`, i.e. out of `{f < 0}` and towards the asymptotic end. -/
noncomputable def unitNormal (g : MatrixField) (f : E3 → ℝ) (i : Fin 3) (x : E3) : ℝ :=
  (∑ j, ginv g x i j * pd f j x) / gradNorm g f x

/-- Mean curvature of the level set of `f` through `x` with respect to the outward normal:
`H = div_g ν = (√det g)⁻¹ ∂ᵢ(√det g νⁱ)`. It is `2/r` on round spheres in flat space. -/
noncomputable def meanCurvature (g : MatrixField) (f : E3 → ℝ) (x : E3) : ℝ :=
  (volDensity g x)⁻¹ * ∑ i, pd (fun y => volDensity g y * unitNormal g f i y) i x

/-- The trace of `K` over the tangent plane of the level set: `tr_Σ K = tr_g K − K(ν, ν)`. -/
noncomputable def tangentialTraceK (g K : MatrixField) (f : E3 → ℝ) (x : E3) : ℝ :=
  traceK g K x - ∑ i, ∑ j, K x i j * unitNormal g f i x * unitNormal g f j x

/-- The outer null expansion `θ₊ = H + tr_Σ K`. -/
noncomputable def outerExpansion (g K : MatrixField) (f : E3 → ℝ) (x : E3) : ℝ :=
  meanCurvature g f x + tangentialTraceK g K f x

/-- The inner null expansion `θ₋ = H − tr_Σ K`. -/
noncomputable def innerExpansion (g K : MatrixField) (f : E3 → ℝ) (x : E3) : ℝ :=
  meanCurvature g f x - tangentialTraceK g K f x

/-- Every connected component of the surface `S = {f = 0}` satisfies `P` at all its points with
`θ₊` or at all its points with `θ₋` (the same choice along a component). -/
def EachComponentSatisfies (g K : MatrixField) (f : E3 → ℝ) (S : Set E3)
    (P : ℝ → Prop) : Prop :=
  ∀ x ∈ S, (∀ y ∈ connectedComponentIn S x, P (outerExpansion g K f y)) ∨
    (∀ y ∈ connectedComponentIn S x, P (innerExpansion g K f y))

/-- A vector field admissible in the definition of perimeter: smooth, compactly supported,
with `|X|_g ≤ 1` everywhere. -/
def AdmissibleField (g : MatrixField) (X : E3 → E3) : Prop :=
  ContDiff ℝ (⊤ : ℕ∞) X ∧ HasCompactSupport X ∧ ∀ x, ∑ i, ∑ j, g x i j * X x i * X x j ≤ 1

/-- The `g`-area of the boundary of `U`, as its perimeter:
`sup { ∫_U ∂ᵢ(√det g Xⁱ) dx : X admissible } = sup { ∫_U div_g X dV_g }`. -/
noncomputable def area (g : MatrixField) (U : Set E3) : ℝ :=
  ⨆ X : {X : E3 → E3 // AdmissibleField g X},
    ∫ x in U, ∑ i, pd (fun y => volDensity g y * X.1 y i) i x

/-- `A_min`: the infimum of the areas of closed surfaces in `M` enclosing `∂M = ∂D`, i.e. smooth
surfaces whose exterior region lies in that of `∂M`. -/
noncomputable def minEnclosureArea (g : MatrixField) (D : SmoothDomain) : ℝ :=
  ⨅ D' : {D' : SmoothDomain // D'.outside ⊆ D.outside}, area g D'.1.inside

/-- `∂M` is outermost: no nonempty closed surface in `M ∖ ∂M` enclosing `∂M` has each of its
components satisfying `θ₊ ≤ 0` or `θ₋ ≤ 0`. -/
def Outermost (g K : MatrixField) (D : SmoothDomain) : Prop :=
  ¬ ∃ D' : SmoothDomain, D'.surface.Nonempty ∧ D'.surface ⊆ D.outside ∧
    D'.outside ⊆ D.outside ∧ EachComponentSatisfies g K D'.f D'.surface (· ≤ 0)

/- ### Asymptotics and ADM energy–momentum -/

/-- The coordinate shell `R < |x| < 2R`. -/
def shell (R : ℝ) : Set E3 := {x | R < rad x ∧ rad x < 2 * R}

/-- The ADM energy flux `(16π)⁻¹ ∮_{|x|=ρ} (∂ⱼgᵢⱼ − ∂ᵢgⱼⱼ) νⁱ dA`, averaged over
`ρ ∈ (R, 2R)` (by Fubini, `∫_shell F·x/|x| dx = ∫_R^{2R} ∮_{|x|=ρ} F·ν dA dρ`). -/
noncomputable def energyFlux (g : MatrixField) (R : ℝ) : ℝ :=
  (16 * Real.pi * R)⁻¹ * ∫ x in shell R,
    ∑ i, ∑ j, (pd (fun y => g y i j) j x - pd (fun y => g y j j) i x) * x i / rad x

/-- The ADM momentum flux `(8π)⁻¹ ∮_{|x|=ρ} (Kᵢⱼ − (tr K) gᵢⱼ) νʲ dA`, averaged over
`ρ ∈ (R, 2R)`. -/
noncomputable def momentumFlux (g K : MatrixField) (i : Fin 3) (R : ℝ) : ℝ :=
  (8 * Real.pi * R)⁻¹ * ∫ x in shell R, ∑ j, momentumTensor g K i j x * x j / rad x

/-- Asymptotic flatness as in MathDB 405787: for some `q > ½` and all `|x| ≥ r₀`,
`gᵢⱼ − δᵢⱼ = O₂(|x|⁻ᑫ)` and `Kᵢⱼ = O₁(|x|⁻ᑫ⁻¹)`, and `μ, J ∈ L¹`. Integrability is required on
`|x| ≥ r₀`; `μ` and `|J|_g` are continuous, so this is integrability on `M`, and Lebesgue measure
is comparable to `dV_g` there because `g → δ`. -/
def AsymptoticallyFlat (g K : MatrixField) : Prop :=
  ∃ q : ℝ, 1 / 2 < q ∧ ∃ C r₀ : ℝ, 0 < r₀ ∧
    (∀ x, r₀ ≤ rad x → ∀ i j k l : Fin 3,
      |g x i j - (1 : Matrix (Fin 3) (Fin 3) ℝ) i j| ≤ C * rad x ^ (-q) ∧
      |pd (fun y => g y i j) k x| ≤ C * rad x ^ (-q - 1) ∧
      |pd (pd (fun y => g y i j) k) l x| ≤ C * rad x ^ (-q - 2) ∧
      |K x i j| ≤ C * rad x ^ (-q - 1) ∧
      |pd (fun y => K y i j) k x| ≤ C * rad x ^ (-q - 2)) ∧
    IntegrableOn (energyDensity g K) {x | r₀ ≤ rad x} ∧
    IntegrableOn (momentumDensityNorm g K) {x | r₀ ≤ rad x}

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

/- ### Schwarzschild spacetime and spacelike hypersurfaces in it -/

/-- Spacetime coordinates `(T, Y₁, Y₂, Y₃)`. -/
abbrev E4 : Type := Fin 4 → ℝ

/-- A Lorentzian metric in spacetime coordinates. -/
abbrev SpacetimeMetric : Type := E4 → Matrix (Fin 4) (Fin 4) ℝ

/-- The spatial coordinates of a spacetime point, padded with `0` in slot `0`: `Ŷ₀ = 0`,
`Ŷ_μ = Y_μ` for `μ ≠ 0`. -/
noncomputable def spatial (p : E4) (μ : Fin 4) : ℝ := if μ = 0 then 0 else p μ

/-- `|Y|²`. -/
noncomputable def spatialNormSq (p : E4) : ℝ := ∑ μ, spatial p μ ^ 2

/-- `h(r) = (r/2m − 1) e^{r/2m}`, strictly increasing on `r > 0` from `h(0) = −1` to `∞`. -/
noncomputable def kruskalH (m r : ℝ) : ℝ := (r / (2 * m) - 1) * Real.exp (r / (2 * m))

/-- The areal radius `r > 0` with `h(r) = w`, for `w > −1`. -/
noncomputable def kruskalR (m w : ℝ) : ℝ := sInf {r : ℝ | 0 < r ∧ w ≤ kruskalH m r}

/-- The maximally extended Schwarzschild metric of mass `m > 0` in the coordinates
`(T, Y) ∈ ℝ × (ℝ³ ∖ 0)`, with Kruskal `X = log |Y|`, `dX = Y·dY / |Y|²` and the round metric of
the angular directions `dΩ² = (|Y|² |dY|² − (Y·dY)²) / |Y|⁴`:
`ds² = F (−dT² + dX²) + r² dΩ²`, `F = (32 m³ / r) e^{−r/2m}`, `(r/2m − 1) e^{r/2m} = X² − T²`. -/
noncomputable def kruskalMetric (m : ℝ) (p : E4) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun μ ν =>
    let s := spatialNormSq p
    let X := Real.log (Real.sqrt s)
    let r := kruskalR m (X ^ 2 - p 0 ^ 2)
    let F := 32 * m ^ 3 / r * Real.exp (-(r / (2 * m)))
    (if μ = 0 ∧ ν = 0 then -F else 0) +
      (F * spatial p μ * spatial p ν +
        r ^ 2 * ((if μ = ν ∧ μ ≠ 0 then s else 0) - spatial p μ * spatial p ν)) / s ^ 2

/-- The Minkowski metric `diag(−1, 1, 1, 1)`. -/
def minkowskiMetric (_p : E4) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.diagonal fun μ => if μ = 0 then -1 else 1

/-- Schwarzschild spacetime of mass `m ≥ 0`: Kruskal for `m > 0`, Minkowski for `m = 0`. -/
noncomputable def schwarzschildMetric (m : ℝ) : SpacetimeMetric :=
  if m = 0 then minkowskiMetric else kruskalMetric m

/-- Where the coordinates of `schwarzschildMetric m` are valid: everywhere for `m = 0`; for
`m > 0`, `Y ≠ 0` and `X² − T² > −1` (i.e. `r > 0`), the whole maximal extension. -/
def schwarzschildDomain (m : ℝ) : Set E4 :=
  {p | m = 0 ∨ (0 < spatialNormSq p ∧ -1 < Real.log (Real.sqrt (spatialNormSq p)) ^ 2 - p 0 ^ 2)}

/-- The coordinate partial derivative `∂_μ F (p)` on spacetime. -/
noncomputable def pd4 (F : E4 → ℝ) (μ : Fin 4) (p : E4) : ℝ :=
  fderiv ℝ F p (Pi.single μ 1)

/-- Christoffel symbols `Γ^μ_{αβ}` of a spacetime metric. -/
noncomputable def christoffel4 (G : SpacetimeMetric) (μ α β : Fin 4) (p : E4) : ℝ :=
  (1 / 2) * ∑ ν, (G p)⁻¹ μ ν *
    (pd4 (fun q => G q β ν) α p + pd4 (fun q => G q α ν) β p - pd4 (fun q => G q α β) ν p)

/-- `∂ᵢ Φ^μ` for a map `Φ : ℝ³ → ℝ⁴`. -/
noncomputable def dPhi (Φ : E3 → E4) (i : Fin 3) (μ : Fin 4) (x : E3) : ℝ :=
  pd (fun y => Φ y μ) i x

/-- `(g, K)` on `M` arises as a spacelike hypersurface in the spacetime `(dom, G)`: a smooth map
`Φ`, injective on `M` and mapping it into `dom`, with a future unit normal `n` (`G(n, n) = −1`,
`n ⊥ dΦ`, `n⁰ > 0`), such that `g = Φ*G` and `K` is the second fundamental form
`Kᵢⱼ = G(n, ∇_{∂ᵢ} ∂ⱼΦ)` on `M`. -/
def ArisesIn (G : SpacetimeMetric) (dom : Set E4) (g K : MatrixField) (M : Set E3) : Prop :=
  ∃ Φ : E3 → E4, ContDiff ℝ (⊤ : ℕ∞) Φ ∧ Set.InjOn Φ M ∧ Set.MapsTo Φ M dom ∧
    ∃ n : E3 → E4, ∀ x ∈ M,
      0 < n x 0 ∧
      ∑ μ, ∑ ν, G (Φ x) μ ν * n x μ * n x ν = -1 ∧
      (∀ i, ∑ μ, ∑ ν, G (Φ x) μ ν * n x μ * dPhi Φ i ν x = 0) ∧
      (∀ i j, g x i j = ∑ μ, ∑ ν, G (Φ x) μ ν * dPhi Φ i μ x * dPhi Φ j ν x) ∧
      (∀ i j, K x i j = ∑ μ, ∑ ν, G (Φ x) μ ν * n x μ *
        (pd (pd (fun y => Φ y ν) j) i x +
          ∑ α, ∑ β, christoffel4 G ν α β (Φ x) * dPhi Φ i α x * dPhi Φ j β x))

/- ### The conjecture -/

/-- **The spacetime Penrose inequality with rigidity (MathDB 405787).** For asymptotically flat
initial data satisfying the dominant energy condition on `M = {f ≥ 0}`, whose boundary
`∂M = {f = 0}` is outermost with every component marginally outer or inner trapped, and with ADM
energy `E` and momentum `P`:
`E ≥ 0` and `A_min ≤ 16π (E² − |P|²)`, i.e. `m = √(E² − |P|²) ≥ √(A_min / 16π)`; and if equality
holds, `(M, g, K)` arises as a spacelike hypersurface in Schwarzschild spacetime of mass `m`. -/
abbrev Target : Prop :=
  ¬ (
    ∀ (data : InitialData) (D : SmoothDomain),
      IsPreconnected D.outside →
      (∀ x ∈ D.exterior, DominantEnergyAt data.g data.K x) →
      EachComponentSatisfies data.g data.K D.f D.surface (· = 0) →
      Outermost data.g data.K D →
      ∀ (E : ℝ) (P : Fin 3 → ℝ),
        Tendsto (energyFlux data.g) atTop (𝓝 E) →
        (∀ i, Tendsto (momentumFlux data.g data.K i) atTop (𝓝 (P i))) →
        (0 ≤ E ∧ minEnclosureArea data.g D ≤ 16 * Real.pi * (E ^ 2 - ∑ i, P i ^ 2)) ∧
        (minEnclosureArea data.g D = 16 * Real.pi * (E ^ 2 - ∑ i, P i ^ 2) →
          ArisesIn (schwarzschildMetric (Real.sqrt (E ^ 2 - ∑ i, P i ^ 2)))
            (schwarzschildDomain (Real.sqrt (E ^ 2 - ∑ i, P i ^ 2)))
            data.g data.K D.exterior)
  )

end Problem

/-
- source_version: (unreleased)
-/
