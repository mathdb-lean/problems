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

import Mathlib.Algebra.Category.ModuleCat.AB
import Mathlib.AlgebraicTopology.SingularHomology.Basic
import Mathlib.Geometry.Manifold.MFDeriv.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

/-!
# The metric Strominger–Yau–Zaslow conjecture

- problem_id: AMetricSYZ
- collection: authored
- question_id: authored:MetricSYZ
- source: mathdb-lean
- source_locator: problems/397030/AMetricSYZ.lean#Problem.Target
- track: open
- answer_shape: proof

MathDB record: [Strominger–Yau–Zaslow conjecture (number 397030)](https://mathdb.com/p/397030)

Source kind: open conjecture; 2026 preprints claim a proof for families meromorphic at `t = 0`

References:
* Y. Li, *Valuative independence and metric SYZ conjecture*, Conjecture 1.1 (the statement),
  Theorems 1.4 and 1.8. <https://arxiv.org/abs/2605.00516>
* H. Blum, Y. Liu, *Valuative independence for Calabi–Yau varieties*, Theorem 1.3 and §1.3 (the
  remaining input to Li's claimed proof). <https://arxiv.org/abs/2604.27890>
* P. Engel, M. Mauri, *Hyperkähler SYZ conjecture*, Theorem 3.2 (restatement of the result of Li and
  Blum–Liu, with the common phase). <https://arxiv.org/abs/2610.12277>
* Y. Li, *Survey on the metric SYZ conjecture and non-archimedean geometry*, §2.5 (strong and weak
  versions) and §3 (large complex structure limits). <https://arxiv.org/abs/2204.11363>
* K. Goto, Y. Odaka, *Special Lagrangian fibrations, Berkovich retraction, and crystallographic
  groups*, Conjecture 1.1 (maximality through the monodromy). <https://arxiv.org/abs/2206.14474>

## Statement and modelling choices

For every polarized maximal degeneration `(π : X → Δ*, L)` of Calabi–Yau `n`-folds, `n ≥ 2`, and
every `ε > 0` there is `r > 0` such that for `0 < |t| < r` an open subset `U_t ⊆ X_t` with `∫_{U_t}
ω_tⁿ ≥ (1 - ε) ∫_{X_t} ω_tⁿ` has a smooth fibration `U_t → B_t` whose fibres are special Lagrangian
`n`-tori of a common phase. This is the conjecture displayed on the MathDB page (the "weak metric
version" of Li's survey). The stronger forms on the page (Gromov–Hausdorff collapse, global
fibrations, duality with the mirror) are not part of it.

* **The family.** `X` is a complex manifold of dimension `n + 1` and `π : X → Δ*` is a proper
  holomorphic submersion with connected fibres. `L` is an arbitrary holomorphic line bundle, given
  by transition functions, and is ample on every fibre; for proper `π` this is relative ampleness,
  which is what makes `π` projective. Ampleness is expressed by a hermitian metric of positive
  curvature (Kodaira's embedding theorem). Nothing is assumed about the behaviour of the family at
  `t = 0`, as on the page and in Goto–Odaka's Conjecture 1.1. Li takes the family to be meromorphic
  at `0`, and the proof claimed by Li and Blum–Liu (not checked here) is for that case. The general
  case is expected to reduce to it, after a finite base change, by a big Picard theorem for moduli
  of polarized varieties (compare Y. Deng, S. Lu, R. Sun, K. Zuo,
  <https://arxiv.org/abs/1911.02973>), but no source for this reduction is known to the author of
  this file.
* **Calabi–Yau** means, as on the page, that the canonical bundle of each fibre is trivial: there is
  a nowhere-vanishing holomorphic `n`-form. Fibres are Kähler because `L` is positive on them.
  Neither `h^{i,0} = 0` nor holonomy equal to `SU(n)` is assumed; the page uses `h^{i,0} = 0` only
  in the stronger collapsing form.
* **Maximal degeneration** is the condition on the page: after a finite base change, the monodromy
  `T` on `Hⁿ(X_t, ℚ)` satisfies `(T - 1)ⁿ ≠ 0` and `(T - 1)ⁿ⁺¹ = 0`. The base change `t = s^k`
  replaces `T` by `T^k`. `Hⁿ(X_t, ℚ)` is the dual of singular homology with rational coefficients,
  and `T` is induced by parallel transport once around the circle through `t`. Li defines maximality
  by the dimension `n` of the essential skeleton; for degenerations of K-trivial varieties the two
  are equivalent by J. Kollár, R. Laza, G. Saccà, C. Voisin, *Remarks on degenerations of
  hyper-Kähler manifolds*, Theorem 6.11 (Nicaise–Xu), <https://arxiv.org/abs/1704.02731>. The page's
  definition is used here.
* **The metric.** `ω_t` is the curvature form of a hermitian metric on `L|X_t`; on a compact Kähler
  manifold these are exactly the closed real `(1,1)`-forms in `2π c₁(L|X_t)`. It is required to be
  positive and Ricci-flat, `i∂∂̄ log det(ω_t) = 0`. By Yau's theorem it exists and is unique;
  `Target` quantifies over all such metrics, that is, over this one.
* **`Ω_t`** is any nowhere-vanishing holomorphic `n`-form on `X_t`; it is unique up to a constant.
* **Volumes** are `∫ ω_tⁿ`, computed in holomorphic coordinates as the supremum over finite disjoint
  families of measurable pieces of coordinate patches.
* **The fibration.** `B_t` is a smooth Hausdorff second countable `n`-manifold and `U_t → B_t` is a
  smooth fibre bundle with fibre `ℝⁿ/ℤⁿ`. The phase may depend on `t`, not on the fibre. For `ε ≥ 1`
  the assertion follows from the case `ε < 1`; the definition makes `U_t` nonempty in every case.
* **Normalisation.** Li uses the class `c₁(L)/|log |t||` and the measure `Ω_t ∧ Ω̄_t`. Rescaling
  `ω_t` changes neither the special Lagrangian condition nor ratios of volumes, and `ω_tⁿ` is a
  constant multiple of `Ω_t ∧ Ω̄_t`, so this is the same statement.

Forms on a fibre are described through all its holomorphic coordinate patches `σ : W → X_t`,
`W ⊆ ℂⁿ` open.
-/

open CategoryTheory MeasureTheory Complex
open scoped ENNReal ContDiff Manifold

noncomputable section

namespace Problem

/-- The model space `ℂᵐ` of complex manifolds of dimension `m`. -/
abbrev Cn (m : ℕ) : Type := EuclideanSpace ℂ (Fin m)

/-- The model space `ℝᵐ` of real manifolds of dimension `m`. -/
abbrev Rn (m : ℕ) : Type := EuclideanSpace ℝ (Fin m)

/-- The punctured unit disc `Δ*`. -/
def puncturedDisc : Set ℂ := {t | t ≠ 0 ∧ ‖t‖ < 1}

/-! ## A. Calculus on open subsets of `ℂᵐ` -/

section Calculus

variable {m : ℕ}

/-- The real second derivative of `f` at `y` in the directions `u, v`. -/
def hess (f : (Fin m → ℂ) → ℝ) (y u v : Fin m → ℂ) : ℝ := iteratedFDeriv ℝ 2 f y ![u, v]

/-- The real `2`-form `i∂∂̄f` at `y`, evaluated on `u, v`. For `f = ∑ |z_j|²` it is
`2 ∑ dx_j ∧ dy_j`. -/
def ddc (f : (Fin m → ℂ) → ℝ) (y u v : Fin m → ℂ) : ℝ :=
  (hess f y (I • u) v - hess f y u (I • v)) / 2

/-- The complex Hessian `(∂²f / ∂z_j ∂z̄_k)`. -/
def complexHessian (f : (Fin m → ℂ) → ℝ) (y : Fin m → ℂ) : Matrix (Fin m) (Fin m) ℂ :=
  Matrix.of fun j k =>
    ((hess f y (Pi.single j 1) (Pi.single k 1) + hess f y (Pi.single j I) (Pi.single k I) : ℝ) +
      I * (hess f y (Pi.single j 1) (Pi.single k I) -
        hess f y (Pi.single j I) (Pi.single k 1) : ℝ)) / 4

/-- The determinant of the complex Hessian, a real number since the matrix is hermitian. -/
def detHessian (f : (Fin m → ℂ) → ℝ) (y : Fin m → ℂ) : ℝ := (complexHessian f y).det.re

end Calculus

/-! ## B. Polarized families over the punctured disc -/

section Family

variable (n : ℕ) (X : Type) [TopologicalSpace X] [ChartedSpace (Cn (n + 1)) X]

/-- A holomorphic line bundle on the complex manifold `X`, given by an open cover `U i` and nowhere
vanishing holomorphic transition functions `g i j` on `U i ∩ U j` satisfying the cocycle condition.
Sections are families of functions `s i` on `U i` with `s i = g i j * s j`. -/
structure LineBundle where
  /-- The index set of the cover. -/
  ι : Type
  /-- The open cover. -/
  U : ι → Set X
  /-- The transition functions. -/
  g : ι → ι → X → ℂ
  isOpen : ∀ i, IsOpen (U i)
  cover : ∀ x, ∃ i, x ∈ U i
  holomorphic : ∀ i j, MDifferentiableOn 𝓘(ℂ, Cn (n + 1)) 𝓘(ℂ) (g i j) (U i ∩ U j)
  ne_zero : ∀ i j, ∀ x ∈ U i ∩ U j, g i j x ≠ 0
  cocycle : ∀ i j k, ∀ x ∈ U i ∩ U j ∩ U k, g i j x * g j k x = g i k x

variable {X}

/-- `π : X → ℂ` is a proper holomorphic submersion onto the punctured unit disc with connected
(in particular nonempty) fibres. -/
def IsSmoothFamily (π : X → ℂ) : Prop :=
  MDifferentiable 𝓘(ℂ, Cn (n + 1)) 𝓘(ℂ) π ∧
  (∀ x, π x ∈ puncturedDisc) ∧
  (∀ x, Function.Surjective (mfderiv 𝓘(ℂ, Cn (n + 1)) 𝓘(ℂ) π x)) ∧
  (∀ K ⊆ puncturedDisc, IsCompact K → IsCompact (π ⁻¹' K)) ∧
  ∀ t ∈ puncturedDisc, IsConnected (π ⁻¹' {t})

variable {n} (π : X → ℂ) (t : ℂ)

/-- A holomorphic coordinate patch `σ : W → X_t` of the fibre `X_t = π⁻¹(t)`, with `W ⊆ ℂⁿ` open: an
injective holomorphic immersion into `X` with values in `X_t`. As `dim X_t = n`, it is a
biholomorphism onto an open subset of `X_t`. -/
structure Patch where
  /-- The domain. -/
  W : Set (Fin n → ℂ)
  /-- The parametrisation. -/
  σ : (Fin n → ℂ) → X
  isOpen : IsOpen W
  holomorphic : MDifferentiableOn 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Cn (n + 1)) σ W
  immersion : ∀ y ∈ W, Function.Injective (mfderiv 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Cn (n + 1)) σ y)
  injOn : Set.InjOn σ W
  mapsTo : ∀ y ∈ W, π (σ y) = t

variable {π t}

/-- `Om` is a nowhere-vanishing holomorphic `n`-form on the fibre `X_t`: on each patch `c` it is
`Om c dz₁ ∧ … ∧ dz_n` with `Om c` holomorphic without zeros, and these expressions agree under
every holomorphic change of coordinates `τ`. -/
def IsHolomorphicVolumeForm (Om : Patch (n := n) π t → (Fin n → ℂ) → ℂ) : Prop :=
  (∀ c, DifferentiableOn ℂ (Om c) c.W) ∧
  (∀ c, ∀ y ∈ c.W, Om c y ≠ 0) ∧
  ∀ (c c' : Patch (n := n) π t) (O : Set (Fin n → ℂ)) (τ : (Fin n → ℂ) → (Fin n → ℂ)),
    IsOpen O → O ⊆ c.W → Set.MapsTo τ O c'.W → DifferentiableOn ℂ τ O →
    (∀ y ∈ O, c.σ y = c'.σ (τ y)) →
    ∀ y ∈ O, Om c y = Om c' (τ y) * LinearMap.det (fderiv ℂ τ y).toLinearMap

/-! ## C. Hermitian metrics on the polarization and Ricci-flat metrics -/

variable (L : LineBundle n X)

/-- The part of the patch `c` lying over the trivialising set `U i` of `L`. -/
def Patch.dom {L : LineBundle n X} (c : Patch (n := n) π t) (i : L.ι) : Set (Fin n → ℂ) :=
  c.W ∩ c.σ ⁻¹' L.U i

/-- `φ` is the weight of a smooth hermitian metric on `L|X_t`: the metric is `|s|² = e^{-φ i} |s
i|²` over `U i`, so the functions `φ i` are smooth on `U i ∩ X_t` and `φ j = φ i - log |g i j|²` on
overlaps. The curvature form is `ω = i∂∂̄(φ i)`, which does not depend on `i`. -/
def IsWeight (t : ℂ) (φ : L.ι → X → ℝ) : Prop :=
  (∀ i j, ∀ x ∈ L.U i ∩ L.U j, π x = t → φ j x = φ i x - Real.log (normSq (L.g i j x))) ∧
  ∀ (c : Patch (n := n) π t) (i : L.ι), ContDiffOn ℝ ∞ (φ i ∘ c.σ) (c.dom i)

/-- `φ` is the weight of a hermitian metric on `L|X_t` whose curvature form `ω` is positive,
`ω(u, Iu) > 0`; that is, `ω` is a Kähler form (in the class `2π c₁(L|X_t)`). -/
def IsPositiveWeight (t : ℂ) (φ : L.ι → X → ℝ) : Prop :=
  IsWeight (π := π) L t φ ∧
  ∀ (c : Patch (n := n) π t) (i : L.ι), ∀ y ∈ c.dom i, ∀ u ≠ 0, 0 < ddc (φ i ∘ c.σ) y u (I • u)

/-- `ω_t = i∂∂̄φ` is the Ricci-flat Kähler form in `2π c₁(L|X_t)`: it is positive and its Ricci form
`-i∂∂̄ log det(∂²φ/∂z_j∂z̄_k)` vanishes. -/
def IsRicciFlatWeight (t : ℂ) (φ : L.ι → X → ℝ) : Prop :=
  IsPositiveWeight (π := π) L t φ ∧
  ∀ (c : Patch (n := n) π t) (i : L.ι), ∀ y ∈ c.dom i, ∀ u v,
    ddc (fun z => Real.log (detHessian (φ i ∘ c.σ) z)) y u v = 0

variable (π) in
/-- The volume `∫_S ωⁿ` of an open subset `S` of `X_t`, for `ω = i∂∂̄φ`. In coordinates `ωⁿ = n! 2ⁿ
det(∂²φ/∂z_j∂z̄_k) dLeb`. The integral is the supremum, over finite families of measurable pieces `A
k` of patches whose images in `S` are pairwise disjoint, of the sums of the integrals. -/
def omegaVolume (t : ℂ) (φ : L.ι → X → ℝ) (S : Set X) : ℝ≥0∞ :=
  ⨆ (N : ℕ) (c : Fin N → Patch (n := n) π t) (i : Fin N → L.ι) (A : Fin N → Set (Fin n → ℂ))
    (_ : ∀ k, MeasurableSet (A k) ∧ A k ⊆ (c k).dom (i k) ∧ (c k).σ '' A k ⊆ S)
    (_ : Pairwise fun k l => Disjoint ((c k).σ '' A k) ((c l).σ '' A l)),
    ∑ k, ∫⁻ y in A k, ENNReal.ofReal (n.factorial * 2 ^ n * detHessian (φ (i k) ∘ (c k).σ) y)

/-! ## D. Monodromy and maximal degenerations -/

variable (π t) in
/-- `m : X_t → X_t` is a monodromy map: the end point of a parallel transport `Φ` of the fibre `X_t`
along the loop `s ↦ e^{2πis} t`. It exists by Ehresmann's theorem and is unique up to homotopy. -/
def IsMonodromy (m : C({x : X // π x = t}, {x : X // π x = t})) : Prop :=
  ∃ Φ : C(unitInterval × {x : X // π x = t}, X),
    (∀ x, Φ (0, x) = x) ∧ (∀ x, Φ (1, x) = m x) ∧
    ∀ s x, π (Φ (s, x)) = Complex.exp (2 * Real.pi * I * (s : ℝ)) * t

/-- The singular homology `H_k(Y; ℚ)`. -/
abbrev homologyQ (k : ℕ) (Y : Type) [TopologicalSpace Y] : ModuleCat.{0} ℚ :=
  ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℚ) k).obj (ModuleCat.of ℚ ℚ)).obj
    (TopCat.of Y)

/-- The singular cohomology `H^k(Y; ℚ)`, as the dual of `H_k(Y; ℚ)`. -/
abbrev cohomologyQ (k : ℕ) (Y : Type) [TopologicalSpace Y] : Type :=
  Module.Dual ℚ (homologyQ k Y)

/-- The endomorphism of `H^k(Y; ℚ)` induced by a continuous map `m : Y → Y`. -/
def pullbackQ (k : ℕ) {Y : Type} [TopologicalSpace Y] (m : C(Y, Y)) :
    Module.End ℚ (cohomologyQ k Y) :=
  LinearMap.dualMap (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℚ) k).obj
    (ModuleCat.of ℚ ℚ)).map (TopCat.ofHom m)).hom

variable (n π) in
/-- The monodromy `T` on `Hⁿ(X_t, ℚ)` is maximally unipotent: after a finite base change `t = s^k`,
which replaces `T` by `T^k`, one has `(T - 1)ⁿ ≠ 0` and `(T - 1)ⁿ⁺¹ = 0`. The condition does not
depend on `t` or on the choice of the monodromy map. -/
def IsMaximallyUnipotent : Prop :=
  ∃ t ∈ puncturedDisc, ∃ m, IsMonodromy π t m ∧ ∃ k : ℕ, 1 ≤ k ∧
    (pullbackQ n m ^ k - 1) ^ n ≠ 0 ∧ (pullbackQ n m ^ k - 1) ^ (n + 1) = 0

/-- `(π : X → Δ*, L)` is a polarized maximal degeneration of Calabi–Yau `n`-folds. -/
def IsPolarizedMaximalDegeneration (π : X → ℂ) (L : LineBundle n X) : Prop :=
  IsSmoothFamily n π ∧
  (∀ t ∈ puncturedDisc, ∃ φ, IsPositiveWeight (π := π) L t φ) ∧
  (∀ t ∈ puncturedDisc, ∃ Om : Patch (n := n) π t → (Fin n → ℂ) → ℂ, IsHolomorphicVolumeForm Om) ∧
  IsMaximallyUnipotent n π

/-! ## E. Special Lagrangian torus fibrations -/

/-- `Ψ : O × ℝⁿ → X_t` is a smooth family, parametrised by the open set `O ⊆ ℝⁿ`, of embedded tori
`ℝⁿ/ℤⁿ`, and is a diffeomorphism from `O × ℝⁿ/ℤⁿ` onto an open subset of `X_t`. -/
def IsTorusBundleChart (π : X → ℂ) (t : ℂ) (O : Set (Rn n)) (Ψ : Rn n × (Fin n → ℝ) → X) : Prop :=
  (∀ b ∈ O, ∀ θ θ' : Fin n → ℝ, Ψ (b, θ) = Ψ (b, θ') ↔ ∃ k : Fin n → ℤ, ∀ i, θ' i = θ i + k i) ∧
  (∀ b ∈ O, ∀ b' ∈ O, ∀ θ θ', Ψ (b, θ) = Ψ (b', θ') → b = b') ∧
  ∀ b ∈ O, ∀ θ, ∃ (c : Patch (n := n) π t) (V : Set (Rn n × (Fin n → ℝ)))
    (ψ : Rn n × (Fin n → ℝ) → (Fin n → ℂ)),
    IsOpen V ∧ (b, θ) ∈ V ∧ ContDiffOn ℝ ∞ ψ V ∧ Set.MapsTo ψ V c.W ∧
    (∀ q ∈ V, Ψ q = c.σ (ψ q)) ∧ Function.Injective (fderiv ℝ ψ (b, θ))

/-- Every torus `Ψ (b, ·)`, `b ∈ O`, is special Lagrangian of phase `θ₀`: in any patch `c`, with
`u₁, …, u_n` the coordinate vector fields of the torus, `ω(u_j, u_k) = 0` and
`Im (e^{-iθ₀} Ω(u₁, …, u_n)) = 0`. -/
def IsSpecialLagrangianFamily {L : LineBundle n X} (φ : L.ι → X → ℝ)
    (Om : Patch (n := n) π t → (Fin n → ℂ) → ℂ) (θ₀ : ℝ) (O : Set (Rn n))
    (Ψ : Rn n × (Fin n → ℝ) → X) : Prop :=
  ∀ b ∈ O, ∀ θ, ∀ (c : Patch (n := n) π t) (i : L.ι) (V : Set (Rn n × (Fin n → ℝ)))
    (ψ : Rn n × (Fin n → ℝ) → (Fin n → ℂ)),
    IsOpen V → (b, θ) ∈ V → ContDiffOn ℝ ∞ ψ V → Set.MapsTo ψ V (c.dom i) →
    (∀ q ∈ V, Ψ q = c.σ (ψ q)) →
    let u : Fin n → (Fin n → ℂ) := fun j => fderiv ℝ ψ (b, θ) (0, Pi.single j 1)
    (∀ j k, ddc (φ i ∘ c.σ) (ψ (b, θ)) (u j) (u k) = 0) ∧
    (Complex.exp (-(θ₀ * I)) * (Om c (ψ (b, θ)) * (Matrix.of fun k j => u j k).det)).im = 0

/-- The subset `U` of `X_t` has a smooth fibration `p : U → B` onto a smooth `n`-manifold `B` whose
fibres are special Lagrangian `n`-tori of the common phase `θ₀`: near each point of `B` there is a
coordinate chart `e` of `B` and a diffeomorphism `Ψ` from `e.target × ℝⁿ/ℤⁿ` onto `p⁻¹(e.source)`,
over `B`, all of whose tori are special Lagrangian. -/
def HasSpecialLagrangianTorusFibration {L : LineBundle n X} (φ : L.ι → X → ℝ)
    (Om : Patch (n := n) π t → (Fin n → ℂ) → ℂ) (θ₀ : ℝ) (U : Set X) : Prop :=
  ∃ (B : Type) (_ : TopologicalSpace B) (_ : ChartedSpace (Rn n) B) (p : X → B),
    IsManifold 𝓘(ℝ, Rn n) ∞ B ∧ T2Space B ∧ SecondCountableTopology B ∧
    ∀ b : B, ∃ e ∈ IsManifold.maximalAtlas 𝓘(ℝ, Rn n) ∞ B, b ∈ e.source ∧
      ∃ Ψ : Rn n × (Fin n → ℝ) → X,
        IsTorusBundleChart π t e.target Ψ ∧
        (∀ y ∈ e.target, Set.range (fun θ => Ψ (y, θ)) = {x ∈ U | p x = e.symm y}) ∧
        IsSpecialLagrangianFamily φ Om θ₀ e.target Ψ

end Family

/-! ## F. The conjecture -/

/-- **The metric Strominger–Yau–Zaslow conjecture.** Let `(π : X → Δ*, L)` be a polarized maximal
degeneration of Calabi–Yau `n`-folds, `n ≥ 2`, and `ε > 0`. There is `r > 0` such that for all `t`
with `0 < |t| < r`, for the Ricci-flat Kähler form `ω_t` in `2π c₁(L|X_t)` and any nowhere-vanishing
holomorphic `n`-form `Ω_t` on `X_t`, there is an open subset `U_t` of `X_t` with `∫_{U_t} ω_tⁿ ≥ (1
- ε) ∫_{X_t} ω_tⁿ` and a smooth fibration `U_t → B_t` whose fibres are special Lagrangian `n`-tori
of a common phase. [MathDB problem 397030](https://mathdb.com/p/397030) -/
abbrev Target : Prop :=
  ∀ (n : ℕ) (X : Type) [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
    [ChartedSpace (Cn (n + 1)) X] [IsManifold 𝓘(ℂ, Cn (n + 1)) ω X]
    (π : X → ℂ) (L : LineBundle n X),
    2 ≤ n → IsPolarizedMaximalDegeneration π L →
    ∀ ε : ℝ, 0 < ε → ∃ r : ℝ, 0 < r ∧ ∀ t ∈ puncturedDisc, ‖t‖ < r →
      ∀ (φ : L.ι → X → ℝ) (Om : Patch (n := n) π t → (Fin n → ℂ) → ℂ),
        IsRicciFlatWeight (π := π) L t φ → IsHolomorphicVolumeForm Om →
        ∃ U : Set X, (∃ O : Set X, IsOpen O ∧ U = O ∩ π ⁻¹' {t}) ∧
          ENNReal.ofReal (1 - ε) * omegaVolume π L t φ (π ⁻¹' {t}) ≤ omegaVolume π L t φ U ∧
          ∃ θ₀ : ℝ, HasSpecialLagrangianTorusFibration (π := π) (t := t) φ Om θ₀ U

end Problem
