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

import Mathlib.Algebra.Star.Basic
import Mathlib.AlgebraicTopology.SimplicialSet.TopAdj
import Mathlib.Topology.Homotopy.HomotopyGroup
import Mathlib.CategoryTheory.Idempotents.Karoubi
import Mathlib.Algebra.Group.Action.Sigma
import Mathlib.GroupTheory.Index

/-!
# The Farrell–Jones conjecture in algebraic K- and L-theory

- problem_id: AFarrellJones
- collection: authored
- question_id: authored:FarrellJones
- source: mathdb-lean
- source_locator: problems/315862/AFarrellJones.lean#Problem.Target
- track: open
- answer_shape: proof

MathDB record: [Farrell–Jones conjecture in algebraic K- and L-theory (number
315862)](https://mathdb.com/p/315862)

Source kind: open conjecture

References:
* W. Lück, H. Reich, *The Baum–Connes and the Farrell–Jones conjectures in K- and L-theory*,
  Conjecture 2.2 (the statement). <https://arxiv.org/abs/math/0402405>
* [BLR] A. Bartels, W. Lück, H. Reich, *The K-theoretic Farrell–Jones conjecture for hyperbolic
  groups*, §3.2–3.3: Lemma 3.6, Theorem 3.7, Proposition 3.8 and its proof.
  <https://arxiv.org/abs/math/0701434>
* [BL] A. Bartels, W. Lück, *The Borel conjecture for hyperbolic and CAT(0)-groups*, §4.2–4.5
  (the obstruction category, quadratic forms) and Theorems 5.1, 5.2 (L-theory).
  <https://arxiv.org/abs/0901.0442>
* [BR] A. Bartels, H. Reich, *Coefficients for the Farrell–Jones conjecture*, Theorem 7.3.
  <https://arxiv.org/abs/math/0510602>
* [BFJR] A. Bartels, T. Farrell, L. Jones, H. Reich, *On the isomorphism conjecture in algebraic
  K-theory*, §2.1, §2.5, §6. <https://arxiv.org/abs/math/0108139>

## Statement and modelling choices

For all groups `G`, all rings `R` (with involution in the second case) and all `n ∈ ℤ`, the maps
`H_n^G(E_VCyc G; K_R) → K_n(RG)` and `H_n^G(E_VCyc G; L_R^⟨-∞⟩) → L_n^⟨-∞⟩(RG)` induced by
`E_VCyc G → pt` are isomorphisms. The coefficients are untwisted rings; the conjecture with
coefficients in arbitrary additive `G`-categories is stronger and is not what is stated.

* **A. Assembly maps through the obstruction category.** `Target` says that the K- and L-groups of
  the obstruction category `O^G(E_VCyc G; R)` vanish in all degrees. For each *fixed* `R` this is
  equivalent to bijectivity of the assembly map for that `R` in all degrees. For K-theory this is
  the diagram in the proof of [BLR, Proposition 3.8]: the rows
  `T^G(Y) → O^G(Y) → D^G(Y)` are fibration sequences, `K_*(D^G(Y))` is the homology theory
  `H_{*-1}^G(Y; K_R)` ([BLR, Theorem 3.7], [BR, Theorem 7.3]), `T^G(E) → T^G(pt)` is an
  equivalence, and `K_*(O^G(pt)) = 0`. Hence `K_*(O^G(E))` is the relative term of the assembly
  map; [BLR, introduction] and [BL, introduction and §4] describe it as the homotopy fibre of the
  assembly map. Each of these steps is made for one coefficient category at a time. The equivalence
  for a fixed ring is read off from this proof and is not a numbered theorem: the *statements* of
  [BLR, Proposition 3.8] and [BL, Theorem 5.2] give only "vanishing implies isomorphism", and they
  quantify over all coefficient categories because they assume vanishing only in some degrees. The
  argument uses only the properties of K-theory in [BL, Theorem 5.1], which `L^⟨-∞⟩` shares; [BL,
  after Theorem 5.1] asserts, without writing out the details, that Proposition 3.8 therefore has an
  L-theory version.
* **B. The space** `E_VCyc G` is the full simplex, with the weak topology, on the disjoint union of
  the `G ⧸ V`, `V` running through the virtually cyclic subgroups. Its barycentric subdivision is
  a `G`-CW complex; fixed sets are convex, nonempty exactly for virtually cyclic subgroups.
  Finite subgroups, including the trivial one, are virtually cyclic.
* **C. The category** `O^G` is that of [BL, §4.4] with `Z = pt` and `A` the free `R`-modules of
  finite rank with trivial `G`-action: `G`-equivariant free modules on a basis placed over
  `G × E × [1,∞)`, with the object conditions "locally finite" and "`G`-compact support" and the
  morphism conditions "bounded over `G`", "bounded over `[1,∞)`" and "equivariant continuous
  control at infinity". `G` is arbitrary: [BLR, §3.3] takes `G` finitely generated and bounds
  morphisms by a word metric, [BL, (4.6)] replaces this by a finite subset of `G`, for any `G`.
* **D. Non-connective K-theory.** An extra factor `ℤ^m` with bounded control gives the
  Pedersen–Weibel delooping `C_{ℤ^m}(O^G)` ([BFJR, §2.1, §2.5], with `ℝ` in place of `ℤ`), and
  `K_{n-m}(O^G) = K_n(Idem C_{ℤ^m} O^G) = π_{n+1} |s. Idem C_{ℤ^m} O^G|` for `m, n ≥ 0`, where `s.`
  is the simplicial set of objects of Waldhausen's S-construction for split exact sequences.
  (Waldhausen: `s.` is equivalent to the S-construction with isomorphisms.) All pairs `(m, n)`
  together cover all integer degrees.
* **E. L-theory with decoration `⟨-∞⟩`.** `L`-groups are quadratic, and `2` is not assumed
  invertible. By the first conjunct of `Target` the K-groups of `O^G` vanish in all degrees, so all
  decorations agree on `C_{ℤ^m} O^G` ([BL, (4.14)] and Ranicki, *Lower K- and L-theory*, §17, cited
  there), and `L^⟨-∞⟩_{2k-m}(O^G)` is the Witt group of nonsingular `(-1)^k`-quadratic forms over
  `Idem C_{ℤ^m} O^G`. The second conjunct says that all these Witt groups vanish. It expresses the
  L-theoretic conjecture *only together with the first conjunct*; `Target` is the conjunction, which
  is what the conjecture asserts.
* Groups and rings live in `Type`. Rings are associative with unit and need not be commutative.

No instance is declared: topologies, the category structure and its addition are explicit
definitions, passed by hand where they are used.
-/

namespace Problem

open CategoryTheory Limits Opposite Topology
open scoped ENNReal

noncomputable section

/-! ## The classifying space for virtually cyclic subgroups -/

section Space

variable (G : Type) [Group G]

/-- The virtually cyclic subgroups: those with a cyclic subgroup of finite index. -/
abbrev VCyc : Type := {V : Subgroup G // ∃ c : V, (Subgroup.zpowers c).FiniteIndex}

/-- The vertices: all cosets of all virtually cyclic subgroups. -/
abbrev Vertex : Type := Σ V : VCyc G, G ⧸ V.1

/-- Points of the full simplex on the vertices: finitely supported probability weights. -/
abbrev EPt : Type :=
  {μ : Vertex G →₀ ℝ // (∀ s, 0 ≤ μ s) ∧ (μ.sum fun _ a => a) = 1}

/-- The weak (CW) topology on the full simplex: the final topology with respect to the inclusions of
all finite simplices, each with its Euclidean topology. -/
abbrev simplexTop : TopologicalSpace (EPt G) :=
  ⨆ F : Finset (Vertex G),
    TopologicalSpace.coinduced
      (Subtype.val : {μ : EPt G // μ.1.support ⊆ F} → EPt G)
      (TopologicalSpace.induced (fun μ (s : F) => μ.1.1 s.1) inferInstance)

/-- The product topology on `E × [0,∞]`, of which only the part `E × [1,∞]` is used. -/
abbrev cylTop : TopologicalSpace (EPt G × ℝ≥0∞) :=
  @instTopologicalSpaceProd _ _ (simplexTop G) inferInstance

/-- The product topology on `E × [1,∞)`. -/
abbrev halfTop : TopologicalSpace (EPt G × Set.Ici (1 : ℝ)) :=
  @instTopologicalSpaceProd _ _ (simplexTop G) inferInstance

variable {G}

/-- The action of `G` on the simplex, by left translation of cosets. -/
def act (g : G) (μ : EPt G) : EPt G :=
  ⟨Finsupp.equivMapDomain (MulAction.toPerm g) μ.1, by
    constructor
    · intro s
      rw [Finsupp.equivMapDomain_apply]
      exact μ.2.1 _
    · rw [Finsupp.sum_equivMapDomain]
      exact μ.2.2⟩

end Space

/-! ## Control conditions -/

section Control

variable {G : Type} [Group G]

/-- A point of `G × E × [1,∞)`. -/
abbrev Base (G : Type) [Group G] : Type := G × EPt G × Set.Ici (1 : ℝ)

/-- A point of `G × E × [1,∞) × ℤ^m`. -/
abbrev Pos (G : Type) [Group G] (m : ℕ) : Type :=
  G × EPt G × Set.Ici (1 : ℝ) × (Fin m → ℤ)

/-- The image of a point in `E × [1,∞]`. -/
def cyl (p : Base G) : EPt G × ℝ≥0∞ := (p.2.1, ENNReal.ofReal p.2.2.1)

/-- Invariance of a subset of `E × [1,∞]` under the isotropy group of `x`. -/
def StabInvariant (x : EPt G) (U : Set (EPt G × ℝ≥0∞)) : Prop :=
  ∀ g : G, act g x = x → ∀ e s, (e, s) ∈ U → (act g e, s) ∈ U

/-- The morphism control condition of the obstruction category: bounded over `G`, bounded in
the `[1,∞)` direction, and equivariant continuous control at infinity. -/
def OControlled (Q : Set (Base G × Base G)) : Prop :=
  (∃ F : Finset G, ∀ p ∈ Q, p.1.1⁻¹ * p.2.1 ∈ F) ∧
  (∃ α : ℝ, ∀ p ∈ Q, |p.1.2.2.1 - p.2.2.2.1| ≤ α) ∧
  ∀ (x : EPt G) (U : Set (EPt G × ℝ≥0∞)),
    IsOpen[cylTop G] U → StabInvariant x U → (x, ⊤) ∈ U →
    ∃ V : Set (EPt G × ℝ≥0∞), V ⊆ U ∧ IsOpen[cylTop G] V ∧ StabInvariant x V ∧
      (x, ⊤) ∈ V ∧
      ∀ p ∈ Q, (cyl p.1 ∈ V → cyl p.2 ∈ U) ∧ (cyl p.2 ∈ V → cyl p.1 ∈ U)

lemma OControlled.mono {Q Q' : Set (Base G × Base G)} (h : OControlled Q) (hs : Q' ⊆ Q) :
    OControlled Q' := by
  obtain ⟨⟨F, hF⟩, ⟨α, hα⟩, hc⟩ := h
  refine ⟨⟨F, fun p hp => hF p (hs hp)⟩, ⟨α, fun p hp => hα p (hs hp)⟩, ?_⟩
  intro x U hU hi hx
  obtain ⟨V, h1, h2, h3, h4, h5⟩ := hc x U hU hi hx
  exact ⟨V, h1, h2, h3, h4, fun p hp => h5 p (hs hp)⟩

lemma oControlled_diag : OControlled {p : Base G × Base G | p.1 = p.2} := by
  refine ⟨⟨{1}, ?_⟩, ⟨0, ?_⟩, ?_⟩
  · intro p (hp : p.1 = p.2)
    rw [hp]
    simp
  · intro p (hp : p.1 = p.2)
    rw [hp]
    simp
  · intro x U hU hi hx
    refine ⟨U, subset_rfl, hU, hi, hx, fun p (hp : p.1 = p.2) => ?_⟩
    rw [hp]
    exact ⟨id, id⟩

lemma OControlled.union {Q Q' : Set (Base G × Base G)} (h : OControlled Q)
    (h' : OControlled Q') : OControlled (Q ∪ Q') := by
  classical
  obtain ⟨⟨F, hF⟩, ⟨α, hα⟩, hc⟩ := h
  obtain ⟨⟨F', hF'⟩, ⟨α', hα'⟩, hc'⟩ := h'
  refine ⟨⟨F ∪ F', ?_⟩, ⟨max α α', ?_⟩, ?_⟩
  · rintro p (hp | hp)
    · exact Finset.mem_union_left _ (hF p hp)
    · exact Finset.mem_union_right _ (hF' p hp)
  · rintro p (hp | hp)
    · exact (hα p hp).trans (le_max_left _ _)
    · exact (hα' p hp).trans (le_max_right _ _)
  · intro x U hU hi hx
    obtain ⟨V, h1, h2, h3, h4, h5⟩ := hc x U hU hi hx
    obtain ⟨W, -, k2, k3, k4, k5⟩ := hc' x U hU hi hx
    refine ⟨V ∩ W, Set.inter_subset_left.trans h1, @IsOpen.inter _ (cylTop G) _ _ h2 k2, ?_,
      ⟨h4, k4⟩, ?_⟩
    · intro g hg e s hes
      exact ⟨h3 g hg e s hes.1, k3 g hg e s hes.2⟩
    · rintro p (hp | hp)
      · exact ⟨fun hv => (h5 p hp).1 hv.1, fun hv => (h5 p hp).2 hv.1⟩
      · exact ⟨fun hv => (k5 p hp).1 hv.2, fun hv => (k5 p hp).2 hv.2⟩

/-- Composition of two relations. -/
def relComp {α : Type} (Q Q' : Set (α × α)) : Set (α × α) :=
  {p | ∃ q, (p.1, q) ∈ Q ∧ (q, p.2) ∈ Q'}

lemma OControlled.comp {Q Q' : Set (Base G × Base G)} (h : OControlled Q)
    (h' : OControlled Q') : OControlled (relComp Q Q') := by
  classical
  obtain ⟨⟨F, hF⟩, ⟨α, hα⟩, hc⟩ := h
  obtain ⟨⟨F', hF'⟩, ⟨α', hα'⟩, hc'⟩ := h'
  refine ⟨⟨(F ×ˢ F').image fun a => a.1 * a.2, ?_⟩, ⟨α + α', ?_⟩, ?_⟩
  · rintro p ⟨q, hq, hq'⟩
    refine Finset.mem_image.2 ⟨(p.1.1⁻¹ * q.1, q.1⁻¹ * p.2.1),
      Finset.mem_product.2 ⟨hF _ hq, hF' _ hq'⟩, ?_⟩
    simp [mul_assoc]
  · rintro p ⟨q, hq, hq'⟩
    exact (abs_sub_le _ q.2.2.1 _).trans (add_le_add (hα _ hq) (hα' _ hq'))
  · intro x U hU hi hx
    obtain ⟨V1, a1, a2, a3, a4, a5⟩ := hc' x U hU hi hx
    obtain ⟨V2, b1, b2, b3, b4, b5⟩ := hc x V1 a2 a3 a4
    obtain ⟨W1, c1, c2, c3, c4, c5⟩ := hc x U hU hi hx
    obtain ⟨W2, -, d2, d3, d4, d5⟩ := hc' x W1 c2 c3 c4
    refine ⟨V2 ∩ W2, Set.inter_subset_left.trans (b1.trans a1),
      @IsOpen.inter _ (cylTop G) _ _ b2 d2, ?_,
      ⟨b4, d4⟩, ?_⟩
    · intro g hg e s hes
      exact ⟨b3 g hg e s hes.1, d3 g hg e s hes.2⟩
    · rintro p ⟨q, hq, hq'⟩
      exact ⟨fun hv => (a5 _ hq').1 ((b5 _ hq).1 hv.1),
        fun hv => (c5 _ hq).2 ((d5 _ hq').2 hv.2)⟩

lemma oControlled_biUnion {ι : Type} {s : Set ι} (hs : s.Finite)
    {Q : ι → Set (Base G × Base G)} (h : ∀ i ∈ s, OControlled (Q i)) :
    OControlled (⋃ i ∈ s, Q i) := by
  induction s, hs using Set.Finite.induction_on with
  | empty => exact oControlled_diag.mono (by simp)
  | insert _ _ ih =>
    rw [Set.biUnion_insert]
    exact (h _ (Set.mem_insert _ _)).union (ih fun i hi => h i (Set.mem_insert_of_mem _ hi))

variable {m : ℕ}

/-- The part of a relation lying over the lattice points `v` and `w`. -/
def slice (Q : Set (Pos G m × Pos G m)) (v w : Fin m → ℤ) : Set (Base G × Base G) :=
  {q | ((q.1.1, q.1.2.1, q.1.2.2, v), (q.2.1, q.2.2.1, q.2.2.2, w)) ∈ Q}

/-- Control for morphisms of `C_{ℤ^m}(O^G)`: bounded in `ℤ^m`, and each component is a
controlled morphism of `O^G`. -/
def Controlled (Q : Set (Pos G m × Pos G m)) : Prop :=
  (∃ d : ℤ, ∀ p ∈ Q, ∀ i, |p.1.2.2.2 i - p.2.2.2.2 i| ≤ d) ∧
  ∀ v w, OControlled (slice Q v w)

lemma Controlled.mono {Q Q' : Set (Pos G m × Pos G m)} (h : Controlled Q) (hs : Q' ⊆ Q) :
    Controlled Q' := by
  obtain ⟨⟨d, hd⟩, hc⟩ := h
  exact ⟨⟨d, fun p hp => hd p (hs hp)⟩, fun v w => (hc v w).mono fun q hq => hs hq⟩

lemma controlled_diag : Controlled {p : Pos G m × Pos G m | p.1 = p.2} := by
  refine ⟨⟨0, ?_⟩, fun v w => oControlled_diag.mono ?_⟩
  · intro p (hp : p.1 = p.2) i
    rw [hp]
    simp
  · rintro ⟨⟨g, e, t⟩, ⟨g', e', t'⟩⟩ hq
    have h : (g, e, t, v) = (g', e', t', w) := hq
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl, -⟩ := h
    rfl

lemma Controlled.union {Q Q' : Set (Pos G m × Pos G m)} (h : Controlled Q)
    (h' : Controlled Q') : Controlled (Q ∪ Q') := by
  obtain ⟨⟨d, hd⟩, hc⟩ := h
  obtain ⟨⟨d', hd'⟩, hc'⟩ := h'
  refine ⟨⟨max d d', ?_⟩, fun v w => (hc v w).union (hc' v w)⟩
  rintro p (hp | hp) i
  · exact (hd p hp i).trans (le_max_left _ _)
  · exact (hd' p hp i).trans (le_max_right _ _)

lemma Controlled.comp {Q Q' : Set (Pos G m × Pos G m)} (h : Controlled Q)
    (h' : Controlled Q') : Controlled (relComp Q Q') := by
  obtain ⟨⟨d, hd⟩, hc⟩ := h
  obtain ⟨⟨d', hd'⟩, hc'⟩ := h'
  refine ⟨⟨d + d', ?_⟩, fun v w => ?_⟩
  · rintro p ⟨q, hq, hq'⟩ i
    exact (abs_sub_le _ (q.2.2.2 i) _).trans (add_le_add (hd _ hq i) (hd' _ hq' i))
  · have hfin : (Set.univ.pi fun i => Set.Icc (v i - d) (v i + d)).Finite :=
      Set.Finite.pi fun i => Set.finite_Icc _ _
    refine (oControlled_biUnion hfin (Q := fun u => relComp (slice Q v u) (slice Q' u w))
      fun u _ => (hc v u).comp (hc' u w)).mono ?_
    rintro ⟨a, c⟩ ⟨⟨g, e, t, u⟩, hq, hq'⟩
    refine Set.mem_iUnion₂.2 ⟨u, fun i _ => ?_, ⟨(g, e, t), hq, hq'⟩⟩
    have := abs_le.1 (hd _ hq i)
    simp only at this
    exact ⟨by omega, by omega⟩

end Control

/-! ## The obstruction category -/

section Obstruction

variable {G : Type} [Group G] {R : Type} [Ring R] {m : ℕ}

/-- Translation of positions by `g`. -/
def shift (g : G) (p : Pos G m) : Pos G m :=
  (g * p.1, act g p.2.1, p.2.2.1, p.2.2.2)

/-- An object of `C_{ℤ^m}(O^G(E; R))`: a `G`-set `B` of basis elements placed over the control
space, locally finitely and `G`-compactly (separately over each lattice point). -/
structure Obj (G R : Type) [Group G] [Ring R] (m : ℕ) where
  /-- The basis. -/
  B : Type
  /-- The action of `G` on the basis. -/
  action : G →* Equiv.Perm B
  /-- The position of a basis element. -/
  pos : B → Pos G m
  equivariant : ∀ (g : G) (b : B), pos (action g b) = shift g (pos b)
  locallyFinite : ∀ (g : G) (v : Fin m → ℤ) (w : EPt G × Set.Ici (1 : ℝ)),
    ∃ U ∈ @nhds _ (halfTop G) w, {b : B | (pos b).1 = g ∧ (pos b).2.2.2 = v ∧
      ((pos b).2.1, (pos b).2.2.1) ∈ U}.Finite
  cocompact : ∀ v : Fin m → ℤ, ∃ K : Set (EPt G), @IsCompact _ (simplexTop G) K ∧
    ∀ b : B, (pos b).2.2.2 = v → act (pos b).1⁻¹ (pos b).2.1 ∈ K

variable {M N P : Obj G R m}

/-- Pairs (target position, source position) joined by a nonzero matrix entry. -/
def relOf (f : (M.B →₀ R) →ₗ[R] (N.B →₀ R)) : Set (Pos G m × Pos G m) :=
  {p | ∃ b c, f (Finsupp.single b 1) c ≠ 0 ∧ p.1 = N.pos c ∧ p.2 = M.pos b}

/-- Equivariant, row finite and controlled linear maps. -/
def IsMor (f : (M.B →₀ R) →ₗ[R] (N.B →₀ R)) : Prop :=
  (∀ g : G, f ∘ₗ Finsupp.lmapDomain R R (M.action g) =
      Finsupp.lmapDomain R R (N.action g) ∘ₗ f) ∧
  (∀ c, {b | f (Finsupp.single b 1) c ≠ 0}.Finite) ∧
  Controlled (relOf f)

lemma isMor_zero : IsMor (0 : (M.B →₀ R) →ₗ[R] (N.B →₀ R)) := by
  refine ⟨fun g => by simp, fun c => by simp, controlled_diag.mono ?_⟩
  rintro p ⟨b, c, h, -⟩
  simp at h

lemma isMor_add {f f' : (M.B →₀ R) →ₗ[R] (N.B →₀ R)} (h : IsMor f) (h' : IsMor f') :
    IsMor (f + f') := by
  have key : ∀ (b : M.B) (c : N.B), (f + f') (Finsupp.single b 1) c ≠ 0 →
      f (Finsupp.single b 1) c ≠ 0 ∨ f' (Finsupp.single b 1) c ≠ 0 := by
    intro b c hbc
    by_contra hn
    push Not at hn
    simp [hn.1, hn.2] at hbc
  refine ⟨fun g => ?_, fun c => ?_, (h.2.2.union h'.2.2).mono ?_⟩
  · rw [LinearMap.add_comp, LinearMap.comp_add, h.1 g, h'.1 g]
  · exact ((h.2.1 c).union (h'.2.1 c)).subset fun b hb => key b c hb
  · rintro p ⟨b, c, hbc, h1, h2⟩
    rcases key b c hbc with hk | hk
    · exact Or.inl ⟨b, c, hk, h1, h2⟩
    · exact Or.inr ⟨b, c, hk, h1, h2⟩

lemma isMor_neg {f : (M.B →₀ R) →ₗ[R] (N.B →₀ R)} (h : IsMor f) : IsMor (-f) := by
  refine ⟨fun g => ?_, fun c => ?_, h.2.2.mono ?_⟩
  · rw [LinearMap.neg_comp, LinearMap.comp_neg, h.1 g]
  · exact (h.2.1 c).subset fun b hb => by simpa using hb
  · rintro p ⟨b, c, hbc, h1, h2⟩
    exact ⟨b, c, by simpa using hbc, h1, h2⟩

lemma isMor_id : IsMor (LinearMap.id : (M.B →₀ R) →ₗ[R] (M.B →₀ R)) := by
  classical
  have key : ∀ b c : M.B, (Finsupp.single b (1 : R)) c ≠ 0 → b = c := by
    intro b c h
    by_contra hn
    exact h (Finsupp.single_eq_of_ne' hn)
  refine ⟨fun g => by simp, fun c => ?_, controlled_diag.mono ?_⟩
  · exact (Set.finite_singleton c).subset fun b hb => key b c hb
  · rintro p ⟨b, c, hbc, h1, h2⟩
    obtain rfl := key b c hbc
    exact h1.trans h2.symm

lemma exists_of_comp_ne_zero (f : (M.B →₀ R) →ₗ[R] (N.B →₀ R))
    (f' : (N.B →₀ R) →ₗ[R] (P.B →₀ R)) (b : M.B) (c : P.B)
    (h : (f' ∘ₗ f) (Finsupp.single b 1) c ≠ 0) :
    ∃ d : N.B, f (Finsupp.single b 1) d ≠ 0 ∧ f' (Finsupp.single d 1) c ≠ 0 := by
  by_contra hn
  push Not at hn
  apply h
  have hx : f (Finsupp.single b 1) =
      (f (Finsupp.single b 1)).sum fun d r => r • Finsupp.single d (1 : R) := by
    conv_lhs => rw [← Finsupp.sum_single (f (Finsupp.single b 1))]
    exact Finset.sum_congr rfl fun d _ => by simp
  rw [LinearMap.comp_apply, hx, map_finsuppSum, Finsupp.sum_apply]
  refine Finset.sum_eq_zero fun d hd => ?_
  simp only [map_smul, Finsupp.smul_apply, hn d (Finsupp.mem_support_iff.1 hd), smul_zero]

lemma isMor_comp {f : (M.B →₀ R) →ₗ[R] (N.B →₀ R)} {f' : (N.B →₀ R) →ₗ[R] (P.B →₀ R)}
    (h : IsMor f) (h' : IsMor f') : IsMor (f' ∘ₗ f) := by
  refine ⟨fun g => ?_, fun c => ?_, (h'.2.2.comp h.2.2).mono ?_⟩
  · rw [LinearMap.comp_assoc, h.1 g, ← LinearMap.comp_assoc, h'.1 g, LinearMap.comp_assoc]
  · refine ((h'.2.1 c).biUnion fun d _ => h.2.1 d).subset fun b hb => ?_
    obtain ⟨d, h1, h2⟩ := exists_of_comp_ne_zero f f' b c hb
    exact Set.mem_iUnion₂.2 ⟨d, h2, h1⟩
  · rintro p ⟨b, c, hbc, h1, h2⟩
    obtain ⟨d, k1, k2⟩ := exists_of_comp_ne_zero f f' b c hbc
    exact ⟨N.pos d, ⟨d, c, k2, h1, rfl⟩, ⟨b, d, k1, rfl, h2⟩⟩

/-- The group of morphisms. -/
def homGroup (M N : Obj G R m) :
    AddSubgroup ((M.B →₀ R) →ₗ[R] (N.B →₀ R)) where
  carrier := {f | IsMor f}
  zero_mem' := isMor_zero
  add_mem' := isMor_add
  neg_mem' := isMor_neg

/-- The additive category `C_{ℤ^m}(O^G(E; R))`: its category structure. -/
abbrev objCategory (G R : Type) [Group G] [Ring R] (m : ℕ) : Category.{0} (Obj G R m) where
  Hom M N := homGroup M N
  id _ := ⟨LinearMap.id, isMor_id⟩
  comp f f' := ⟨f'.1 ∘ₗ f.1, isMor_comp f.2 f'.2⟩
  id_comp _ := Subtype.ext (LinearMap.comp_id _)
  comp_id _ := Subtype.ext (LinearMap.id_comp _)
  assoc _ _ _ := Subtype.ext rfl

/-- The additive category `C_{ℤ^m}(O^G(E; R))`: addition of morphisms. -/
abbrev objPreadditive (G R : Type) [Group G] [Ring R] (m : ℕ) :
    @Preadditive (Obj G R m) (objCategory G R m) :=
  letI := objCategory G R m
  { homGroup := fun M N => inferInstanceAs (AddCommGroup (homGroup M N))
    add_comp := fun _ _ _ _ _ f' => Subtype.ext (LinearMap.ext fun _ => map_add f'.1 _ _)
    comp_add := fun _ _ _ _ _ _ => Subtype.ext (LinearMap.ext fun _ => rfl) }

/-- The zero object. -/
def zeroObj (G R : Type) [Group G] [Ring R] (m : ℕ) : Obj G R m where
  B := PEmpty
  action := 1
  pos b := b.elim
  equivariant _ b := b.elim
  locallyFinite _ _ _ := ⟨Set.univ, Filter.univ_mem, Set.toFinite _⟩
  cocompact _ := ⟨∅, @isCompact_empty _ (simplexTop G), fun b => b.elim⟩

end Obstruction

/-! ## Algebraic K-theory of a split exact additive category -/

section KTheory

variable {A : Type 1} [Category.{0} A] [Preadditive A]

/-- A split short exact sequence. -/
def IsSplitSeq {X Y Z : A} (f : X ⟶ Y) (g : Y ⟶ Z) : Prop :=
  f ≫ g = 0 ∧ ∃ (r : Y ⟶ X) (s : Z ⟶ Y),
    f ≫ r = 𝟙 X ∧ s ≫ g = 𝟙 Z ∧ r ≫ f + g ≫ s = 𝟙 Y

/-- The arrow category of `[n]`. -/
abbrev Ar (n : ℕ) : Type := {p : Fin (n + 1) × Fin (n + 1) // p.1 ≤ p.2}

/-- The objects of Waldhausen's `S_n`. -/
def IsSDiagram (z : A) {n : ℕ} (F : Ar n ⥤ A) : Prop :=
  (∀ i, F.obj ⟨(i, i), le_rfl⟩ = z) ∧
  ∀ (i j k : Fin (n + 1)) (h : i ≤ j) (h' : j ≤ k),
    IsSplitSeq
      (F.map (homOfLE (show (⟨(i, j), h⟩ : Ar n) ≤ ⟨(i, k), h.trans h'⟩ from ⟨le_rfl, h'⟩)))
      (F.map (homOfLE (show (⟨(i, k), h.trans h'⟩ : Ar n) ≤ ⟨(j, k), h'⟩ from ⟨h, le_rfl⟩)))

/-- Functoriality of the arrow category. -/
def arMap {n k : ℕ} (φ : Fin (n + 1) →o Fin (k + 1)) : Ar n ⥤ Ar k :=
  Monotone.functor (f := fun a : Ar n => (⟨(φ a.1.1, φ a.1.2), φ.monotone a.2⟩ : Ar k))
    fun _ _ h => ⟨φ.monotone h.1, φ.monotone h.2⟩

/-- Waldhausen's simplicial set `s.A`. -/
def sDot (z : A) : SSet.{1} where
  obj Δ := {F : Ar Δ.unop.len ⥤ A // IsSDiagram z F}
  map φ := TypeCat.ofHom fun F =>
    ⟨arMap φ.unop.toOrderHom ⋙ F.1,
      fun i => F.2.1 (φ.unop.toOrderHom i),
      fun _ _ _ h h' => F.2.2 _ _ _ (φ.unop.toOrderHom.monotone h)
        (φ.unop.toOrderHom.monotone h')⟩

/-- The base vertex: the zero diagram. -/
def baseVertex (z : A) (hz : IsZero z) : (sDot z).obj (op (SimplexCategory.mk 0)) :=
  ⟨(Functor.const (Ar _)).obj z, fun _ => rfl,
    fun _ _ _ _ _ => ⟨hz.eq_of_src _ _, 𝟙 z, 𝟙 z, hz.eq_of_src _ _, hz.eq_of_src _ _,
      hz.eq_of_src _ _⟩⟩

/-- `π_{n+1} |s.A|` is trivial, i.e. `K_n(A) = 0`. -/
def KVanishes (z : A) (hz : IsZero z) (n : ℕ) : Prop :=
  Subsingleton (HomotopyGroup.Pi (n + 1) (SSet.toTop.obj (sDot z))
    (SSet.toTop.map (SSet.yonedaEquiv.symm (baseVertex z hz)) default))

end KTheory

section Zero

variable (G R : Type) [Group G] [Ring R] (m : ℕ)

/-- The idempotent completion of `C_{ℤ^m}(O^G(E; R))`. -/
abbrev Kar : Type 1 :=
  @Idempotents.Karoubi (Obj G R m) (objCategory G R m)

/-- The zero object of the idempotent completion. -/
def zeroKar : Kar G R m :=
  letI := objCategory G R m
  letI := objPreadditive G R m
  ⟨zeroObj G R m, 0, by simp⟩

lemma isZero_zeroKar :
    letI := objCategory G R m
    IsZero (zeroKar G R m) := by
  let := objCategory G R m
  let := objPreadditive G R m
  rw [IsZero.iff_id_eq_zero]
  ext : 1
  rfl

/-- `K_{n-m}(O^G(E_VCyc G; R)) = 0`, expressed as `K_n(Idem C_{ℤ^m}(O^G)) = 0`. -/
def ObstructionKVanishes (n : ℕ) : Prop :=
  letI := objCategory G R m
  letI := objPreadditive G R m
  KVanishes (zeroKar G R m) (isZero_zeroKar G R m) n

end Zero

/-! ## L-theory: quadratic forms

An involution on an additive category which is the identity on objects is given by its graph
`adj f g`, "`g` is the dual of `f`". The dual of the object `(M, e)` of the idempotent completion
is `(M, e')`, where `e'` is the dual of `e`. -/

section LTheory

variable {A : Type 1} [Category.{0} A] [Preadditive A]
  (adj : ∀ ⦃M N : A⦄, (M ⟶ N) → (N ⟶ M) → Prop)

/-- `lam : (M, e) → (M, e')` is an isomorphism from the object `(M, e)` of the idempotent completion
to its dual `(M, e')`. -/
def IsNonsingular {M : A} (e e' lam : M ⟶ M) : Prop :=
  ∃ μ : M ⟶ M, e' ≫ μ ≫ e = μ ∧ lam ≫ μ = e ∧ μ ≫ lam = e'

/-- The `ε`-quadratic form represented by `ψ` on `(M, e)`, with symmetrisation `lam`, has a
lagrangian `i : (L, f) → (M, e)`: the form restricts to zero on `L`, that is `i ψ i*` has the form
`χ - ε χ*`, and `0 → L → M → L* → 0` is split exact. -/
def HasLagrangian (ε : ℤ) {M : A} (e ψ lam : M ⟶ M) : Prop :=
  ∃ (L : A) (f f' : L ⟶ L) (i : L ⟶ M) (i' : M ⟶ L) (χ χ' : L ⟶ L),
    adj f f' ∧ f ≫ f = f ∧ adj i i' ∧ adj χ χ' ∧
    f ≫ i ≫ e = i ∧ f ≫ χ ≫ f' = χ ∧ i ≫ ψ ≫ i' = χ - ε • χ' ∧
    ∃ (r : M ⟶ L) (s : L ⟶ M),
      e ≫ r ≫ f = r ∧ f' ≫ s ≫ e = s ∧ i ≫ r = f ∧ s ≫ lam ≫ i' = f' ∧
      r ≫ i + (lam ≫ i') ≫ s = e

/-- The Witt group of nonsingular `ε`-quadratic forms on objects of the idempotent completion
vanishes: every such form `(M, e, ψ)` becomes metabolic (equivalently, hyperbolic) after adding a
metabolic form `(M₂, e₂, ψ₂)`. The object `X`, with `a, a', b, b'`, is the direct sum of `M` and
`M₂`. -/
def WittVanishes (ε : ℤ) : Prop :=
  ∀ (M : A) (e e' ψ ψ' : M ⟶ M),
    adj e e' → e ≫ e = e → adj ψ ψ' → e ≫ ψ ≫ e' = ψ →
    IsNonsingular e e' (ψ + ε • ψ') →
    ∃ (M₂ : A) (e₂ e₂' ψ₂ ψ₂' : M₂ ⟶ M₂)
      (X : A) (a : M ⟶ X) (a' : X ⟶ M) (b : M₂ ⟶ X) (b' : X ⟶ M₂),
      adj e₂ e₂' ∧ e₂ ≫ e₂ = e₂ ∧ adj ψ₂ ψ₂' ∧ e₂ ≫ ψ₂ ≫ e₂' = ψ₂ ∧
      IsNonsingular e₂ e₂' (ψ₂ + ε • ψ₂') ∧
      HasLagrangian adj ε e₂ ψ₂ (ψ₂ + ε • ψ₂') ∧
      adj a a' ∧ adj b b' ∧ a ≫ a' = 𝟙 M ∧ b ≫ b' = 𝟙 M₂ ∧ a ≫ b' = 0 ∧
      a' ≫ a + b' ≫ b = 𝟙 X ∧
      HasLagrangian adj ε (a' ≫ e ≫ a + b' ≫ e₂ ≫ b) (a' ≫ ψ ≫ a + b' ≫ ψ₂ ≫ b)
        (a' ≫ (ψ + ε • ψ') ≫ a + b' ≫ (ψ₂ + ε • ψ₂') ≫ b)

end LTheory

section Involution

variable (G R : Type) [Group G] [Ring R] [StarRing R] (m : ℕ)

/-- The involution on `C_{ℤ^m}(O^G(E; R))` induced by the involution `star` of `R`: `g` is the dual
of `f` if its matrix is the conjugate transpose of that of `f`. On the group ring it induces
`∑ r_g g ↦ ∑ star r_g g⁻¹`. -/
def IsAdj ⦃M N : Obj G R m⦄ (f : homGroup M N) (g : homGroup N M) : Prop :=
  ∀ (b : M.B) (c : N.B), g.1 (Finsupp.single c 1) b = star (f.1 (Finsupp.single b 1) c)

/-- The Witt group of `ε`-quadratic forms over `Idem C_{ℤ^m}(O^G(E_VCyc G; R))` is zero. If the
K-groups of `O^G(E_VCyc G; R)` vanish, this group is `L^⟨-∞⟩_{-m}(O^G(E_VCyc G; R))` for `ε = 1` and
`L^⟨-∞⟩_{2-m}(O^G(E_VCyc G; R))` for `ε = -1`. -/
def ObstructionWittVanishes (ε : ℤˣ) : Prop :=
  letI := objCategory G R m
  letI := objPreadditive G R m
  WittVanishes (IsAdj G R m) (ε : ℤ)

end Involution

/-! ## The conjecture -/

/-- **The Farrell–Jones conjecture.** For every group `G`, every ring `R` and every degree the
K-theoretic assembly map for the family of virtually cyclic subgroups is an isomorphism, and for
every group `G`, every ring with involution `R` and every degree so is the L-theoretic assembly map
with decoration `⟨-∞⟩`. Both are expressed by the vanishing of the corresponding groups of the
obstruction category `O^G(E_VCyc G; R)`, the relative terms of the assembly maps. The second
conjunct uses the first to identify `L^⟨-∞⟩` with Witt groups.

[MathDB problem 315862](https://mathdb.com/p/315862) -/
abbrev Target : Prop :=
  (∀ (G : Type) [Group G] (R : Type) [Ring R] (m n : ℕ), ObstructionKVanishes G R m n) ∧
    ∀ (G : Type) [Group G] (R : Type) [Ring R] [StarRing R] (m : ℕ) (ε : ℤˣ),
      ObstructionWittVanishes G R m ε

end

end Problem
