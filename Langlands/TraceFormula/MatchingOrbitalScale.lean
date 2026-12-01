import Langlands.TraceFormula.MatchingOrbitalProduct
import Langlands.Analysis.Local.ProductHaarNormalization

/-!
# The scale in the matching of orbital integrals through triple decompositions

Two groups with fixed Haar measures are decomposed as products of two local factors and an
exterior factor, and the exterior factors are identified by an isomorphism `ψ`. This module
produces one positive constant `κ`, depending only on the decompositions, the measures and
`ψ`, such that matching of the local factors gives matching of the tensor products up to `κ`,
for all elements, all local isomorphisms of centralizers and all functions.
-/

noncomputable section

set_option autoImplicit false

open MeasureTheory MeasureTheory.Measure
open scoped NNReal ENNReal

namespace Langlands.TraceFormula

open Langlands.QuotientIntegration

attribute [local instance high] Langlands.BaseChange.leftQuotientMeasurableSpace
attribute [local instance] Langlands.BaseChange.leftQuotient_borelSpace

local notation "Z[" δ "]" => twistedCentralizer (MonoidHom.id _) δ

section Subgroups

variable {L₁ L₂ J G L₁' L₂' J' G' : Type*} [Group L₁] [Group L₂] [Group J] [Group G]
  [Group L₁'] [Group L₂'] [Group J'] [Group G']
  [TopologicalSpace L₁] [TopologicalSpace L₂] [TopologicalSpace J] [TopologicalSpace G]
  [TopologicalSpace L₁'] [TopologicalSpace L₂'] [TopologicalSpace J'] [TopologicalSpace G']

/-- The assembled isomorphism of centralizers carries the intersection with a subgroup `Γ`
onto the intersection with a subgroup `Γ'`, provided every element of either intersection has
a partner in the other whose components are the images of its components under the three
factor isomorphisms. -/
theorem map_tripleCentralizerEquiv_subgroupOf
    (D : (L₁ × L₂) × J ≃ₜ* G) (D' : (L₁' × L₂') × J' ≃ₜ* G') (δ : G) (δ' : G')
    (Ψ₁ : Z[(D.symm δ).1.1] ≃ₜ* Z[(D'.symm δ').1.1])
    (Ψ₂ : Z[(D.symm δ).1.2] ≃ₜ* Z[(D'.symm δ').1.2])
    (Ψ₃ : Z[(D.symm δ).2] ≃ₜ* Z[(D'.symm δ').2])
    (Γ : Subgroup G) (Γ' : Subgroup G')
    (R : G → G' → Prop)
    (hR : ∀ c c', R c c' → ∀ (h₁ : (D.symm c).1.1 ∈ Z[(D.symm δ).1.1])
      (h₂ : (D.symm c).1.2 ∈ Z[(D.symm δ).1.2]) (h₃ : (D.symm c).2 ∈ Z[(D.symm δ).2]),
      D'.symm c' = (((Ψ₁ ⟨_, h₁⟩).val, (Ψ₂ ⟨_, h₂⟩).val), (Ψ₃ ⟨_, h₃⟩).val))
    (hfwd : ∀ c : Z[δ], c.val ∈ Γ → ∃ c' ∈ Γ', R c.val c')
    (hbwd : ∀ c' : Z[δ'], c'.val ∈ Γ' → ∃ c : Z[δ], c.val ∈ Γ ∧ R c.val c'.val) :
    (Γ.subgroupOf Z[δ]).map (tripleCentralizerEquiv D D' δ δ' Ψ₁ Ψ₂ Ψ₃).toMonoidHom =
      Γ'.subgroupOf Z[δ'] := by
  have key (c : Z[δ]) (c' : G') (h : R c.val c') :
      (tripleCentralizerEquiv D D' δ δ' Ψ₁ Ψ₂ Ψ₃ c).val = c' := by
    obtain ⟨h₁, h₂, h₃, e⟩ := tripleCentralizerEquiv_apply D D' δ δ' Ψ₁ Ψ₂ Ψ₃ c
    rw [e, ← hR c.val c' h h₁ h₂ h₃, D'.apply_symm_apply]
  ext y
  rw [Subgroup.mem_map]
  constructor
  · rintro ⟨c, hc, rfl⟩
    obtain ⟨c', hc', hRc⟩ := hfwd c hc
    change (tripleCentralizerEquiv D D' δ δ' Ψ₁ Ψ₂ Ψ₃ c).val ∈ Γ'
    rw [key c c' hRc]
    exact hc'
  · intro hy
    obtain ⟨c, hc, hRc⟩ := hbwd y hy
    exact ⟨c, hc, Subtype.ext (key c y.val hRc)⟩

/-- An element of a triple product centralizes `δ` exactly when its three components
centralize the components of `δ`. -/
theorem mem_centralizer_triple_iff (D : (L₁ × L₂) × J ≃ₜ* G) (δ : G) (p : (L₁ × L₂) × J) :
    D p ∈ Z[δ] ↔ (p.1.1 ∈ Z[(D.symm δ).1.1] ∧ p.1.2 ∈ Z[(D.symm δ).1.2]) ∧
      p.2 ∈ Z[(D.symm δ).2] := by
  change (D p)⁻¹ * δ * D p = δ ↔
    (p.1.1⁻¹ * (D.symm δ).1.1 * p.1.1 = (D.symm δ).1.1 ∧
      p.1.2⁻¹ * (D.symm δ).1.2 * p.1.2 = (D.symm δ).1.2) ∧
      p.2⁻¹ * (D.symm δ).2 * p.2 = (D.symm δ).2
  rw [← D.symm.injective.eq_iff, map_mul, map_mul, map_inv, D.symm_apply_apply, Prod.ext_iff,
    Prod.ext_iff]
  rfl

/-- If the centralizer of `δ` is commutative, so are the centralizers of its three
components. -/
theorem component_centralizers_commutative (D : (L₁ × L₂) × J ≃ₜ* G) (δ : G)
    (hcomm : ∀ a b : Z[δ], a * b = b * a) :
    (∀ a b : Z[(D.symm δ).1.1], a * b = b * a) ∧ (∀ a b : Z[(D.symm δ).1.2], a * b = b * a) ∧
      (∀ a b : Z[(D.symm δ).2], a * b = b * a) := by
  have key (p q : (L₁ × L₂) × J) (hp : D p ∈ Z[δ]) (hq : D q ∈ Z[δ]) : p * q = q * p := by
    have h := congrArg Subtype.val (hcomm ⟨D p, hp⟩ ⟨D q, hq⟩)
    change D p * D q = D q * D p at h
    rw [← map_mul, ← map_mul] at h
    exact D.injective h
  have h1 : (1 : L₁) ∈ Z[(D.symm δ).1.1] := Subgroup.one_mem _
  have h2 : (1 : L₂) ∈ Z[(D.symm δ).1.2] := Subgroup.one_mem _
  have h3 : (1 : J) ∈ Z[(D.symm δ).2] := Subgroup.one_mem _
  refine ⟨fun a b => ?_, fun a b => ?_, fun a b => ?_⟩
  · have h := key ((a.val, 1), 1) ((b.val, 1), 1)
      ((mem_centralizer_triple_iff D δ _).mpr ⟨⟨a.property, h2⟩, h3⟩)
      ((mem_centralizer_triple_iff D δ _).mpr ⟨⟨b.property, h2⟩, h3⟩)
    exact Subtype.ext (congrArg (fun p : (L₁ × L₂) × J => p.1.1) h)
  · have h := key ((1, a.val), 1) ((1, b.val), 1)
      ((mem_centralizer_triple_iff D δ _).mpr ⟨⟨h1, a.property⟩, h3⟩)
      ((mem_centralizer_triple_iff D δ _).mpr ⟨⟨h1, b.property⟩, h3⟩)
    exact Subtype.ext (congrArg (fun p : (L₁ × L₂) × J => p.1.2) h)
  · have h := key ((1, 1), a.val) ((1, 1), b.val)
      ((mem_centralizer_triple_iff D δ _).mpr ⟨⟨h1, h2⟩, a.property⟩)
      ((mem_centralizer_triple_iff D δ _).mpr ⟨⟨h1, h2⟩, b.property⟩)
    exact Subtype.ext (congrArg (fun p : (L₁ × L₂) × J => p.2) h)

end Subgroups

variable {L₁ L₂ J G L₁' L₂' J' G' : Type*} [Group L₁] [Group L₂] [Group J] [Group G]
  [Group L₁'] [Group L₂'] [Group J'] [Group G']
  [TopologicalSpace L₁] [TopologicalSpace L₂] [TopologicalSpace J] [TopologicalSpace G]
  [TopologicalSpace L₁'] [TopologicalSpace L₂'] [TopologicalSpace J'] [TopologicalSpace G']
  [IsTopologicalGroup L₁] [IsTopologicalGroup L₂] [IsTopologicalGroup J] [IsTopologicalGroup G]
  [IsTopologicalGroup L₁'] [IsTopologicalGroup L₂'] [IsTopologicalGroup J']
  [IsTopologicalGroup G']
  [T2Space L₁] [T2Space L₂] [T2Space J] [T2Space G]
  [T2Space L₁'] [T2Space L₂'] [T2Space J'] [T2Space G']
  [LocallyCompactSpace L₁] [LocallyCompactSpace L₂] [LocallyCompactSpace J]
  [LocallyCompactSpace G]
  [LocallyCompactSpace L₁'] [LocallyCompactSpace L₂'] [LocallyCompactSpace J']
  [LocallyCompactSpace G']
  [SecondCountableTopology L₁] [SecondCountableTopology L₂] [SecondCountableTopology J]
  [SecondCountableTopology G]
  [SecondCountableTopology L₁'] [SecondCountableTopology L₂'] [SecondCountableTopology J']
  [MeasurableSpace L₁] [MeasurableSpace L₂] [MeasurableSpace J] [MeasurableSpace G]
  [MeasurableSpace L₁'] [MeasurableSpace L₂'] [MeasurableSpace J'] [MeasurableSpace G']
  [BorelSpace L₁] [BorelSpace L₂] [BorelSpace J] [BorelSpace G]
  [BorelSpace L₁'] [BorelSpace L₂'] [BorelSpace J'] [BorelSpace G']

set_option maxHeartbeats 1600000 in
/-- There is one positive constant `κ` such that, for all elements `δ`, `δ'`, all
isomorphisms `Ψ₁`, `Ψ₂` of the centralizers of their local components and every element `x`
of the exterior factor conjugating the exterior component of `δ` to the preimage under `ψ` of
that of `δ'`, matching of the local factors through `Ψ₁`, `Ψ₂` implies matching of
`f₁ ⊗ f₂ ⊗ (W' ∘ ψ)` with `κ · (f₁' ⊗ f₂' ⊗ W')` through the assembled isomorphism. -/
theorem exists_orbitalMatchingScale
    (D : (L₁ × L₂) × J ≃ₜ* G) (D' : (L₁' × L₂') × J' ≃ₜ* G') (ψ : J ≃ₜ* J')
    (μ₁ : Measure L₁) (μ₂ : Measure L₂) (μ₁' : Measure L₁') (μ₂' : Measure L₂')
    (μG : Measure G) (μG' : Measure G')
    [μ₁.IsHaarMeasure] [μ₁.IsMulRightInvariant] [μ₂.IsHaarMeasure] [μ₂.IsMulRightInvariant]
    [μ₁'.IsHaarMeasure] [μ₁'.IsMulRightInvariant] [μ₂'.IsHaarMeasure] [μ₂'.IsMulRightInvariant]
    [μG.IsHaarMeasure] [μG.IsMulRightInvariant] [μG'.IsHaarMeasure] [μG'.IsMulRightInvariant] :
    ∃ κ : ℝ≥0, κ ≠ 0 ∧
      (∃ (μJ : Measure J) (μJ' : Measure J'), μJ.IsHaarMeasure ∧ μJ'.IsHaarMeasure ∧
        Measure.map D ((μ₁.prod μ₂).prod μJ) = μG ∧
        Measure.map D' ((μ₁'.prod μ₂').prod μJ') = μG' ∧
        Measure.map ψ μJ = κ • μJ') ∧
      ∀ (δ : G) (δ' : G')
        (Ψ₁ : Z[(D.symm δ).1.1] ≃ₜ* Z[(D'.symm δ').1.1])
        (Ψ₂ : Z[(D.symm δ).1.2] ≃ₜ* Z[(D'.symm δ').1.2]) (x : J)
        (hx : ψ (twistedConj (MonoidHom.id J) x (D.symm δ).2) = (D'.symm δ').2)
        (f₁ : L₁ → ℂ) (f₂ : L₂ → ℂ) (f₁' : L₁' → ℂ) (f₂' : L₂' → ℂ) (W' : J' → ℂ),
        OrbitalMatchingVia (D.symm δ).1.1 (D'.symm δ').1.1 Ψ₁ μ₁ μ₁' f₁ f₁' →
        OrbitalMatchingVia (D.symm δ).1.2 (D'.symm δ').1.2 Ψ₂ μ₂ μ₂' f₂ f₂' →
        (∀ a b : Z[(D.symm δ).1.1], a * b = b * a) →
        (∀ a b : Z[(D.symm δ).1.2], a * b = b * a) →
        (∀ a b : Z[(D.symm δ).2], a * b = b * a) →
        OrbitalMatchingVia δ δ'
          (tripleCentralizerEquiv D D' δ δ' Ψ₁ Ψ₂
            ((twistedCentralizerConj (MonoidHom.id J) x (D.symm δ).2).trans
              (centralizerContinuousMulEquiv ψ hx))) μG μG'
          (fun y => f₁ (D.symm y).1.1 * f₂ (D.symm y).1.2 * W' (ψ (D.symm y).2))
          (fun y => ((κ : ℝ) : ℂ) *
            (f₁' (D'.symm y).1.1 * f₂' (D'.symm y).1.2 * W' (D'.symm y).2)) := by
  obtain ⟨μJ, hJHaar, -, hJR, hprod⟩ :=
    productHaarNormalization D (μ₁.prod μ₂) μG inferInstance inferInstance inferInstance
  obtain ⟨μJ', hJHaar', -, hJR', hprod'⟩ :=
    productHaarNormalization D' (μ₁'.prod μ₂') μG' inferInstance inferInstance inferInstance
  have : (Measure.map ψ μJ).IsHaarMeasure := ψ.isHaarMeasure_map μJ
  have : (Measure.map ψ μJ).IsMulRightInvariant := isMulRightInvariant_map ψ μJ
  obtain ⟨κ, hκ0, hκ⟩ := exists_eq_smul_of_isMulRightInvariant μJ' (Measure.map ψ μJ)
  refine ⟨κ, hκ0, ⟨μJ, μJ', hJHaar, hJHaar', hprod, hprod', hκ⟩, ?_⟩
  intro δ δ' Ψ₁ Ψ₂ x hx f₁ f₂ f₁' f₂' W' h₁ h₂ hc₁ hc₂ hc₃
  have h₃ := (orbitalMatchingVia_of_equiv ψ hx μJ μJ' κ hκ W').of_conj x
  have key := OrbitalMatchingVia.prod₃ (D := D) (D' := D') h₁ h₂ h₃ hc₁ hc₂ hc₃
  rw [hprod, hprod'] at key
  have hfun : (fun y : G' => f₁' (D'.symm y).1.1 * f₂' (D'.symm y).1.2 *
      (((κ : ℝ) : ℂ) * W' (D'.symm y).2)) =
      fun y => ((κ : ℝ) : ℂ) * (f₁' (D'.symm y).1.1 * f₂' (D'.symm y).1.2 * W' (D'.symm y).2) := by
    funext y
    ring
  rw [← hfun]
  exact key

set_option maxHeartbeats 1600000 in
/-- The orbital comparison with one constant: for the constant `κ` of
`exists_orbitalMatchingScale`, local matchings, a commutative centralizer of `δ`, and
subgroups `Γ`, `Γ'` whose elements in the centralizers are related componentwise through the
three isomorphisms, the orbital integrals of `f₁ ⊗ f₂ ⊗ (W' ∘ ψ)` at `δ` and of
`κ · (f₁' ⊗ f₂' ⊗ W')` at `δ'` agree for all centralizer measures giving the same finite
covolume to `Γ ∩ Z(δ)` and `Γ' ∩ Z(δ')`. -/
theorem exists_orbitalIntegralScale [SecondCountableTopology G']
    (D : (L₁ × L₂) × J ≃ₜ* G) (D' : (L₁' × L₂') × J' ≃ₜ* G') (ψ : J ≃ₜ* J')
    (μ₁ : Measure L₁) (μ₂ : Measure L₂) (μ₁' : Measure L₁') (μ₂' : Measure L₂')
    (μG : Measure G) (μG' : Measure G')
    [μ₁.IsHaarMeasure] [μ₁.IsMulRightInvariant] [μ₂.IsHaarMeasure] [μ₂.IsMulRightInvariant]
    [μ₁'.IsHaarMeasure] [μ₁'.IsMulRightInvariant] [μ₂'.IsHaarMeasure] [μ₂'.IsMulRightInvariant]
    [μG.IsHaarMeasure] [μG.IsMulRightInvariant] [μG'.IsHaarMeasure] [μG'.IsMulRightInvariant] :
    ∃ κ : ℝ≥0, κ ≠ 0 ∧
      (∃ (μJ : Measure J) (μJ' : Measure J'), μJ.IsHaarMeasure ∧ μJ'.IsHaarMeasure ∧
        Measure.map D ((μ₁.prod μ₂).prod μJ) = μG ∧
        Measure.map D' ((μ₁'.prod μ₂').prod μJ') = μG' ∧
        Measure.map ψ μJ = κ • μJ') ∧
      ∀ (δ : G) (δ' : G')
        (Ψ₁ : Z[(D.symm δ).1.1] ≃ₜ* Z[(D'.symm δ').1.1])
        (Ψ₂ : Z[(D.symm δ).1.2] ≃ₜ* Z[(D'.symm δ').1.2]) (x : J)
        (hx : ψ (twistedConj (MonoidHom.id J) x (D.symm δ).2) = (D'.symm δ').2)
        (f₁ : L₁ → ℂ) (f₂ : L₂ → ℂ) (f₁' : L₁' → ℂ) (f₂' : L₂' → ℂ) (W' : J' → ℂ),
        OrbitalMatchingVia (D.symm δ).1.1 (D'.symm δ').1.1 Ψ₁ μ₁ μ₁' f₁ f₁' →
        OrbitalMatchingVia (D.symm δ).1.2 (D'.symm δ').1.2 Ψ₂ μ₂ μ₂' f₂ f₂' →
        (∀ a b : Z[δ], a * b = b * a) →
        ∀ (Γ : Subgroup G) (Γ' : Subgroup G') [DiscreteTopology Γ'] (R : G → G' → Prop),
        (∀ c c', R c c' → ∀ (h₁ : (D.symm c).1.1 ∈ Z[(D.symm δ).1.1])
          (h₂ : (D.symm c).1.2 ∈ Z[(D.symm δ).1.2]) (h₃ : (D.symm c).2 ∈ Z[(D.symm δ).2]),
          D'.symm c' = (((Ψ₁ ⟨_, h₁⟩).val, (Ψ₂ ⟨_, h₂⟩).val),
            (((twistedCentralizerConj (MonoidHom.id J) x (D.symm δ).2).trans
              (centralizerContinuousMulEquiv ψ hx)) ⟨_, h₃⟩).val)) →
        (∀ c : Z[δ], c.val ∈ Γ → ∃ c' ∈ Γ', R c.val c') →
        (∀ c' : Z[δ'], c'.val ∈ Γ' → ∃ c : Z[δ], c.val ∈ Γ ∧ R c.val c'.val) →
        ∀ (μC : Measure Z[δ]) [μC.IsMulRightInvariant] [IsFiniteMeasureOnCompacts μC]
          [μC.IsOpenPosMeasure]
          (μC' : Measure Z[δ']) [μC'.IsMulRightInvariant] [IsFiniteMeasureOnCompacts μC']
          [μC'.IsOpenPosMeasure]
          (ν : Measure (LeftQuotient Z[δ])) (νR : Measure (LeftQuotient (Γ.subgroupOf Z[δ])))
          (ν' : Measure (LeftQuotient Z[δ']))
          (νR' : Measure (LeftQuotient (Γ'.subgroupOf Z[δ']))),
          IsCompatible Z[δ] μG μC ν →
          IsCompatible (Γ.subgroupOf Z[δ]) μC Measure.count νR →
          IsCompatible Z[δ'] μG' μC' ν' →
          IsCompatible (Γ'.subgroupOf Z[δ']) μC' Measure.count νR' →
          νR Set.univ ≠ ⊤ → νR Set.univ = νR' Set.univ →
          orbitalIntegral δ ν
              (fun y => f₁ (D.symm y).1.1 * f₂ (D.symm y).1.2 * W' (ψ (D.symm y).2)) =
            orbitalIntegral δ' ν' (fun y => ((κ : ℝ) : ℂ) *
              (f₁' (D'.symm y).1.1 * f₂' (D'.symm y).1.2 * W' (D'.symm y).2)) := by
  obtain ⟨κ, hκ0, hμ, hκ⟩ := exists_orbitalMatchingScale D D' ψ μ₁ μ₂ μ₁' μ₂' μG μG'
  refine ⟨κ, hκ0, hμ, ?_⟩
  intro δ δ' Ψ₁ Ψ₂ x hx f₁ f₂ f₁' f₂' W' h₁ h₂ hcomm Γ Γ' _ R hR hfwd hbwd
    μC _ _ _ μC' _ _ _ ν νR ν' νR' hν hνR hν' hνR' hfin hmass
  obtain ⟨hc₁, hc₂, hc₃⟩ := component_centralizers_commutative D δ hcomm
  have hM := hκ δ δ' Ψ₁ Ψ₂ x hx f₁ f₂ f₁' f₂' W' h₁ h₂ hc₁ hc₂ hc₃
  have hΓ := map_tripleCentralizerEquiv_subgroupOf D D' δ δ' Ψ₁ Ψ₂
    ((twistedCentralizerConj (MonoidHom.id J) x (D.symm δ).2).trans
      (centralizerContinuousMulEquiv ψ hx)) Γ Γ' R hR hfwd hbwd
  exact hM.orbitalIntegral_eq_of_covolume Γ Γ' hΓ hcomm μC μC' ν νR ν' νR' hν hνR hν' hνR'
    hfin hmass

end Langlands.TraceFormula
