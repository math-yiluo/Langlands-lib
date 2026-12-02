import Langlands.TraceFormula.BaseChangeTermPairing

/-! # Transport of orbital matching across an isomorphism of centralizers -/

noncomputable section

namespace Langlands.TraceFormula

open MeasureTheory Langlands.QuotientIntegration Langlands.BaseChange

attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace

/-- An isomorphism of commutative centralizers preserving the rational subgroups
transports geometric measures in either direction. Orbital matching for the
corresponding measures gives matching of the two geometric terms. -/
theorem termMatches_of_centralizerEquiv {H G : Type*} [Group H] [Group G]
    [TopologicalSpace H] [IsTopologicalGroup H] [MeasurableSpace H] [BorelSpace H]
    [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
    [T2Space H] [LocallyCompactSpace H] [SecondCountableTopology H]
    [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G]
    (RW : Subgroup H) (RG : Subgroup G) (θ : H ≃ₜ* H) (δ : H) (δ' : G) (μH : Measure H) (μG : Measure G)
    [μH.IsHaarMeasure] [μH.IsMulRightInvariant] [μG.IsHaarMeasure] [μG.IsMulRightInvariant]
    (φ : H → ℂ) (f : G → ℂ) (c : ℂ) (P : G → H → Prop)
    (h : ∀ (e : twistedCentralizer θ δ ≃* twistedCentralizer (MonoidHom.id G) δ'),
        (∀ x : twistedCentralizer θ δ, P (e x : G) (x : H)) →
        ∀ [MeasurableSpace (LeftQuotient (twistedCentralizer θ δ))]
          [BorelSpace (LeftQuotient (twistedCentralizer θ δ))]
          (μr : Measure (twistedCentralizer θ δ))
          [μr.IsMulRightInvariant] [IsFiniteMeasureOnCompacts μr] [μr.IsOpenPosMeasure]
          (νr : Measure (LeftQuotient (twistedCentralizer θ δ))),
          IsCompatible (twistedCentralizer θ δ) μH μr νr →
        ∀ [MeasurableSpace (LeftQuotient (twistedCentralizer (MonoidHom.id G) δ'))]
          [BorelSpace (LeftQuotient (twistedCentralizer (MonoidHom.id G) δ'))]
          (μq : Measure (twistedCentralizer (MonoidHom.id G) δ'))
          [μq.IsMulRightInvariant]
          (νq : Measure (LeftQuotient (twistedCentralizer (MonoidHom.id G) δ'))),
          μr.map e = μq →
          IsCompatible (twistedCentralizer (MonoidHom.id G) δ') μG μq νq →
          twistedOrbitalIntegral θ δ νr φ = c * orbitalIntegral δ' νq f)
    (he : ∃ e : twistedCentralizer θ.toMonoidHom δ ≃ₜ* twistedCentralizer (MonoidHom.id G) δ',
      (∀ x : twistedCentralizer θ.toMonoidHom δ, P (e x : G) (x : H)) ∧
      (∀ x : twistedCentralizer θ.toMonoidHom δ, (e x : G) ∈ RG ↔ (x : H) ∈ RW) ∧
      (∀ x y : twistedCentralizer θ.toMonoidHom δ, x * y = y * x) ∧
      (∀ x y : twistedCentralizer (MonoidHom.id G) δ', x * y = y * x)) :
    TwistedTermMatchesOrdinaryTerm RW RG θ.toMonoidHom μH μG φ f c δ δ' ∧
      OrdinaryTermMatchesTwistedTerm RW RG θ.toMonoidHom μH μG φ f c δ δ' := by
  obtain ⟨e, hcoord, hrat, hcr, hcq⟩ := he
  constructor
  · intro d
    obtain ⟨d', hd'c, hd'r⟩ := exists_twistedGeometricMeasures_map
      μG continuous_id e hrat hcq d
    refine ⟨d', hd'r.symm, ?_⟩
    exact @h e.toMulEquiv hcoord (leftQuotientMeasurableSpace _) (leftQuotient_borelSpace _)
      d.centralizer d.rightInvariant d.finiteOnCompacts d.openPos
      d.orbital d.orbital_compatible (leftQuotientMeasurableSpace _) (leftQuotient_borelSpace _)
      d'.centralizer d'.rightInvariant d'.orbital
      hd'c.symm d'.orbital_compatible
  · intro d'
    have hrat' (z : twistedCentralizer (MonoidHom.id G) δ') :
        (e.symm z : H) ∈ RW ↔ (z : G) ∈ RG := by
      rw [← hrat (e.symm z), e.apply_symm_apply]
    obtain ⟨d, hdc, -⟩ := exists_twistedGeometricMeasures_map
      μH θ.continuous e.symm hrat' hcr d'
    refine ⟨d, ?_⟩
    have hmap : d.centralizer.map e.toMulEquiv = d'.centralizer := by
      change d.centralizer.map e = d'.centralizer
      have hm1 : Measurable ⇑e := e.continuous.measurable
      have hm2 : Measurable ⇑e.symm := e.symm.continuous.measurable
      ext s hs
      rw [hdc, Measure.map_apply hm1 hs, Measure.map_apply hm2 (hm1 hs)]
      congr 1
      ext z
      simp only [Set.mem_preimage, ContinuousMulEquiv.apply_symm_apply]
    exact @h e.toMulEquiv hcoord (leftQuotientMeasurableSpace _) (leftQuotient_borelSpace _)
      d.centralizer d.rightInvariant d.finiteOnCompacts d.openPos
      d.orbital d.orbital_compatible (leftQuotientMeasurableSpace _) (leftQuotient_borelSpace _)
      d'.centralizer d'.rightInvariant d'.orbital
      hmap d'.orbital_compatible

end Langlands.TraceFormula
