import Langlands.TraceFormula.OrdinaryCuspidalEllipticTest
import Langlands.BaseChange.CyclicProductFiberIntegral
import Langlands.BaseChange.GeneralLinearFiniteAlgebra
import Langlands.BaseChange.RegularCentralizer
import Langlands.BaseChange.RegularTransferMeasures
import Langlands.BaseChange.SplitMatchingOrbit
import Langlands.Analysis.Local.QuotientMeasureEquiv
import Langlands.Analysis.Local.QuotientMeasureExistence
import Langlands.HarmonicAnalysis.Distribution.RenardEssentialProductsKernels

/-! # Cuspidal tests at a split place -/

noncomputable section

open MeasureTheory

namespace Langlands.TraceFormula

open Langlands.BaseChange Langlands.JacquetLanglands Langlands.HarmonicAnalysis
open Langlands.QuotientIntegration

attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace
attribute [local instance] LocalFieldTopology.generalLinear_t2Space
  LocalFieldTopology.generalLinear_locallyCompactSpace
  LocalFieldTopology.generalLinear_secondCountableTopology
  LocalFieldTopology.generalLinear_totallyDisconnectedSpace

universe u v

variable (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] (r : ℕ) {m : ℕ}
  {H : Type v} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  [MeasurableSpace H] [BorelSpace H]

local notation "G" => GeneralLinear (r + 1) F

set_option maxHeartbeats 2200000 in
/-- A unit tensor in split cyclic coordinates has a cuspidal last factor and
nonzero twisted orbital integrals on a nonempty open set with elliptic ordered products. -/
theorem exists_splitCuspidalEllipticTest
    (κ : H ≃ₜ* (Fin (m + 1) → G)) (θ : H →* H) (hθ : Continuous θ)
    (hshift : ∀ (x : H) (j : Fin m), κ (θ x) j.castSucc = κ x j.succ)
    (hwrap : ∀ x : H, κ (θ x) (Fin.last m) = κ x 0) :
    letI : MeasurableSpace G := borel G
    ∃ (ψ : SchwartzBruhat G) (K : OpenSubgroup G) (V : Set H),
      HasVanishingConstantTerms (⇑ψ) ∧ IsCompact (K : Set G) ∧ IsOpen V ∧ V.Nonempty ∧
      ∀ (μG : Measure G) [μG.IsHaarMeasure], ∀ δ ∈ V,
        IsRegularElliptic (List.ofFn (κ δ)).prod ∧
        ∃ (μH : Measure H) (_ : μH.IsHaarMeasure)
          (μC : Measure (twistedCentralizer θ δ)) (_ : μC.IsHaarMeasure)
          (hR : μC.IsMulRightInvariant), letI := hR
          ∃ νC : Measure (LeftQuotient (twistedCentralizer θ δ)),
            IsCompatible _ μH μC νC ∧
              twistedOrbitalIntegral θ δ νC (splitUnitTensor μG K ψ ∘ κ) ≠ 0 := by
  let : MeasurableSpace G := borel G
  let : BorelSpace G := ⟨rfl⟩
  obtain ⟨ψ, U, hψ, hUo, hUn, hU⟩ := exists_cuspidalEllipticTest F r
  obtain ⟨K, hKc, hKψ, -⟩ :=
    Distribution.RenardEssentialProducts.exists_biInvariant ψ
  let norm : H → G := fun x => (List.ofFn (κ x)).prod
  have hnorm : Continuous norm := by
    have h := continuous_list_prod (f := fun j (x : H) => κ x j)
      (List.ofFn (id : Fin (m + 1) → Fin (m + 1)))
      (fun j _ => (continuous_apply j).comp κ.continuous)
    simpa only [norm, List.map_ofFn, Function.comp_id] using h
  have hV : (norm ⁻¹' U).Nonempty := by
    obtain ⟨γ, hγ⟩ := hUn
    have h : norm (κ.symm (Fin.snoc (fun _ => (1 : G)) γ)) = γ := by
      change (List.ofFn (κ (κ.symm (Fin.snoc (fun _ => (1 : G)) γ)))).prod = γ
      rw [κ.apply_symm_apply, List.ofFn_succ', List.prod_concat, Fin.snoc_last]
      simp only [Fin.snoc_castSucc, List.ofFn_const, List.prod_replicate, one_pow, one_mul]
    exact ⟨_, h ▸ hγ⟩
  refine ⟨ψ, K, norm ⁻¹' U, hψ, hKc, hUo.preimage hnorm, hV, ?_⟩
  intro μG _ δ hδ
  obtain ⟨hell, hne⟩ := hU (norm δ) hδ
  refine ⟨hell, ?_⟩
  let ρ : Measure (Fin (m + 1) → G) := Measure.pi fun _ => μG
  let μH : Measure H := ρ.map κ.symm
  let : μH.IsHaarMeasure := κ.symm.isHaarMeasure_map ρ
  let : μG.IsMulRightInvariant := generalLinear_haar_rightInvariant F (r + 1) μG
  let : μH.IsMulRightInvariant := isMulRightInvariant_map κ.symm ρ
  have hκ : MeasurePreserving κ μH ρ :=
    MeasurePreserving.symm κ.symm.toHomeomorph.toMeasurableEquiv
      ⟨κ.symm.continuous.measurable, rfl⟩
  let : T2Space H := κ.toHomeomorph.symm.t2Space
  let : LocallyCompactSpace H := κ.toHomeomorph.isClosedEmbedding.locallyCompactSpace
  let : SecondCountableTopology H := κ.toHomeomorph.isEmbedding.secondCountableTopology
  let C := twistedCentralizer θ δ
  let Z := glCentralizer (norm δ)
  have hC : IsClosed (C : Set H) := isClosed_twistedCentralizer θ hθ δ
  have hZ : IsClosed (Z : Set G) :=
    isClosed_twistedCentralizer (MonoidHom.id G) continuous_id (norm δ)
  let : LocallyCompactSpace C := hC.locallyCompactSpace
  let : LocallyCompactSpace Z := hZ.locallyCompactSpace
  let : SecondCountableTopology C := TopologicalSpace.Subtype.secondCountableTopology (C : Set H)
  let : SecondCountableTopology Z := TopologicalSpace.Subtype.secondCountableTopology (Z : Set G)
  let e : C ≃ₜ* Z := cyclicProductCentralizerEquiv κ θ (MonoidHom.id G) hshift hwrap δ
  let μZ : Measure Z := Measure.haar
  let : μZ.IsMulRightInvariant := ⟨fun z => by
    have hz : (fun x : Z => x * z) = fun x => z * x :=
      funext fun x => glCentralizer_mul_comm hell.isRegularSemisimple x z
    rw [hz, map_mul_left_eq_self]⟩
  let μC : Measure C := μZ.map e.symm
  let hHaarC : μC.IsHaarMeasure := e.symm.isHaarMeasure_map μZ
  let hRightC : μC.IsMulRightInvariant := isMulRightInvariant_map e.symm μZ
  have he : MeasurePreserving e μC μZ :=
    MeasurePreserving.symm e.symm.toHomeomorph.toMeasurableEquiv
      ⟨e.symm.continuous.measurable, rfl⟩
  obtain ⟨νZ, hνZ⟩ := compatibleMeasureExists Z hZ μG μZ
  obtain ⟨νC, hνC⟩ := compatibleMeasureExists C hC μH μC
  refine ⟨μH, inferInstance, μC, hHaarC, hRightC, νC, hνC, ?_⟩
  let Φ : SchwartzBruhat (Fin (m + 1) → G) :=
    ⟨splitUnitTensor μG K ψ, splitUnitTensor_mem_schwartzBruhat μG K.toSubgroup K.isOpen hKc ψ⟩
  have hOrbit : _root_.Topology.IsClosedEmbedding
      (twistedOrbitFunction (MonoidHom.id G) (norm δ) id) :=
    regularOrbitMap_isClosedEmbedding _ hell.isRegularSemisimple
  have hO := cyclicProductOrbitalIntegral_eq_splitFiberIntegral κ θ (MonoidHom.id G)
    hshift hwrap δ hθ continuous_id hκ hνC hνZ he hOrbit (⇑Φ) Φ.continuous Φ.hasCompactSupport
  have hK0 : μG (K : Set G) ≠ 0 :=
    (K.isOpen.measure_pos μG ⟨1, K.one_mem⟩).ne'
  have hKt : μG (K : Set G) ≠ ⊤ := hKc.measure_lt_top.ne
  have hfiber : splitFiberIntegral μG (splitUnitTensor (m := m) μG K ψ) = ⇑ψ :=
    splitFiberIntegral_splitUnitTensor (m := m) μG K.toSubgroup
      K.isOpen.measurableSet hK0 hKt ψ hKψ
  rw [show twistedOrbitalIntegral θ δ νC (splitUnitTensor μG K ψ ∘ κ) =
      twistedOrbitalIntegral (MonoidHom.id G) (norm δ) νZ
        (splitFiberIntegral μG (splitUnitTensor μG K ψ)) from hO,
    hfiber]
  exact hne μG μZ νZ hνZ

end Langlands.TraceFormula
