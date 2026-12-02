import Langlands.Representation.Hecke.CornerCoordinateTransport
import Langlands.Representation.Unramified.SphericalHeckeCommutativity
import Langlands.Global.FiniteAdelicGL.PadicComparison
import Langlands.Global.AdelicFunctoriality.UnramifiedUnitNorm
import Langlands.TraceFormula.CyclicTraceLocalHaar

/-! # The spherical Hecke algebra in the coordinates of a completion -/

noncomputable section

open MeasureTheory NumberField IsDedekindDomain
open Langlands.Hecke Langlands.Unramified Langlands.Global
open Langlands.Global.AdelicFunctoriality Langlands.Global.AdelicFunctoriality.FiniteExtension

namespace Langlands.TraceFormula

universe u

private local instance {R : Type*} [CommRing R] [TopologicalSpace R] (n : ℕ) :
    MeasurableSpace (GeneralLinear n R) := borel _
private local instance {R : Type*} [CommRing R] [TopologicalSpace R] (n : ℕ) :
    BorelSpace (GeneralLinear n R) := ⟨rfl⟩

section General

variable {p : ℕ} [Fact p.Prime] (P : PadicField.{u} p) (r : ℕ)

/-- A corner of `GL_(r+1)` over a `p`-adic field, formed with a topology equal to the
canonical one, the spherical subgroup and a Haar measure giving it mass one, is the
spherical Hecke algebra: the two have the same functions, products, stars and integrals. -/
def SphericalCornerCompletionCoordinatesStatement {p : ℕ} [Fact p.Prime] (P : PadicField.{u} p)
    (r : ℕ) [τ : TopologicalSpace (GeneralLinear (r + 1) P.Carrier)]
    [IsTopologicalGroup (GeneralLinear (r + 1) P.Carrier)]
    [LocallyCompactSpace (GeneralLinear (r + 1) P.Carrier)]
    [SecondCountableTopology (GeneralLinear (r + 1) P.Carrier)]
    [MeasurableSpace (GeneralLinear (r + 1) P.Carrier)]
    [BorelSpace (GeneralLinear (r + 1) P.Carrier)]
    (μ : Measure (GeneralLinear (r + 1) P.Carrier)) [μ.IsHaarMeasure]
    (U : OpenSubgroup (GeneralLinear (r + 1) P.Carrier))
    (hU : IsCompact (U : Set (GeneralLinear (r + 1) P.Carrier))) : Prop :=
  τ = P.canonicalGeneralLinearTopology (r + 1) →
  U.toSubgroup = Correspondence.sphericalSubgroup P r → μ U = 1 →
  ∃ e : SphericalHeckeAlgebra P r ≃ₐ[ℂ] HeckeAlgebra.Corner μ U hU,
    (∀ f x, e f x = f x) ∧ (∀ f, e (star f) = star (e f)) ∧
    ∀ f, (∫ x, ‖e f x‖ ∂μ) = ∫ y, ‖f y‖ ∂(sphericalHaar P r)

theorem sphericalCornerCompletionCoordinates
    [τ : TopologicalSpace (GeneralLinear (r + 1) P.Carrier)]
    [IsTopologicalGroup (GeneralLinear (r + 1) P.Carrier)]
    [LocallyCompactSpace (GeneralLinear (r + 1) P.Carrier)]
    [SecondCountableTopology (GeneralLinear (r + 1) P.Carrier)]
    [m : MeasurableSpace (GeneralLinear (r + 1) P.Carrier)]
    [hm : BorelSpace (GeneralLinear (r + 1) P.Carrier)]
    (μ : Measure (GeneralLinear (r + 1) P.Carrier)) [μ.IsHaarMeasure]
    (U : OpenSubgroup (GeneralLinear (r + 1) P.Carrier))
    (hU : IsCompact (U : Set (GeneralLinear (r + 1) P.Carrier))) :
    SphericalCornerCompletionCoordinatesStatement P r μ U hU := by
  intro hτ hUS hμ
  subst hτ
  let _ : TopologicalSpace (GeneralLinear (r + 1) P.Carrier) :=
    P.canonicalGeneralLinearTopology (r + 1)
  obtain rfl : m = heckeGeneralLinearMeasurable P (r + 1) := hm.measurable_eq
  let _ : MeasurableSpace (GeneralLinear (r + 1) P.Carrier) :=
    heckeGeneralLinearMeasurable P (r + 1)
  obtain rfl : U = sphericalOpenSubgroup P r := OpenSubgroup.toSubgroup_injective hUS
  have hpres := measurePreserving_of_volume_one
    (ContinuousMulEquiv.refl (GeneralLinear (r + 1) P.Carrier)) μ (sphericalHaar P r)
    (sphericalOpenSubgroup P r) (sphericalOpenSubgroup P r) (fun _ => Iff.rfl) hμ
    (sphericalHaar_self P r)
  obtain rfl : μ = sphericalHaar P r := by
    have h := hpres.map_eq
    rwa [show ((ContinuousMulEquiv.refl (GeneralLinear (r + 1) P.Carrier) :
      GeneralLinear (r + 1) P.Carrier → GeneralLinear (r + 1) P.Carrier)) = id from rfl,
      Measure.map_id] at h
  exact ⟨AlgEquiv.refl, fun _ _ => rfl, fun _ => rfl, fun _ => rfl⟩

end General

section Base

variable (K : Type u) [Field K] [NumberField K] (v : Global.FinitePlace K) (r : ℕ)

private local instance baseCompletionGL_locallyCompact :
    LocallyCompactSpace (GeneralLinear (r + 1) (v.adicCompletion K)) := by
  let := Global.FiniteCompletion.valuativeRel v
  let := Global.FiniteCompletion.isNonarchimedeanLocalField v
  exact LocalFieldTopology.generalLinear_locallyCompactSpace (v.adicCompletion K) (r + 1)

private local instance baseCompletionGL_secondCountable :
    SecondCountableTopology (GeneralLinear (r + 1) (v.adicCompletion K)) := by
  let := Global.FiniteCompletion.valuativeRel v
  let := Global.FiniteCompletion.isNonarchimedeanLocalField v
  exact LocalFieldTopology.generalLinear_secondCountableTopology (v.adicCompletion K) (r + 1)

/-- The spherical Hecke algebra of the canonical `p`-adic model of `K_v` is the corner of
the actual completion group `GL_(r+1)(K_v)` formed with the local integral subgroup and
the Haar measure `finiteIntegralHaar` giving it mass one. -/
theorem exists_sphericalCornerBaseCoordinates :
    ∃ e : SphericalHeckeAlgebra (CompletionPadic.padicField v) r ≃ₐ[ℂ]
      HeckeAlgebra.Corner (finiteIntegralHaar K (r + 1) v)
        (FiniteAdelicGL.localIntegral K (r + 1) v)
        (FiniteAdelicGL.isCompact_localIntegral K (r + 1) v),
      (∀ f x, e f x = f x) ∧ (∀ f, e (star f) = star (e f)) ∧
      ∀ f, (∫ x, ‖e f x‖ ∂(finiteIntegralHaar K (r + 1) v)) =
        ∫ y, ‖f y‖ ∂(sphericalHaar (CompletionPadic.padicField v) r) :=
  sphericalCornerCompletionCoordinates (CompletionPadic.padicField v) r
    (finiteIntegralHaar K (r + 1) v) (FiniteAdelicGL.localIntegral K (r + 1) v)
    (FiniteAdelicGL.isCompact_localIntegral K (r + 1) v)
    (FiniteAdelicGL.localGL_topology_eq K v (r + 1))
    (FiniteAdelicGL.localIntegral_eq_sphericalSubgroup K v r)
    (finiteIntegralHaar_self K (r + 1) v)

end Base

section Tower

variable {K : Type u} {L : Type u} [Field K] [Field L] [NumberField K] [NumberField L]
  [Algebra K L] (p : HeightOneSpectrum (𝓞 K)) (q : HeightOneSpectrum (𝓞 L))
  [q.asIdeal.LiesOver p.asIdeal] (r : ℕ)

/-- Integers of the canonical `p`-adic model of `L_q` are the completed integers. -/
theorem mem_towerIntegers_iff_adicCompletionIntegers (x : q.adicCompletion L) :
    x ∈ (towerPadicField p q).canonicalTopologicalData.Integers ↔
      x ∈ q.adicCompletionIntegers L := by
  rw [← (towerPadicField p q).canonicalTopologicalData.canonicalNorm_le_one_iff_mem_integers,
    HeightOneSpectrum.mem_adicCompletionIntegers, ← PadicField.canonicalValuation_coe,
    NNReal.coe_le_one]
  exact (tower_valued_isEquiv p q).le_one_iff_le_one.symm

/-- The actual matrix topology of `GL_n(L_q)` is the canonical one of the tower model. -/
theorem towerGL_topology_eq (n : ℕ) :
    inferInstanceAs (TopologicalSpace (GeneralLinear n (q.adicCompletion L))) =
      (towerPadicField p q).canonicalGeneralLinearTopology n := by
  unfold PadicField.canonicalGeneralLinearTopology
    PadicField.TopologicalData.generalLinearTopology
  rw [← tower_topology_eq p q]
  rfl

/-- The local integral subgroup of `GL_(r+1)(L_q)` is the spherical subgroup of the
tower model. -/
theorem localIntegral_eq_towerSphericalSubgroup :
    (FiniteAdelicGL.localIntegral L (r + 1) q).toSubgroup =
      Correspondence.sphericalSubgroup (towerPadicField p q) r := by
  ext g
  change g ∈ FiniteAdelicGL.localIntegral L (r + 1) q ↔
    g ∈ Conductor.integralSubgroup (towerPadicField p q).canonicalTopologicalData.Integers r
  rw [FiniteAdelicGL.mem_localIntegral, Conductor.mem_integralSubgroup]
  simp only [mem_towerIntegers_iff_adicCompletionIntegers p q]

private local instance towerCompletionGL_locallyCompact :
    LocallyCompactSpace (GeneralLinear (r + 1) (q.adicCompletion L)) := by
  let := Global.FiniteCompletion.valuativeRel q
  let := Global.FiniteCompletion.isNonarchimedeanLocalField q
  exact LocalFieldTopology.generalLinear_locallyCompactSpace (q.adicCompletion L) (r + 1)

private local instance towerCompletionGL_secondCountable :
    SecondCountableTopology (GeneralLinear (r + 1) (q.adicCompletion L)) := by
  let := Global.FiniteCompletion.valuativeRel q
  let := Global.FiniteCompletion.isNonarchimedeanLocalField q
  exact LocalFieldTopology.generalLinear_secondCountableTopology (q.adicCompletion L) (r + 1)

/-- The spherical Hecke algebra of the tower model of `L_q` over `ℚ_p` is the corner of
the actual completion group `GL_(r+1)(L_q)` formed with the local integral subgroup and
the Haar measure `finiteIntegralHaar` giving it mass one. -/
theorem exists_sphericalCornerTowerCoordinates :
    ∃ e : SphericalHeckeAlgebra (towerPadicField p q) r ≃ₐ[ℂ]
      HeckeAlgebra.Corner (finiteIntegralHaar L (r + 1) q)
        (FiniteAdelicGL.localIntegral L (r + 1) q)
        (FiniteAdelicGL.isCompact_localIntegral L (r + 1) q),
      (∀ f x, e f x = f x) ∧ (∀ f, e (star f) = star (e f)) ∧
      ∀ f, (∫ x, ‖e f x‖ ∂(finiteIntegralHaar L (r + 1) q)) =
        ∫ y, ‖f y‖ ∂(sphericalHaar (towerPadicField p q) r) :=
  sphericalCornerCompletionCoordinates (towerPadicField p q) r
    (finiteIntegralHaar L (r + 1) q) (FiniteAdelicGL.localIntegral L (r + 1) q)
    (FiniteAdelicGL.isCompact_localIntegral L (r + 1) q)
    (towerGL_topology_eq p q (r + 1))
    (localIntegral_eq_towerSphericalSubgroup p q r)
    (finiteIntegralHaar_self L (r + 1) q)

end Tower

end Langlands.TraceFormula
