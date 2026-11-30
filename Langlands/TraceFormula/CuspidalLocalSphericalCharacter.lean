import Langlands.BaseChange.SphericalCharacterPackage
import Langlands.Automorphic.CuspidalSpectralUnitaryForm
import Langlands.Automorphic.CuspidalUnitaryCompactForm
import Langlands.Automorphic.LocalSphericalHecke
import Langlands.Global.CompletionPadicTower
import Langlands.Global.AdelicFunctoriality.UnramifiedUnitNorm

/-!
# The spherical character of a cuspidal local component at a good place

For a spectral presentation of a cuspidal realization of `GL_{r+1}` over a number field and a
finite place `w` outside its exceptional set, `CuspidalLocalSphericalCharacterStatement` gives
the character of the spherical Hecke algebra of the completion at `w` through which that
algebra acts on the local component at `w`: it is the Satake character at the eigenvalues of
the presentation, every spherical function acts on the component, as an operator and in every
twisted trace, as its character value times the characteristic function of the integral
subgroup, for every Haar measure of the completion group giving that subgroup mass one, and
under a unitary central character the character is bounded by the `L¹` norm and sends
adjoints to complex conjugates. `CuspidalTowerSphericalCharacterStatement` is the same
statement for a place of an extension field above a place `v` of a subfield, with the
spherical Hecke algebra of the completion packaged as a p-adic field through the completion
at `v`. Both are proved here. See the paired Markdown.
-/

noncomputable section

open MeasureTheory
open scoped ComplexConjugate

namespace Langlands.TraceFormula

open Langlands.Automorphic Langlands.BaseChange Langlands.Correspondence Langlands.Global
open Langlands.HarmonicAnalysis Langlands.Unramified
open Langlands.ClassFieldTheory.Global.RelativeWeilGroup (HasUnitaryCentralCharacter)
open scoped NumberField

universe u v uW

set_option autoImplicit false

section Scaling

variable {G : Type u} [Group G] {V : Type v} [AddCommGroup V] [Module ℂ V]

/-- A function `h` on a totally disconnected locally compact group `G` acts in the
representation `ρ` as the scalar `c` times the characteristic function of the set `J`:
for every Haar measure `μ` on `G` with `μ J = 1`, every test function `t` with the values
of `h` and every test function `u` with the values of the characteristic function of `J`,
the operator `ρ(t) = ∫ t(g) ρ(g) dμ(g)` is `c` times `ρ(u)`, and for every endomorphism
`T` the twisted trace `tr(ρ(t) ∘ T)` is `c` times `tr(ρ(u) ∘ T)`. -/
structure HasSphericalScalar [TopologicalSpace G] [IsTopologicalGroup G]
    (ρ : Representation ℂ G V) (J : Set G) (h : G → ℂ) (c : ℂ) : Prop where
  scaling : ∀ [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G]
    [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure], μ J = 1 →
    ∀ t u : SchwartzBruhat G, (∀ g, t g = h g) →
      (∀ g, u g = J.indicator (fun _ => (1 : ℂ)) g) →
      (∀ hρ : IsSmooth ρ,
        Hecke.integratedAction μ ρ hρ t = c • Hecke.integratedAction μ ρ hρ u) ∧
      ∀ (hρ : IsAdmissible ρ) (T : Module.End ℂ V),
        twistedDistribution μ ρ hρ T t = c * twistedDistribution μ ρ hρ T u

/-- The operator identity for a specified topology of the group. -/
private structure OperatorScalingAt (τ : TopologicalSpace G) (ρ : Representation ℂ G V)
    (J : Set G) (h : G → ℂ) (c : ℂ) : Prop where
  scaling :
    letI := τ
    ∀ [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] (μ : Measure G)
      [μ.IsHaarMeasure], μ J = 1 →
      ∀ (hρ : IsSmooth ρ) (t u : SchwartzBruhat G), (∀ g, t g = h g) →
        (∀ g, u g = J.indicator (fun _ => (1 : ℂ)) g) →
        Hecke.integratedAction μ ρ hρ t = c • Hecke.integratedAction μ ρ hρ u

private theorem OperatorScalingAt.congr {τ₁ τ₂ : TopologicalSpace G} (hτ : τ₁ = τ₂)
    {ρ : Representation ℂ G V} {J : Set G} {h : G → ℂ} {c : ℂ}
    (H : OperatorScalingAt τ₂ ρ J h c) : OperatorScalingAt τ₁ ρ J h c := by
  subst hτ
  exact H

private theorem OperatorScalingAt.hasSphericalScalar [τ : TopologicalSpace G]
    [IsTopologicalGroup G] {ρ : Representation ℂ G V} {J : Set G} {h : G → ℂ} {c : ℂ}
    (H : OperatorScalingAt τ ρ J h c) : HasSphericalScalar ρ J h c := by
  constructor
  intro _ _ _ _ _ μ _ hmass t u ht hu
  have hop : ∀ hρ : IsSmooth ρ,
      Hecke.integratedAction μ ρ hρ t = c • Hecke.integratedAction μ ρ hρ u :=
    fun hρ => H.scaling μ hmass hρ t u ht hu
  exact ⟨hop, fun hρ T =>
    twistedDistribution_eq_mul_of_integratedAction_eq_smul μ ρ hρ T t u c (hop hρ.1)⟩

end Scaling

section Canonical

attribute [local instance] heckeFieldTopology heckeFieldValuativeRel heckeFieldLocalField
  heckeGeneralLinearTopology heckeGeneralLinearTopologicalGroup heckeGeneralLinearT2
  heckeGeneralLinearMeasurable heckeGeneralLinearBorel

set_option backward.isDefEq.respectTransparency false

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) (r : ℕ)
  {V : Type v} [AddCommGroup V] [Module ℂ V]

/-- In the canonical topology, the operator identity for the normalized measure gives the
operator identity for every Haar measure of mass one on the spherical subgroup and every
pair of tests with the values of the spherical function and of the indicator. -/
private theorem operatorScalingAt_canonical
    (ρ : Representation ℂ (GeneralLinear (r + 1) F.Carrier) V)
    (h : SphericalHeckeAlgebra F r) (c : ℂ)
    (hop : ∀ hρ : IsSmooth ρ,
      Hecke.integratedAction (sphericalHaar F r) ρ hρ h.val =
        c • Hecke.integratedAction (sphericalHaar F r) ρ hρ
          (1 : SphericalHeckeAlgebra F r).val) :
    OperatorScalingAt (F.canonicalGeneralLinearTopology (r + 1)) ρ
      (sphericalSubgroup F r : Set (GeneralLinear (r + 1) F.Carrier)) (fun g => h g) c := by
  constructor
  intro hG m hB μ hμ hmass hρ t u ht hu
  have hm : m = borel _ := hB.measurable_eq
  subst hm
  have : LocallyCompactSpace (GeneralLinear (r + 1) F.Carrier) :=
    F.canonicalGeneralLinearLocallyCompactSpace _
  have : SecondCountableTopology (GeneralLinear (r + 1) F.Carrier) :=
    LocalFieldTopology.generalLinear_secondCountableTopology F.Carrier _
  have hμeq : μ = sphericalHaar F r := by
    have hv := Measure.isMulLeftInvariant_eq_smul μ (sphericalHaar F r)
    have hscale : Measure.haarScalarFactor μ (sphericalHaar F r) = 1 := by
      have hh := congrArg (fun ν : Measure (GeneralLinear (r + 1) F.Carrier) =>
        ν (sphericalOpenSubgroup F r : Set (GeneralLinear (r + 1) F.Carrier))) hv
      have hmass' : μ (sphericalOpenSubgroup F r : Set (GeneralLinear (r + 1) F.Carrier)) = 1 :=
        hmass
      rw [hmass', Measure.smul_apply, sphericalHaar_self, ENNReal.smul_def, smul_eq_mul,
        mul_one] at hh
      exact_mod_cast hh.symm
    rw [hv, hscale, one_smul]
  subst hμeq
  have htE : t = h.val := Hecke.TestFunction.ext ht
  have huE : u = (1 : SphericalHeckeAlgebra F r).val := by
    apply Hecke.TestFunction.ext
    intro g
    rw [hu g]
    change _ = Hecke.HeckeAlgebra.normalizedIndicator (sphericalHaar F r)
      (sphericalOpenSubgroup F r) (sphericalOpenSubgroup_isCompact F r) g
    rw [Hecke.HeckeAlgebra.normalizedIndicator_apply, sphericalHaar_real_self]
    simp
    rfl
  rw [htE, huE]
  exact hop hρ

/-- The spherical character of an unramified representation of `GL_{r+1}` of a p-adic field,
with the operator identity for the canonical topology. -/
private theorem exists_character_canonical
    (A : AutomorphicObject.{u, v} F r.succPNat) (s : Eigenvalues (r + 1))
    (hA : HasSphericalHeckeSpectrum F A s) :
    ∃ χ : SphericalHeckeAlgebra F r →ₐ[ℂ] ℂ,
      IsSatakeCharacter F r s χ ∧
      (IsUnitarizable A.obj.representation →
        (∀ h : SphericalHeckeAlgebra F r, ‖χ h‖ ≤ ∫ g, ‖h g‖ ∂(sphericalHaar F r)) ∧
        ∀ h : SphericalHeckeAlgebra F r, χ (star h) = conj (χ h)) ∧
      ∀ h : SphericalHeckeAlgebra F r,
        OperatorScalingAt (F.canonicalGeneralLinearTopology (r + 1)) A.obj.representation
          (sphericalSubgroup F r : Set (GeneralLinear (r + 1) F.Carrier)) (fun g => h g)
          (χ h) := by
  obtain ⟨χ, hχ, hop, -, hun⟩ := sphericalCharacterPackage F r A s hA
  exact ⟨χ, hχ, hun, fun h =>
    operatorScalingAt_canonical F r A.obj.representation h (χ h) fun _ => hop h⟩

end Canonical

section NumberField

attribute [local instance] heckeFieldTopology heckeFieldValuativeRel heckeFieldLocalField
  heckeGeneralLinearTopology heckeGeneralLinearTopologicalGroup heckeGeneralLinearT2
  heckeGeneralLinearMeasurable heckeGeneralLinearBorel

set_option backward.isDefEq.respectTransparency false

private local instance (F : Type*) [Field F] [NumberField F] (n : ℕ) :
    AddCommGroup (RationalInvariantFunctions F n) := Submodule.addCommGroup _
private local instance (F : Type*) [Field F] [NumberField F] (n : ℕ) :
    AddCommGroup (ContinuousRationalFunctions F n) := Submodule.addCommGroup _
private local instance (F : Type*) [Field F] [NumberField F] (n : ℕ) :
    AddCommGroup (FiniteSmoothRationalFunctions F n) := Submodule.addCommGroup _
private local instance (F : Type*) [Field F] [NumberField F] (n : ℕ) :
    AddCommGroup (AutomorphicForms F n) := Submodule.addCommGroup _
private local instance {F : Type*} [Field F] [NumberField F] {n : ℕ} {v : FinitePlace F}
    (S : LocalRealization F n v) : AddCommGroup S.Space := Submodule.addCommGroup _

variable {K : Type u} [Field K] [NumberField K]

/-- The completion at `w` as a p-adic field for a specified embedding of `ℚ_p`. -/
private abbrev completionPadicField (w : FinitePlace K) (p : ℕ) [Fact p.Prime]
    (f : Padic p →+* w.adicCompletion K)
    (fin : @FiniteDimensional (Padic p) (w.adicCompletion K) _ _ f.toAlgebra.toModule) :
    PadicField.{u} p :=
  @PadicField.mk p _ (w.adicCompletion K) _ f.toAlgebra fin

/-- The spherical character of a local realization for a specified packaging of the
completion as a p-adic field. -/
private def PackageAt {w : FinitePlace K} {r : ℕ} (S : LocalRealization K (r + 1) w)
    (s : Eigenvalues (r + 1)) (p : ℕ) [Fact p.Prime]
    (f : Padic p →+* w.adicCompletion K)
    (fin : @FiniteDimensional (Padic p) (w.adicCompletion K) _ _ f.toAlgebra.toModule) :
    Prop :=
  ∃ χ : SphericalHeckeAlgebra (completionPadicField w p f fin) r →ₐ[ℂ] ℂ,
    IsSatakeCharacter (completionPadicField w p f fin) r s χ ∧
    (IsUnitarizable S.representation →
      (∀ h : SphericalHeckeAlgebra (completionPadicField w p f fin) r,
        ‖χ h‖ ≤ ∫ g, ‖h g‖ ∂(sphericalHaar (completionPadicField w p f fin) r)) ∧
      ∀ h : SphericalHeckeAlgebra (completionPadicField w p f fin) r,
        χ (star h) = conj (χ h)) ∧
    ∀ h : SphericalHeckeAlgebra (completionPadicField w p f fin) r,
      HasSphericalScalar (G := FiniteLocalGL K (r + 1) w) S.representation
        (FiniteAdelicGL.localIntegral K (r + 1) w : Set (FiniteLocalGL K (r + 1) w))
        (fun g => h g) (χ h)

private theorem packageAt_canonical {w : FinitePlace K} {r : ℕ}
    (S : LocalRealization K (r + 1) w) (hI : S.IsIrreducible) (hA : S.IsAdmissible)
    (s : Eigenvalues (r + 1)) (hs : S.HasSphericalHeckeSpectrum s) :
    PackageAt S s (CompletionPadic.residuePrime w) (CompletionPadic.padicMap w)
      (CompletionPadic.padicFinite w) := by
  obtain ⟨χ, hχ, hun, hsc⟩ := exists_character_canonical (CompletionPadic.padicField w) r
    (S.padicObject hI hA) s hs
  refine ⟨χ, hχ, hun, fun h => ?_⟩
  have hJ : (FiniteAdelicGL.localIntegral K (r + 1) w : Set (FiniteLocalGL K (r + 1) w)) =
      (sphericalSubgroup (CompletionPadic.padicField w) r :
        Set (FiniteLocalGL K (r + 1) w)) :=
    congrArg (fun H : Subgroup (FiniteLocalGL K (r + 1) w) =>
      (H : Set (FiniteLocalGL K (r + 1) w)))
      (FiniteAdelicGL.localIntegral_eq_sphericalSubgroup K w r)
  exact (congrArg (fun J : Set (FiniteLocalGL K (r + 1) w) =>
    HasSphericalScalar (G := FiniteLocalGL K (r + 1) w) S.representation J (fun g => h g)
      (χ h)) hJ).mpr
    (OperatorScalingAt.congr (FiniteAdelicGL.localGL_topology_eq K w (r + 1))
      (hsc h)).hasSphericalScalar

private theorem packageAt_of_map_eq {w : FinitePlace K} {r : ℕ}
    (S : LocalRealization K (r + 1) w) (hI : S.IsIrreducible) (hA : S.IsAdmissible)
    (s : Eigenvalues (r + 1)) (hs : S.HasSphericalHeckeSpectrum s)
    (f : Padic (CompletionPadic.residuePrime w) →+* w.adicCompletion K)
    (fin : @FiniteDimensional (Padic (CompletionPadic.residuePrime w)) (w.adicCompletion K)
      _ _ f.toAlgebra.toModule)
    (hf : f = CompletionPadic.padicMap w) :
    PackageAt S s (CompletionPadic.residuePrime w) f fin := by
  subst hf
  exact packageAt_canonical S hI hA s hs

private theorem packageAt_of_eq {w : FinitePlace K} {r : ℕ}
    (S : LocalRealization K (r + 1) w) (hI : S.IsIrreducible) (hA : S.IsAdmissible)
    (s : Eigenvalues (r + 1)) (hs : S.HasSphericalHeckeSpectrum s)
    (p : ℕ) [Fact p.Prime] (f : Padic p →+* w.adicCompletion K)
    (fin : @FiniteDimensional (Padic p) (w.adicCompletion K) _ _ f.toAlgebra.toModule)
    (hp : CompletionPadic.residuePrime w = p) (hf : f = CompletionPadic.padicMapAt w hp) :
    PackageAt S s p f fin := by
  subst hp
  exact packageAt_of_map_eq S hI hA s hs f fin hf

/-- The spherical character of a local realization at a place `w`, for the canonical
packaging of the completion at `w`. -/
private theorem exists_character_field {w : FinitePlace K} {r : ℕ}
    (S : LocalRealization K (r + 1) w) (hI : S.IsIrreducible) (hA : S.IsAdmissible)
    (s : Eigenvalues (r + 1)) (hs : S.HasSphericalHeckeSpectrum s)
    (unitary : Prop) (hu : unitary → IsUnitarizable S.representation) :
    ∃ χ : SphericalHeckeAlgebra (CompletionPadic.padicField w) r →ₐ[ℂ] ℂ,
      IsSatakeCharacter (CompletionPadic.padicField w) r s χ ∧
      (unitary →
        (∀ h : SphericalHeckeAlgebra (CompletionPadic.padicField w) r,
          ‖χ h‖ ≤ ∫ g, ‖h g‖ ∂(sphericalHaar (CompletionPadic.padicField w) r)) ∧
        ∀ h : SphericalHeckeAlgebra (CompletionPadic.padicField w) r,
          χ (star h) = conj (χ h)) ∧
      ∀ h : SphericalHeckeAlgebra (CompletionPadic.padicField w) r,
        HasSphericalScalar (G := FiniteLocalGL K (r + 1) w) S.representation
          (FiniteAdelicGL.localIntegral K (r + 1) w : Set (FiniteLocalGL K (r + 1) w))
          (fun g => h g) (χ h) :=
  Exists.elim (packageAt_canonical S hI hA s hs) fun χ hχ =>
    ⟨χ, hχ.1, fun h => hχ.2.1 (hu h), hχ.2.2⟩

/-- The spherical character of a local realization at a place `q` of `L` above a place `v`
of `K`, for the packaging of the completion at `q` through the completion at `v`. -/
private theorem exists_character_tower {L : Type u} [Field L] [NumberField L] [Algebra K L]
    (v : FinitePlace K) (q : FinitePlace L) [q.asIdeal.LiesOver v.asIdeal] {r : ℕ}
    (S : LocalRealization L (r + 1) q) (hI : S.IsIrreducible) (hA : S.IsAdmissible)
    (s : Eigenvalues (r + 1)) (hs : S.HasSphericalHeckeSpectrum s)
    (unitary : Prop) (hu : unitary → IsUnitarizable S.representation) :
    ∃ χ : SphericalHeckeAlgebra (AdelicFunctoriality.FiniteExtension.towerPadicField v q) r
        →ₐ[ℂ] ℂ,
      IsSatakeCharacter (AdelicFunctoriality.FiniteExtension.towerPadicField v q) r s χ ∧
      (unitary →
        (∀ h : SphericalHeckeAlgebra
            (AdelicFunctoriality.FiniteExtension.towerPadicField v q) r,
          ‖χ h‖ ≤ ∫ g, ‖h g‖
            ∂(sphericalHaar (AdelicFunctoriality.FiniteExtension.towerPadicField v q) r)) ∧
        ∀ h : SphericalHeckeAlgebra
            (AdelicFunctoriality.FiniteExtension.towerPadicField v q) r,
          χ (star h) = conj (χ h)) ∧
      ∀ h : SphericalHeckeAlgebra
          (AdelicFunctoriality.FiniteExtension.towerPadicField v q) r,
        HasSphericalScalar (G := FiniteLocalGL L (r + 1) q) S.representation
          (FiniteAdelicGL.localIntegral L (r + 1) q : Set (FiniteLocalGL L (r + 1) q))
          (fun g => h g) (χ h) :=
  Exists.elim (packageAt_of_eq S hI hA s hs (CompletionPadic.residuePrime v)
      (AdelicFunctoriality.FiniteExtension.towerPadicMap v q)
      (AdelicFunctoriality.FiniteExtension.towerPadicFinite v q)
      (CompletionPadic.residuePrime_eq v q)
      (CompletionPadic.completionMap_comp_padicMap v q)) fun χ hχ =>
    ⟨χ, hχ.1, fun h => hχ.2.1 (hu h), hχ.2.2⟩

/-- **The spherical character of a cuspidal local component at a good place.** Let `K` be a
number field with compact adele quotient, `R` a cuspidal operator realization of `GL_{r+1}`
over `K`, `D` a spectral presentation of `R` and `w` a finite place of `K` outside the
exceptional set of `D`. Let `F = CompletionPadic.padicField w` be the completion `K_w` as a
p-adic field. Then there is a character `χ` of the spherical Hecke algebra of `GL_{r+1}(K_w)`
such that:

* `χ` is the Satake character at the eigenvalues `D.spectralSystem.eigenvalues w hw`;
* if `R` has a unitary central character, then `‖χ h‖ ≤ ∫ ‖h g‖ dg` for the Haar measure
  `sphericalHaar F r` giving `GL_{r+1}(𝒪_w)` mass one, and `χ (star h)` is the complex
  conjugate of `χ h`, for every spherical function `h`;
* for every spherical function `h`, the function `h` acts in the local component
  `D.localComponent w`, on the group `GL_{r+1}(K_w)` with the topology of the completion, as
  `χ h` times the characteristic function of `GL_{r+1}(𝒪_w)` (`HasSphericalScalar`): for
  every Haar measure giving `GL_{r+1}(𝒪_w)` mass one, the operator of `h` is `χ h` times the
  operator of that characteristic function, and so is every twisted trace. -/
def CuspidalLocalSphericalCharacterStatement : Prop :=
  ∀ {K : Type u} [Field K] [NumberField K] [CompactSpace (AdeleQuotient K)] {r : ℕ}
    (R : CuspidalOperatorRealization K r) (D : CuspidalSpectralPresentation.{u, uW} R)
    (w : FinitePlace K) (hw : w ∉ D.spectralSystem.exceptional),
    ∃ χ : SphericalHeckeAlgebra (CompletionPadic.padicField w) r →ₐ[ℂ] ℂ,
      IsSatakeCharacter (CompletionPadic.padicField w) r
        (D.spectralSystem.eigenvalues w hw) χ ∧
      (HasUnitaryCentralCharacter R →
        (∀ h : SphericalHeckeAlgebra (CompletionPadic.padicField w) r,
          ‖χ h‖ ≤ ∫ g, ‖h g‖ ∂(sphericalHaar (CompletionPadic.padicField w) r)) ∧
        ∀ h : SphericalHeckeAlgebra (CompletionPadic.padicField w) r,
          χ (star h) = conj (χ h)) ∧
      ∀ h : SphericalHeckeAlgebra (CompletionPadic.padicField w) r,
        HasSphericalScalar (G := FiniteLocalGL K (r + 1) w)
          (D.localComponent w).representation
          (FiniteAdelicGL.localIntegral K (r + 1) w : Set (FiniteLocalGL K (r + 1) w))
          (fun g => h g) (χ h)

/-- The component is irreducible and admissible with the spherical Hecke spectrum of the
presentation, so the spherical character of its canonical p-adic object applies; a unitary
central character gives an invariant positive definite form on the component. -/
theorem cuspidalLocalSphericalCharacter :
    CuspidalLocalSphericalCharacterStatement.{u, uW} := by
  intro K _ _ _ r R D w hw
  exact exists_character_field (D.localComponent w)
    ((D.presentation.localComponent_isIrreducible_iff D.finiteSlice.nonzero w).mpr
      (D.unramified.irreducible w hw))
    ((D.presentation.localComponent_isAdmissible_iff D.finiteSlice.nonzero w).mpr
      (D.unramified.admissible w hw))
    (D.spectralSystem.eigenvalues w hw) (D.hasSpectrum w hw) (HasUnitaryCentralCharacter R)
    fun hR => (R.exists_compactInvariantForm hR).elim fun b _ => ⟨D.localUnitaryForm b w⟩

/-- **The spherical character of a cuspidal local component at a good place above a place
of a subfield.** Let `L` be a number field with compact adele quotient that is an algebra
over a number field `K`, `R` a cuspidal operator realization of `GL_{r+1}` over `L`, `D` a
spectral presentation of `R`, `v` a finite place of `K` and `q` a place of `L` above `v`
outside the exceptional set of `D`. Let `F = FiniteExtension.towerPadicField v q` be the
completion `L_q` as a finite extension of `ℚ_p` through `K_v`, where `p` is the residue
characteristic of `v`. Then there is a character `χ` of the spherical Hecke algebra
`SphericalHeckeAlgebra F r` of `GL_{r+1}(L_q)` with the three properties of
`CuspidalLocalSphericalCharacterStatement`: it is the Satake character at
`D.spectralSystem.eigenvalues q hq`; under a unitary central character of `R` it is bounded
by the `L¹` norm for `sphericalHaar F r` and sends `star h` to the conjugate of `χ h`; and
every spherical function `h` acts in `D.localComponent q`, on `GL_{r+1}(L_q)` with the
topology of the completion, as `χ h` times the characteristic function of `GL_{r+1}(𝒪_q)`
(`HasSphericalScalar`). -/
def CuspidalTowerSphericalCharacterStatement : Prop :=
  ∀ {K L : Type u} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
    [CompactSpace (AdeleQuotient L)] {r : ℕ}
    (R : CuspidalOperatorRealization L r) (D : CuspidalSpectralPresentation.{u, uW} R)
    (v : FinitePlace K) (q : AdelicFunctoriality.FinitePlacesAbove L v)
    (hq : q.1 ∉ D.spectralSystem.exceptional),
    ∃ χ : SphericalHeckeAlgebra (AdelicFunctoriality.FiniteExtension.towerPadicField v q.1) r
        →ₐ[ℂ] ℂ,
      IsSatakeCharacter (AdelicFunctoriality.FiniteExtension.towerPadicField v q.1) r
        (D.spectralSystem.eigenvalues q.1 hq) χ ∧
      (HasUnitaryCentralCharacter R →
        (∀ h : SphericalHeckeAlgebra
            (AdelicFunctoriality.FiniteExtension.towerPadicField v q.1) r,
          ‖χ h‖ ≤ ∫ g, ‖h g‖
            ∂(sphericalHaar (AdelicFunctoriality.FiniteExtension.towerPadicField v q.1) r)) ∧
        ∀ h : SphericalHeckeAlgebra
            (AdelicFunctoriality.FiniteExtension.towerPadicField v q.1) r,
          χ (star h) = conj (χ h)) ∧
      ∀ h : SphericalHeckeAlgebra
          (AdelicFunctoriality.FiniteExtension.towerPadicField v q.1) r,
        HasSphericalScalar (G := FiniteLocalGL L (r + 1) q.1)
          (D.localComponent q.1).representation
          (FiniteAdelicGL.localIntegral L (r + 1) q.1 : Set (FiniteLocalGL L (r + 1) q.1))
          (fun g => h g) (χ h)

/-- The two packagings of the completion at `q` as a p-adic field have the same embedding
of `ℚ_p`, so the statement for the canonical packaging transports. -/
theorem cuspidalTowerSphericalCharacter :
    CuspidalTowerSphericalCharacterStatement.{u, uW} := by
  intro K L _ _ _ _ _ _ r R D v q hq
  have : q.1.asIdeal.LiesOver v.asIdeal := q.2
  exact exists_character_tower v q.1 (D.localComponent q.1)
    ((D.presentation.localComponent_isIrreducible_iff D.finiteSlice.nonzero q.1).mpr
      (D.unramified.irreducible q.1 hq))
    ((D.presentation.localComponent_isAdmissible_iff D.finiteSlice.nonzero q.1).mpr
      (D.unramified.admissible q.1 hq))
    (D.spectralSystem.eigenvalues q.1 hq) (D.hasSpectrum q.1 hq)
    (HasUnitaryCentralCharacter R)
    fun hR => (R.exists_compactInvariantForm hR).elim fun b _ => ⟨D.localUnitaryForm b q.1⟩

end NumberField

end Langlands.TraceFormula
