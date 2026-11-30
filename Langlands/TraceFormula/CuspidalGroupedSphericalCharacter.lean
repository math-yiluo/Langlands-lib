import Langlands.TraceFormula.CuspidalLocalSphericalCharacter
import Langlands.BaseChange.ExternalTensorTwistedCharacter
import Langlands.TraceFormula.LocalUnramifiedSphericalTests
import Langlands.TraceFormula.WeilCuspidalGroupedFactorIdentification
import Langlands.TraceFormula.LocalIntegralProduct
import Langlands.TraceFormula.CyclicBaseChangeEllipticTraceIdentityUniverse
import Langlands.Global.FiniteCompletionLocalField
import Langlands.Automorphic.CuspidalSlicePresentation
import Langlands.Representation.Smooth.Transfer.PullbackProof

/-!
# The spherical characters of a cuspidal representation above a place, grouped

Let `L` be a finite extension of a number field `K`, `D` a spectral presentation of a cuspidal
realization of `GL_{r+1}` over `L` and `v` a finite place of `K` none of whose places above
lies in the exceptional set of `D`. `CuspidalGroupedSphericalCharacterStatement` gives, at each
place `q` of `L` above `v`, the spherical character `χ q` of the local component of `D` at `q`
(Satake label, bounds under a unitary central character, `HasSphericalScalar` at `q`), and
for every family `ψ` of spherical functions at these places the identity
`HasSphericalScalar` for the function `x ↦ ∏_q ψ_q(x_q)` on `GL_{r+1}(K_v ⊗_K L)` in the
grouped factor, the tensor product of the components above `v`, with the scalar
`∏_q χ q (ψ q)`. It is proved here, from the generic lemmas `HasSphericalScalar.external`
(external tensor products) and `HasSphericalScalar.comp_continuousMulEquiv` (transport along a
topological group isomorphism). See the paired Markdown.
-/

noncomputable section

open MeasureTheory
open scoped ComplexConjugate

namespace Langlands.TraceFormula

open Langlands.Automorphic Langlands.BaseChange Langlands.Correspondence Langlands.Global
open Langlands.HarmonicAnalysis Langlands.Unramified
open Langlands.ClassFieldTheory.Global.RelativeWeilGroup (HasUnitaryCentralCharacter)
open scoped NumberField

universe u uW uI uG uV

set_option autoImplicit false

section Generic

variable {G : Type uG} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {V : Type uV} [AddCommGroup V] [Module ℂ V]

/-- `HasSphericalScalar` only depends on the set and on the values of the function. -/
theorem HasSphericalScalar.congr {ρ : Representation ℂ G V} {J J' : Set G} {h h' : G → ℂ}
    {c : ℂ} (H : HasSphericalScalar ρ J h c) (hJ : J = J') (hh : ∀ g, h g = h' g) :
    HasSphericalScalar ρ J' h' c := by
  have hfun : h = h' := funext hh
  subst hJ hfun
  exact H

/-- The operator identity for every Haar measure of mass one on `J` and every pair of tests
with the values of `h` and of the indicator of `J` gives `HasSphericalScalar`: the twisted
trace identity follows from it. -/
theorem HasSphericalScalar.of_integratedAction {ρ : Representation ℂ G V} {J : Set G}
    {h : G → ℂ} {c : ℂ}
    (H : ∀ [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G]
      [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure], μ J = 1 →
      ∀ t u : SchwartzBruhat G, (∀ g, t g = h g) →
        (∀ g, u g = J.indicator (fun _ => (1 : ℂ)) g) → ∀ hρ : IsSmooth ρ,
          Hecke.integratedAction μ ρ hρ t = c • Hecke.integratedAction μ ρ hρ u) :
    HasSphericalScalar ρ J h c := by
  constructor
  intro _ _ _ _ _ μ _ hmass t u ht hu
  have hop : ∀ hρ : IsSmooth ρ,
      Hecke.integratedAction μ ρ hρ t = c • Hecke.integratedAction μ ρ hρ u :=
    fun hρ => H μ hmass t u ht hu hρ
  exact ⟨hop, fun hρ T =>
    twistedDistribution_eq_mul_of_integratedAction_eq_smul μ ρ hρ T t u c (hop hρ.1)⟩

/-- Change of variables along a topological group isomorphism in the integrated action. -/
private theorem integratedAction_pullback_continuousMulEquiv {G₁ : Type*} [Group G₁]
    [TopologicalSpace G₁] [IsTopologicalGroup G₁] [MeasurableSpace G₁] [BorelSpace G₁]
    [MeasurableSpace G] [BorelSpace G] (μ : Measure G₁) [IsFiniteMeasureOnCompacts μ]
    (ν : Measure G) [IsFiniteMeasureOnCompacts ν] (e : G₁ ≃ₜ* G)
    (he : MeasurePreserving e μ ν) (ρ : Representation ℂ G V) (hρ : IsSmooth ρ)
    (hρ' : IsSmooth (ρ.comp e.toMonoidHom)) (f : SchwartzBruhat G) :
    Hecke.integratedAction μ (ρ.comp e.toMonoidHom) hρ'
        (Hecke.TestFunction.pullback e.toHomeomorph f) =
      Hecke.integratedAction ν ρ hρ f := by
  apply LinearMap.ext
  intro x
  let i := Hecke.actionIntegrand ρ hρ f x
  have hi : Hecke.actionIntegrand (ρ.comp e.toMonoidHom) hρ'
      (Hecke.TestFunction.pullback e.toHomeomorph f) x = i.comp e he.measurable := by
    ext g
    rfl
  change AlgebraicIntegral.integral μ (Hecke.actionIntegrand (ρ.comp e.toMonoidHom) hρ'
    (Hecke.TestFunction.pullback e.toHomeomorph f) x) = AlgebraicIntegral.integral ν i
  rw [hi]
  exact AlgebraicIntegral.integral_comp_measurePreserving i e he

/-- **Transport along a topological group isomorphism.** If `h` acts in `ρ` as `c` times the
indicator of `J`, then `h ∘ e` acts in `ρ ∘ e` as `c` times the indicator of `e⁻¹(J)`. -/
theorem HasSphericalScalar.comp_continuousMulEquiv {G₁ : Type*} [Group G₁]
    [TopologicalSpace G₁] [IsTopologicalGroup G₁] (e : G₁ ≃ₜ* G)
    {ρ : Representation ℂ G V} {J : Set G} {h : G → ℂ} {c : ℂ}
    (H : HasSphericalScalar ρ J h c) :
    HasSphericalScalar (ρ.comp e.toMonoidHom) (e ⁻¹' J) (fun x => h (e x)) c := by
  apply HasSphericalScalar.of_integratedAction
  intro _ _ _ _ _ μ _ hmass t u ht hu hρ'
  let : MeasurableSpace G := borel G
  have : BorelSpace G := ⟨rfl⟩
  have : T2Space G := e.symm.toHomeomorph.isEmbedding.t2Space
  have : LocallyCompactSpace G := e.symm.toHomeomorph.isClosedEmbedding.locallyCompactSpace
  have : TotallyDisconnectedSpace G :=
    (e.symm.toHomeomorph.isEmbedding.isTotallyDisconnected_range).mp
      (isTotallyDisconnected_of_totallyDisconnectedSpace _)
  let ν : Measure G := μ.map e
  have : ν.IsHaarMeasure := e.isHaarMeasure_map μ
  have he : MeasurePreserving e μ ν := ⟨e.continuous.measurable, rfl⟩
  have hcomp : (ρ.comp e.toMonoidHom).comp e.symm.toMonoidHom = ρ := by
    apply MonoidHom.ext
    intro g
    change ρ (e (e.symm g)) = ρ g
    rw [e.apply_symm_apply]
  have hρ : IsSmooth ρ := by
    have hs := isSmooth_comp e.symm.toMonoidHom e.symm.continuous hρ'
    rw [hcomp] at hs
    exact hs
  have hmass' : ν J = 1 := by
    rw [← hmass]
    exact MeasurableEquiv.map_apply e.toHomeomorph.toMeasurableEquiv J
  let t' : SchwartzBruhat G := Hecke.TestFunction.pullback e.symm.toHomeomorph t
  let u' : SchwartzBruhat G := Hecke.TestFunction.pullback e.symm.toHomeomorph u
  have ht' : ∀ g, t' g = h g := fun g => by
    change t (e.symm g) = h g
    rw [ht]
    exact congrArg h (e.apply_symm_apply g)
  have hu' : ∀ g, u' g = J.indicator (fun _ => (1 : ℂ)) g := fun g => by
    change u (e.symm g) = _
    rw [hu]
    by_cases hg : g ∈ J
    · have hg' : e.symm g ∈ e ⁻¹' J := by
        rw [Set.mem_preimage, e.apply_symm_apply]
        exact hg
      rw [Set.indicator_of_mem hg, Set.indicator_of_mem hg']
    · have hg' : e.symm g ∉ e ⁻¹' J := by
        rw [Set.mem_preimage, e.apply_symm_apply]
        exact hg
      rw [Set.indicator_of_notMem hg, Set.indicator_of_notMem hg']
  have htt : t = Hecke.TestFunction.pullback e.toHomeomorph t' :=
    Hecke.TestFunction.ext fun x => by
      change t x = t (e.symm (e x))
      rw [e.symm_apply_apply]
  have huu : u = Hecke.TestFunction.pullback e.toHomeomorph u' :=
    Hecke.TestFunction.ext fun x => by
      change u x = u (e.symm (e x))
      rw [e.symm_apply_apply]
  have hop := (H.scaling ν hmass' t' u' ht' hu').1 hρ
  calc Hecke.integratedAction μ (ρ.comp e.toMonoidHom) hρ' t
      = Hecke.integratedAction μ (ρ.comp e.toMonoidHom) hρ'
          (Hecke.TestFunction.pullback e.toHomeomorph t') := by rw [← htt]
    _ = Hecke.integratedAction ν ρ hρ t' :=
        integratedAction_pullback_continuousMulEquiv μ ν e he ρ hρ hρ' t'
    _ = c • Hecke.integratedAction ν ρ hρ u' := hop
    _ = c • Hecke.integratedAction μ (ρ.comp e.toMonoidHom) hρ' u := by
        rw [← integratedAction_pullback_continuousMulEquiv μ ν e he ρ hρ hρ' u', ← huu]

end Generic

section External

variable {ι : Type uI} [Fintype ι] [DecidableEq ι] {G : ι → Type uG} [∀ i, Group (G i)]
  [∀ i, TopologicalSpace (G i)] [∀ i, IsTopologicalGroup (G i)] [∀ i, T2Space (G i)]
  [∀ i, LocallyCompactSpace (G i)] [∀ i, TotallyDisconnectedSpace (G i)]
  [∀ i, SecondCountableTopology (G i)]
  {V : ι → Type uV} [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]

/-- The operator identity for the external tensor product, for the product measurable
structure. -/
private theorem external_integratedAction [∀ i, MeasurableSpace (G i)]
    [∀ i, BorelSpace (G i)]
    (ρ : ∀ i, Representation ℂ (G i) (V i)) (hρ : ∀ i, IsSmooth (ρ i))
    (J : ∀ i, Set (G i)) (hJo : ∀ i, IsOpen (J i)) (hJc : ∀ i, IsCompact (J i))
    (hJn : ∀ i, (J i).Nonempty) (h : ∀ i, G i → ℂ) (s : ∀ i, SchwartzBruhat (G i))
    (hs : ∀ i g, s i g = h i g) (c : ι → ℂ)
    (H : ∀ i, HasSphericalScalar (ρ i) (J i) (h i) (c i))
    (μ : Measure (∀ i, G i)) [μ.IsHaarMeasure] (hmass : μ (Set.univ.pi J) = 1)
    (t u : SchwartzBruhat (∀ i, G i)) (ht : ∀ x, t x = ∏ i, h i (x i))
    (hu : ∀ x, u x = (Set.univ.pi J).indicator (fun _ => (1 : ℂ)) x)
    (hτ : IsSmooth (FiniteTensor.external ρ)) :
    Hecke.integratedAction μ (FiniteTensor.external ρ) hτ t =
      (∏ i, c i) • Hecke.integratedAction μ (FiniteTensor.external ρ) hτ u := by
  classical
  let K₀ : ∀ i, TopologicalSpace.PositiveCompacts (G i) := fun i =>
    ⟨⟨J i, hJc i⟩, by
      change (interior (J i)).Nonempty
      rw [(hJo i).interior_eq]
      exact hJn i⟩
  let ν : ∀ i, Measure (G i) := fun i => Measure.haarMeasure (K₀ i)
  have hν : ∀ i, ν i (J i) = 1 := fun i => Measure.haarMeasure_self
  have hpi : Measure.pi ν (Set.univ.pi J) = 1 := by
    rw [Measure.pi_pi]
    exact Finset.prod_eq_one fun i _ => hν i
  have hμ : μ = Measure.pi ν := by
    have hv := Measure.isMulLeftInvariant_eq_smul μ (Measure.pi ν)
    have hscale : Measure.haarScalarFactor μ (Measure.pi ν) = 1 := by
      have hh := congrArg (fun m : Measure (∀ i, G i) => m (Set.univ.pi J)) hv
      rw [hmass, Measure.smul_apply, hpi, ENNReal.smul_def, smul_eq_mul, mul_one] at hh
      exact_mod_cast hh.symm
    rw [hv, hscale, one_smul]
  subst hμ
  let U : ∀ i, SchwartzBruhat (G i) := fun i =>
    Hecke.TestFunction.characteristic ⟨(hJc i).isClosed, hJo i⟩ (hJc i)
  have hU : ∀ i g, U i g = (J i).indicator (fun _ => (1 : ℂ)) g := fun i g => rfl
  have htE : t = SchwartzBruhat.piTensor s := Hecke.TestFunction.ext fun x => by
    rw [ht, SchwartzBruhat.piTensor_apply]
    exact Finset.prod_congr rfl fun i _ => (hs i (x i)).symm
  have huE : u = SchwartzBruhat.piTensor U := Hecke.TestFunction.ext fun x => by
    rw [hu, SchwartzBruhat.piTensor_apply]
    by_cases hx : x ∈ Set.univ.pi J
    · rw [Set.indicator_of_mem hx]
      symm
      apply Finset.prod_eq_one
      intro i _
      rw [hU, Set.indicator_of_mem (hx i (Set.mem_univ i))]
    · rw [Set.indicator_of_notMem hx]
      have hx' : ∃ i, x i ∉ J i := by
        by_contra hne
        exact hx fun i _ => not_not.mp (not_exists.mp hne i)
      obtain ⟨i, hi⟩ := hx'
      symm
      apply Finset.prod_eq_zero (Finset.mem_univ i)
      rw [hU, Set.indicator_of_notMem hi]
  subst htE huE
  apply PiTensorProduct.ext
  apply MultilinearMap.ext
  intro v
  simp only [LinearMap.compMultilinearMap_apply, LinearMap.smul_apply]
  rw [integratedAction_external_tprod ν ρ hρ s v, integratedAction_external_tprod ν ρ hρ U v]
  have hOp (i : ι) :
      Hecke.integratedAction (ν i) (ρ i) (hρ i) (s i) (v i) =
        c i • Hecke.integratedAction (ν i) (ρ i) (hρ i) (U i) (v i) :=
    LinearMap.congr_fun
      (((H i).scaling (ν i) (hν i) (s i) (U i) (hs i) (hU i)).1 (hρ i)) (v i)
  exact (congrArg (PiTensorProduct.tprod ℂ) (funext hOp)).trans
    (MultilinearMap.map_smul_univ (PiTensorProduct.tprod ℂ) c _)

/-- **External tensor products.** If, for every `i`, the function `h i` (the values of a
Schwartz–Bruhat function) acts in `ρ i` as `c i` times the indicator of a nonempty compact
open set `J i`, then `x ↦ ∏ i, h i (x i)` acts in the external tensor product of the `ρ i`
on `∏ i, G i` as `∏ i, c i` times the indicator of `∏ i, J i`. -/
theorem HasSphericalScalar.external (ρ : ∀ i, Representation ℂ (G i) (V i))
    (hρ : ∀ i, IsSmooth (ρ i)) (J : ∀ i, Set (G i)) (hJo : ∀ i, IsOpen (J i))
    (hJc : ∀ i, IsCompact (J i)) (hJn : ∀ i, (J i).Nonempty) (h : ∀ i, G i → ℂ)
    (hh : ∀ i, ∃ s : SchwartzBruhat (G i), ∀ g, s g = h i g) (c : ι → ℂ)
    (H : ∀ i, HasSphericalScalar (ρ i) (J i) (h i) (c i)) :
    HasSphericalScalar (FiniteTensor.external ρ) (Set.univ.pi J)
      (fun x => ∏ i, h i (x i)) (∏ i, c i) := by
  classical
  choose s hs using hh
  apply HasSphericalScalar.of_integratedAction
  intro _ _ _ m hB μ _ hmass t u ht hu hτ
  let : ∀ i, MeasurableSpace (G i) := fun i => borel (G i)
  have : ∀ i, BorelSpace (G i) := fun i => ⟨rfl⟩
  have hm : m = MeasurableSpace.pi :=
    hB.measurable_eq.trans
      (@BorelSpace.measurable_eq (∀ i, G i) _ MeasurableSpace.pi Pi.borelSpace).symm
  subst hm
  exact external_integratedAction ρ hρ J hJo hJc hJn h s hs c H μ hmass t u ht hu hτ

end External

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

open AdelicFunctoriality (FinitePlacesAbove)
open AdelicFunctoriality.FiniteExtension (towerPadicField)

variable {K L : Type u} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [FiniteDimensional K L]

/-- The `q`-coordinate of the completion coordinates `finiteTensorGLCoordinates` is the
component map `tensorComponentMap`. -/
theorem finiteTensorGLCoordinates_apply_eq_tensorComponentMap (v : FinitePlace K) (n : ℕ)
    (x : GeneralLinear n (LocalBaseChangeAlgebra K L (.inr v))) (q : FinitePlacesAbove L v) :
    finiteTensorGLCoordinates K L v n x q = tensorComponentMap n v q x := by
  rw [finiteWeilMatrixCoordinates_apply]
  rfl

/-- The grouped spherical scalar for an opaque family of local realizations at the places
above `v`. -/
private theorem groupedScalar_of_family (v : FinitePlace K) {r : ℕ}
    (Λ : ∀ q : FinitePlacesAbove L v, LocalRealization L (r + 1) q.1)
    (ψ : ∀ q : FinitePlacesAbove L v, SphericalHeckeAlgebra (towerPadicField v q.1) r)
    (c : FinitePlacesAbove L v → ℂ)
    (H : ∀ q : FinitePlacesAbove L v,
      HasSphericalScalar (G := FiniteLocalGL L (r + 1) q.1) (Λ q).representation
        (FiniteAdelicGL.localIntegral L (r + 1) q.1 : Set (FiniteLocalGL L (r + 1) q.1))
        (fun g => ψ q g) (c q)) :
    HasSphericalScalar (G := GeneralLinear (r + 1) (LocalBaseChangeAlgebra K L (.inr v)))
      (tensorPullbackRepresentation (r + 1) (finiteWeilCoefficient K L v)
        (fun q : FinitePlacesAbove L v => (Λ q).representation))
      (GeneralLinearGroup.integralSubgroup (Fin (r + 1)) (localIntegers K L v) :
        Set (GeneralLinear (r + 1) (LocalBaseChangeAlgebra K L (.inr v))))
      (fun x => ∏ q : FinitePlacesAbove L v, ψ q (finiteTensorGLCoordinates K L v (r + 1) x q))
      (∏ q : FinitePlacesAbove L v, c q) := by
  classical
  have hT := fun q : FinitePlacesAbove L v => FiniteAdelicGL.localGL_flathTopology (F := L) q.1 r
  let : ∀ q : FinitePlacesAbove L v, T2Space (FiniteLocalGL L (r + 1) q.1) := fun q => (hT q).1
  let : ∀ q : FinitePlacesAbove L v, LocallyCompactSpace (FiniteLocalGL L (r + 1) q.1) :=
    fun q => (hT q).2.1
  let : ∀ q : FinitePlacesAbove L v, TotallyDisconnectedSpace (FiniteLocalGL L (r + 1) q.1) :=
    fun q => (hT q).2.2.1
  let : ∀ q : FinitePlacesAbove L v, SecondCountableTopology (FiniteLocalGL L (r + 1) q.1) :=
    fun q => by
      let := Global.FiniteCompletion.valuativeRel q.1
      let := Global.FiniteCompletion.isNonarchimedeanLocalField q.1
      exact LocalFieldTopology.generalLinear_secondCountableTopology (q.1.adicCompletion L) (r + 1)
  have hext := HasSphericalScalar.external
    (G := fun q : FinitePlacesAbove L v => FiniteLocalGL L (r + 1) q.1)
    (fun q => (Λ q).representation) (fun q => (Λ q).isSmooth)
    (fun q => (FiniteAdelicGL.localIntegral L (r + 1) q.1 : Set (FiniteLocalGL L (r + 1) q.1)))
    (fun q => (FiniteAdelicGL.localIntegral L (r + 1) q.1).isOpen)
    (fun q => FiniteAdelicGL.isCompact_localIntegral L (r + 1) q.1)
    (fun q => ⟨1, (FiniteAdelicGL.localIntegral L (r + 1) q.1).one_mem⟩)
    (fun q g => ψ q g) (fun q => ⟨finiteTowerSphericalTest q r (ψ q), fun _ => rfl⟩) c H
  have htr := hext.comp_continuousMulEquiv (finiteTensorGLCoordinates K L v (r + 1))
  have hset : (finiteTensorGLCoordinates K L v (r + 1)) ⁻¹'
      (Set.univ.pi fun q : FinitePlacesAbove L v =>
        (FiniteAdelicGL.localIntegral L (r + 1) q.1 : Set (FiniteLocalGL L (r + 1) q.1))) =
      (GeneralLinearGroup.integralSubgroup (Fin (r + 1)) (localIntegers K L v) :
        Set (GeneralLinear (r + 1) (LocalBaseChangeAlgebra K L (.inr v)))) := by
    ext x
    rw [Set.mem_preimage, Set.mem_univ_pi]
    refine Iff.trans ?_ (mem_integralSubgroup_localIntegers_iff K L v (r + 1) x).symm
    apply forall_congr'
    intro q
    rw [finiteWeilMatrixCoordinates_apply]
    rfl
  exact (congrArg (fun ρ' => HasSphericalScalar ρ'
      (GeneralLinearGroup.integralSubgroup (Fin (r + 1)) (localIntegers K L v) :
        Set (GeneralLinear (r + 1) (LocalBaseChangeAlgebra K L (.inr v))))
      (fun x => ∏ q : FinitePlacesAbove L v, ψ q (finiteTensorGLCoordinates K L v (r + 1) x q))
      (∏ q : FinitePlacesAbove L v, c q))
    (tensorPullbackRepresentation_eq_external K L r v
      (fun q : FinitePlacesAbove L v => (Λ q).representation))).mpr
    (htr.congr hset fun _ => rfl)

/-- **The spherical characters of a cuspidal representation at the places above a good
place, with the grouped factor.** Let `L` be a number field with compact adele quotient,
finite over a number field `K`, `R` a cuspidal operator realization of `GL_{r+1}` over `L`,
`D` a spectral presentation of `R` and `v` a finite place of `K` such that no place `q` of
`L` above `v` lies in the exceptional set of `D`. For each such `q` let
`F_q = FiniteExtension.towerPadicField v q` be the completion `L_q` as a finite extension of
`ℚ_p` through `K_v`. Then there are characters `χ q` of the spherical Hecke algebras
`SphericalHeckeAlgebra F_q r` such that:

* `χ q` is the Satake character at the eigenvalues `D.spectralSystem.eigenvalues q hq`;
* if `R` has a unitary central character, then `‖χ q h‖ ≤ ∫ ‖h g‖ dg` for
  `sphericalHaar F_q r` and `χ q (star h)` is the complex conjugate of `χ q h`;
* every spherical function `h` acts in `D.localComponent q`, on `GL_{r+1}(L_q)`, as `χ q h`
  times the characteristic function of `GL_{r+1}(𝒪_q)` (`HasSphericalScalar`);
* for every family `ψ` of spherical functions at the places above `v`, the function
  `x ↦ ∏_q ψ_q(x_q)` on `GL_{r+1}(K_v ⊗_K L)`, where `x_q` is the `q`-coordinate of `x` in
  `GL_{r+1}(L_q)` (`finiteTensorGLCoordinates`, equal to `tensorComponentMap` by
  `finiteTensorGLCoordinates_apply_eq_tensorComponentMap`), acts in the grouped factor, the
  tensor product of the components `D.localComponent q` read on `GL_{r+1}(K_v ⊗_K L)`
  through these coordinates
  (`tensorPullbackRepresentation`), as `∏_q χ q (ψ q)` times the characteristic function of
  `GL_{r+1}` of the integers `localIntegers K L v` of `K_v ⊗_K L` (`HasSphericalScalar`):
  for every Haar measure giving that subgroup mass one, the operator identity and the
  identity of twisted traces against every endomorphism of the tensor product hold. -/
def CuspidalGroupedSphericalCharacterStatement : Prop :=
  ∀ {K L : Type u} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
    [FiniteDimensional K L] [CompactSpace (AdeleQuotient L)] {r : ℕ}
    (R : CuspidalOperatorRealization L r) (D : CuspidalSpectralPresentation.{u, uW} R)
    (v : FinitePlace K) (hv : ∀ q : FinitePlacesAbove L v, q.1 ∉ D.spectralSystem.exceptional),
    ∃ χ : ∀ q : FinitePlacesAbove L v, SphericalHeckeAlgebra (towerPadicField v q.1) r →ₐ[ℂ] ℂ,
      (∀ q : FinitePlacesAbove L v, IsSatakeCharacter (towerPadicField v q.1) r
        (D.spectralSystem.eigenvalues q.1 (hv q)) (χ q)) ∧
      (HasUnitaryCentralCharacter R →
        (∀ (q : FinitePlacesAbove L v) (h : SphericalHeckeAlgebra (towerPadicField v q.1) r),
          ‖χ q h‖ ≤ ∫ g, ‖h g‖ ∂(sphericalHaar (towerPadicField v q.1) r)) ∧
        ∀ (q : FinitePlacesAbove L v) (h : SphericalHeckeAlgebra (towerPadicField v q.1) r),
          χ q (star h) = conj (χ q h)) ∧
      (∀ (q : FinitePlacesAbove L v) (h : SphericalHeckeAlgebra (towerPadicField v q.1) r),
        HasSphericalScalar (G := FiniteLocalGL L (r + 1) q.1)
          (D.localComponent q.1).representation
          (FiniteAdelicGL.localIntegral L (r + 1) q.1 : Set (FiniteLocalGL L (r + 1) q.1))
          (fun g => h g) (χ q h)) ∧
      ∀ ψ : ∀ q : FinitePlacesAbove L v, SphericalHeckeAlgebra (towerPadicField v q.1) r,
        HasSphericalScalar (G := GeneralLinear (r + 1) (LocalBaseChangeAlgebra K L (.inr v)))
          (tensorPullbackRepresentation (r + 1) (finiteWeilCoefficient K L v)
            (fun q : FinitePlacesAbove L v => (D.localComponent q.1).representation))
          (GeneralLinearGroup.integralSubgroup (Fin (r + 1)) (localIntegers K L v) :
            Set (GeneralLinear (r + 1) (LocalBaseChangeAlgebra K L (.inr v))))
          (fun x => ∏ q : FinitePlacesAbove L v,
            ψ q (finiteTensorGLCoordinates K L v (r + 1) x q))
          (∏ q : FinitePlacesAbove L v, χ q (ψ q))

/-- The characters are those of `cuspidalTowerSphericalCharacter` at each place above `v`;
the grouped identity follows from the identities at the places by `HasSphericalScalar.external`
and the transport along the completion coordinates `finiteTensorGLCoordinates`. -/
theorem cuspidalGroupedSphericalCharacter :
    CuspidalGroupedSphericalCharacterStatement.{u, uW} := by
  intro K L _ _ _ _ _ _ _ r R D v hv
  have key := fun q : FinitePlacesAbove L v =>
    cuspidalTowerSphericalCharacter.{u, uW} R D v q (hv q)
  exact ⟨fun q => Classical.choose (key q), fun q => (Classical.choose_spec (key q)).1,
    fun hR => ⟨fun q => ((Classical.choose_spec (key q)).2.1 hR).1,
      fun q => ((Classical.choose_spec (key q)).2.1 hR).2⟩,
    fun q => (Classical.choose_spec (key q)).2.2,
    fun ψ => groupedScalar_of_family v (fun q => D.localComponent q.1) ψ
      (fun q => Classical.choose (key q) (ψ q))
      fun q => (Classical.choose_spec (key q)).2.2 (ψ q)⟩

end NumberField

end Langlands.TraceFormula
