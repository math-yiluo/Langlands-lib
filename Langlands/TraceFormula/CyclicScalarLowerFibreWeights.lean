import Langlands.TraceFormula.CyclicScalarSphericalInsertion
import Langlands.TraceFormula.SphericalUnitSupport
import Langlands.TraceFormula.CyclicFibreNormTrace
import Langlands.Global.AdelicFunctoriality.UniquePlaceTensor
import Langlands.TraceFormula.CyclicScalarSummandSphericalCharacters

/-!
# Ordinary weights on a lower fibre of the scalar cuspidal spectrum

Products of local traces of padded restricted tests do not change when the finite level is
enlarged by places at which the trace of the padding indicator is one. For lower summands whose
cusps have the same base-changed spherical spectra, the local traces agree on tests supported on
norm determinants, so their ordinary weights in the factored cyclic comparison differ only by the
scale and the archimedean trace; with nonnegative archimedean traces the sum of these weights
over such a family does not vanish. See the paired Markdown.
-/

noncomputable section

open MeasureTheory AlgebraicGeometry CategoryTheory
open NumberField
open Langlands.Global hiding InfinitePlace FinitePlace
open Langlands.Global.AdelicGroupPoints Langlands.Global.AdelicFunctoriality
open Langlands.Global.PositiveRealTorus Langlands.GroupScheme
open Langlands.Automorphic.GroupSchemeFunctions
open Langlands.BaseChange Langlands.QuotientIntegration Langlands.Analysis
open Langlands.HarmonicAnalysis Langlands.Archimedean Langlands.Global.ArchimedeanGL
open Langlands.Hecke Langlands.Unramified
open Langlands.Global.AdelicFunctoriality.FiniteExtension
open Langlands.TraceFormula.AdelicGroupAutomorphism Langlands.Analysis.OperatorIdeals
open scoped CompactlySupported CategoryTheory.MonObj TensorProduct

namespace Langlands.TraceFormula

universe u uV

section Padding

attribute [local instance] Classical.decEq

variable (K : Type u) [Field K] [NumberField K]
  {G : GroupScheme (Spec (CommRingCat.of K))} [IsAffine G.X.left]
  (U : ∀ v : Langlands.Global.FinitePlace K, OpenSubgroup (PlaceGroupPoints K G (.inr v)))
  (hU : ∀ v, IsCompact (U v : Set (PlaceGroupPoints K G (.inr v))))

/-- If a family of local functionals takes the value one on the padding indicator at every place
outside `t ∪ E`, then the product over a finite level `u ⊇ t ∪ E` of the functionals of the padded
tests does not depend on `u`. -/
theorem prod_padRestrictedFiniteTests_eq {t E u u' : Finset (Langlands.Global.FinitePlace K)}
    (D : ∀ p : Langlands.Global.FinitePlace K, SchwartzBruhat (PlaceGroupPoints K G (.inr p)) → ℂ)
    (hone : ∀ p, p ∉ t → p ∉ E → D p (TestFunction.characteristic (U p).isClopen (hU p)) = 1)
    (f : ∀ p : t, SchwartzBruhat (PlaceGroupPoints K G (.inr p.1)))
    (hu : t ∪ E ⊆ u) (huu' : u ⊆ u') :
    ∏ p : u', D p.1 (padRestrictedFiniteTests K U hU f p) =
      ∏ p : u, D p.1 (padRestrictedFiniteTests K U hU f p) := by
  classical
  let g : Langlands.Global.FinitePlace K → ℂ := fun p =>
    if h : p ∈ t then D p (f ⟨p, h⟩) else D p (TestFunction.characteristic (U p).isClopen (hU p))
  have hpad (w : Finset (Langlands.Global.FinitePlace K)) (p : w) :
      D p.1 (padRestrictedFiniteTests K U hU f p) = g p.1 := by
    simp only [g, padRestrictedFiniteTests]
    split_ifs <;> rfl
  have hprod (w : Finset (Langlands.Global.FinitePlace K)) :
      ∏ p : w, D p.1 (padRestrictedFiniteTests K U hU f p) = ∏ p ∈ w, g p := by
    rw [← Finset.prod_coe_sort w g]
    exact Finset.prod_congr rfl fun p _ => hpad w p
  rw [hprod u', hprod u]
  symm
  refine Finset.prod_subset huu' fun p _ hp => ?_
  have hpt : p ∉ t := fun h => hp (hu (Finset.mem_union_left _ h))
  have hpE : p ∉ E := fun h => hp (hu (Finset.mem_union_right _ h))
  simp only [g, dite_eq_right hpt]
  exact hone p hpt hpE

end Padding

section Positivity

/-- A summable family `a i * c` with `a` nonnegative real, one positive term and `c ≠ 0` has
nonzero sum. -/
theorem tsum_ofReal_mul_ne_zero {X : Type*} (a : X → ℝ) (ha : ∀ i, 0 ≤ a i) (i₀ : X)
    (hi₀ : 0 < a i₀) {c : ℂ} (hc : c ≠ 0) (hs : Summable fun i => (a i : ℂ) * c) :
    ∑' i, (a i : ℂ) * c ≠ 0 := by
  have hsa : Summable fun i => (a i : ℂ) := by
    have h := hs.mul_right c⁻¹
    simpa only [mul_assoc, mul_inv_cancel₀ hc, mul_one] using h
  have hsr : Summable a := Complex.summable_ofReal.mp hsa
  rw [tsum_mul_right, ← Complex.ofReal_tsum]
  refine mul_ne_zero ?_ hc
  exact Complex.ofReal_ne_zero.mpr (hsr.tsum_pos ha i₀ hi₀).ne'

end Positivity



open GlobalizationTensor WeilGeneralLinearCuspidalTransport


set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 5000
set_option maxHeartbeats 5200000
set_option synthInstance.maxHeartbeats 440000

private local instance lowerFibreWeightsBaseAffine (K : Type u) [Field K] (n : ℕ) :
    IsAffine (cyclicBaseGroup K n).X.left :=
  GroupScheme.GeneralLinear.isAffine_groupScheme (Fin n) (CommRingCat.of K)
private local instance lowerFibreWeightsBaseSmooth (K : Type u) [Field K] (n : ℕ) :
    Smooth (cyclicBaseGroup K n).X.hom :=
  GroupScheme.GeneralLinear.smoothStatement (Fin n) (CommRingCat.of K)
private local instance lowerFibreWeightsMatrixMeasurable {R : Type*} [CommRing R]
    [TopologicalSpace R] (n : ℕ) : MeasurableSpace (GeneralLinear n R) := borel _
private local instance lowerFibreWeightsMatrixBorel {R : Type*} [CommRing R]
    [TopologicalSpace R] (n : ℕ) : BorelSpace (GeneralLinear n R) := ⟨rfl⟩

variable (K L : Type u) [Field K] [NumberField K] [Field L] [NumberField L]
  [Algebra K L] [FiniteDimensional K L] (r : ℕ)

set_option hygiene false in
local notation "G" => cyclicBaseGroup K (r + 1)
set_option hygiene false in
local notation "W" => cyclicWeilGroup K L (r + 1)
set_option hygiene false in
local notation "Z" => Gm (Spec (CommRingCat.of K))
set_option hygiene false in
local notation "zF" => GroupScheme.GeneralLinear.scalarTorus (Fin (r + 1)) (CommRingCat.of K)
set_option hygiene false in
local notation "zE" => weilGeneralLinearScalarMap K L r
set_option hygiene false in
local notation "zIso" => splitTorus.gmIso (Spec (CommRingCat.of K))
set_option hygiene false in
local notation "hGF" => isConnectedReductive_generalLinear K (Fin (r + 1))
set_option hygiene false in
local notation "hGE" => cyclicWeilGroup_isConnectedReductive K L r

private local instance lowerFibreWeightsBaseCharacterIndex :
    (characterRestrict zF).range.FiniteIndex :=
  scalarCharacter_finiteIndex K r
private local instance lowerFibreWeightsWeilCharacterIndex :
    (characterRestrict zE).range.FiniteIndex :=
  weilScalarCharacter_finiteIndex K L r
private local instance lowerFibreWeightsWeilAffine : IsAffine (W).X.left := by
  let : IsAffineHom (W).X.hom := (hGE).isAffineHom
  exact isAffine_of_isAffineHom (W).X.hom
private local instance lowerFibreWeightsWeilFiniteType : LocallyOfFiniteType (W).X.hom := by
  let : Smooth (W).X.hom := (hGE).smooth
  infer_instance
private local instance lowerFibreWeightsBaseUnimodular :
    (Measure.haar : Measure (normOneSubgroup K G)).IsMulRightInvariant :=
  normOneHaarRightInvariant K G (hGF).smooth (hGF).connectedSpace
private local instance lowerFibreWeightsWeilUnimodular :
    (Measure.haar : Measure (normOneSubgroup K W)).IsMulRightInvariant :=
  normOneHaarRightInvariant K W (hGE).smooth (hGE).connectedSpace

omit [NumberField L] in
private theorem lowerFibreWeightsWeilCentral : IsCentral zE :=
  let : Algebra.FormallyUnramified K L := Algebra.FormallyUnramified.of_isSeparable K L
  (weilGeneralLinearScalarTorus K L r).1.1.2

set_option hygiene false in
local notation "hiF" => scalarCharacter_injective K r
set_option hygiene false in
local notation "hiE" => weilScalarCharacter_injective K L r
set_option hygiene false in
local notation "hcF" => scalar_isCentral K r
set_option hygiene false in
local notation "hcE" => lowerFibreWeightsWeilCentral K L r

variable (σ : L ≃ₐ[K] L)

set_option hygiene false in
local notation "n" => (r + 1)
set_option hygiene false in
local notation "Vf" => Langlands.Global.FinitePlace K
set_option hygiene false in
local notation "UF" => baseSpectralIntegralSubgroup K n
set_option hygiene false in
local notation "UE" => weilSpectralIntegralSubgroup K L n
set_option hygiene false in
local notation "μF" => baseSpectralFiniteHaar K n
set_option hygiene false in
local notation "μE" => weilSpectralFiniteHaar K L n
set_option hygiene false in
local notation "dF" => GeneralLinearGroupPoints.infiniteHomeomorph K n
set_option hygiene false in
local notation "dE" => cyclicWeilInfiniteHomeomorph K L r

private local instance lowerFibreWeightsMatrixInfiniteMeasurable (F : Type u) [Field F]
    [NumberField F] (k : ℕ) : MeasurableSpace (InfiniteAdelicGL F k) := borel _
private local instance lowerFibreWeightsMatrixInfiniteBorel (F : Type u) [Field F]
    [NumberField F] (k : ℕ) : BorelSpace (InfiniteAdelicGL F k) := ⟨rfl⟩

private local instance lowerFibreWeightsBaseLC (v : Vf) :
    LocallyCompactSpace (PlaceGroupPoints K G (.inr v)) := by
  let := FiniteCompletion.valuativeRel v
  let := FiniteCompletion.isNonarchimedeanLocalField v
  exact (localGLHomeomorph K n (.inr v)).toHomeomorph.locallyCompactSpace_iff.mpr
    (LocalFieldTopology.generalLinear_locallyCompactSpace (v.adicCompletion K) n)

private local instance lowerFibreWeightsBaseTD (v : Vf) :
    TotallyDisconnectedSpace (PlaceGroupPoints K G (.inr v)) := by
  let := FiniteCompletion.valuativeRel v
  let := FiniteCompletion.isNonarchimedeanLocalField v
  let c : PlaceGroupPoints K G (.inr v) ≃ₜ* GeneralLinear n (v.adicCompletion K) :=
    localGLHomeomorph K n (.inr v)
  let : TotallyDisconnectedSpace (GeneralLinear n (v.adicCompletion K)) :=
    LocalFieldTopology.generalLinear_totallyDisconnectedSpace (v.adicCompletion K) n
  exact c.toHomeomorph.symm.totallyDisconnectedSpace

private local instance lowerFibreWeightsWeilLC (v : Vf) :
    LocallyCompactSpace (PlaceGroupPoints K W (.inr v)) := by
  let Fv := v.adicCompletion K
  let Ev := LocalBaseChangeAlgebra K L (.inr v)
  let : Algebra Fv Ev := LocalBaseChangeAlgebra.algebra K L (.inr v)
  let : IsModuleTopology Fv Ev := LocalBaseChangeAlgebra.isModuleTopology K L (.inr v)
  let : Module.Finite Fv Ev := LocalBaseChangeAlgebra.moduleFinite K L (.inr v)
  let := FiniteCompletion.valuativeRel v
  let := FiniteCompletion.isNonarchimedeanLocalField v
  exact (localPointsHomeomorph K L n (.inr v)).toHomeomorph.locallyCompactSpace_iff.mpr
    (generalLinear_locallyCompactSpace_of_finite Fv Ev n)

private local instance lowerFibreWeightsWeilTD (v : Vf) :
    TotallyDisconnectedSpace (PlaceGroupPoints K W (.inr v)) := by
  let Fv := v.adicCompletion K
  let Ev := LocalBaseChangeAlgebra K L (.inr v)
  let : Algebra Fv Ev := LocalBaseChangeAlgebra.algebra K L (.inr v)
  let : IsModuleTopology Fv Ev := LocalBaseChangeAlgebra.isModuleTopology K L (.inr v)
  let : Module.Finite Fv Ev := LocalBaseChangeAlgebra.moduleFinite K L (.inr v)
  let := FiniteCompletion.valuativeRel v
  let := FiniteCompletion.isNonarchimedeanLocalField v
  let c : PlaceGroupPoints K W (.inr v) ≃ₜ* GeneralLinear n Ev :=
    localPointsHomeomorph K L n (.inr v)
  let : TotallyDisconnectedSpace (GeneralLinear n Ev) :=
    generalLinear_totallyDisconnectedSpace_of_finite Fv Ev n
  exact c.toHomeomorph.symm.totallyDisconnectedSpace

private local instance lowerFibreWeightsBaseFiniteHaar (v : Vf) : (μF v).IsHaarMeasure :=
  baseSpectralFiniteHaar_isHaar K n v
private local instance lowerFibreWeightsWeilFiniteHaar (v : Vf) : (μE v).IsHaarMeasure :=
  weilSpectralFiniteHaar_isHaar K L n v

variable (mF : ∀ a : InfinitePlace K, Measure (GeneralLinear n a.Completion))
  (mL : ∀ a : InfinitePlace L, Measure (GeneralLinear n a.Completion))
  (D : CyclicScalarCuspidalSpectra K L r σ)

set_option hygiene false in
local notation "m∞F" => infiniteAdelicProductHaar K n mF
set_option hygiene false in
local notation "m∞E" => infiniteAdelicProductHaar L n mL
set_option hygiene false in
local notation "μ∞F" => (m∞F).map (dF).symm
set_option hygiene false in
local notation "μ∞E" => (m∞E).map (dE).symm
set_option hygiene false in
local notation "Fixed" => {Q : D.twisted // D.perm Q = Q}

private local instance lowerFibreWeightsBaseComplete (Q : D.ordinary) : CompleteSpace Q.val :=
  D.ordinary_complete Q
private local instance lowerFibreWeightsWeilComplete (Q : D.twisted) : CompleteSpace Q.val :=
  D.twisted_complete Q

section LowerFibre

attribute [local instance] Classical.decEq

variable (C : CyclicScalarFactoredSpectra K L r σ mF mL D)
  (l : ℕ) (A : MatchedAdelicArchimedeanConvolution K L n σ l mF mL)
  (hUF : ∀ p, IsCompact (UF p : Set (PlaceGroupPoints K G (.inr p))))
  (hUE : ∀ p, IsCompact (UE p : Set (PlaceGroupPoints K W (.inr p))))

set_option hygiene false in
local notation "bF" => archimedeanConvolutionValue K n mF A.lower
set_option hygiene false in
local notation "bE" => archimedeanConvolutionValue L n mL A.upper

variable (hbF : Integrable ((bF : InfiniteAdelicGL K n → ℂ) ∘ dF) μ∞F)
  (hbE : Integrable ((bE : InfiniteAdelicGL L n → ℂ) ∘ dE) μ∞E)
  (H : CyclicLocalHaarData K L n) (s : Finset Vf) (c : ℝ)

set_option hygiene false in
local notation "DF[" Q "]" => fun (p : Vf) (f : SchwartzBruhat (PlaceGroupPoints K G (.inr p))) =>
  Character.distribution (μF p) ((C.lower Q).ρ p) ((C.lower Q).admissible p) f

/-- Outside the exceptional set of the factor of a lower summand, the trace of the indicator of
the integral subgroup is one. -/
theorem lower_unitTrace_eq_one (Q : D.ordinary) (p : Vf) (hp : p ∉ (C.lower Q).exceptional) :
    DF[Q] p (TestFunction.characteristic (UF p).isClopen (hUF p)) = 1 := by
  obtain ⟨hm, hdim⟩ := (C.lower Q).unitFixedLine p hp
  change Character.distribution (μF p) ((C.lower Q).ρ p) ((C.lower Q).admissible p)
    (TestFunction.characteristic (UF p).isClopen (hUF p)) = 1
  rw [distribution_characteristic_of_mass_one (μF p) (UF p) (hUF p) _ _ hm, hdim, Nat.cast_one]

/-- The finite factor of the ordinary weight of a lower summand: the product of its local traces
of the padded finite tests. -/
def cyclicScalarLowerFiniteProduct (t : Finset Vf) (P : CyclicMatchedFiniteTests K L r σ l H t)
    (Q : D.ordinary) : ℂ :=
  let f₀ := fun p : t => baseSpectralFiniteTest K n p.1 (P.lower p)
  ∏ p : (t ∪ (C.lower Q).exceptional : Finset Vf),
    DF[Q] p.1 (padRestrictedFiniteTests K UF hUF f₀ p)

theorem cyclicScalarLowerWeight_eq (t : Finset Vf) (P : CyclicMatchedFiniteTests K L r σ l H t)
    (Q : D.ordinary) :
    cyclicScalarLowerWeight K L r σ mF mL D C l A hUF hbF H t P Q =
      ((C.lower Q).scale : ℂ) *
        operatorTrace (E := (C.lower Q).H) (integratedIsometricAction μ∞F (C.lower Q).σ
          (C.lower Q).archNorm (C.lower Q).archMeas _ hbF) *
        cyclicScalarLowerFiniteProduct K L r σ mF mL D C l hUF H t P Q := rfl

/-- **Equal finite factors.** If two lower summands have the same local traces on the finite
tests at the places of `t` and on the integral indicators outside `t`, their finite factors are
equal. -/
theorem cyclicScalarLowerFiniteProduct_eq (t : Finset Vf)
    (P : CyclicMatchedFiniteTests K L r σ l H t) (Q₀ Q : D.ordinary)
    (htr : ∀ (p : Vf) (hp : p ∈ t),
      DF[Q] p (baseSpectralFiniteTest K n p (P.lower ⟨p, hp⟩)) =
        DF[Q₀] p (baseSpectralFiniteTest K n p (P.lower ⟨p, hp⟩)))
    (hunit : ∀ p : Vf, p ∉ t →
      DF[Q] p (TestFunction.characteristic (UF p).isClopen (hUF p)) =
        DF[Q₀] p (TestFunction.characteristic (UF p).isClopen (hUF p))) :
    cyclicScalarLowerFiniteProduct K L r σ mF mL D C l hUF H t P Q =
      cyclicScalarLowerFiniteProduct K L r σ mF mL D C l hUF H t P Q₀ := by
  let f₀ := fun p : t => baseSpectralFiniteTest K n p.1 (P.lower p)
  let u : Finset Vf := t ∪ (C.lower Q).exceptional ∪ (C.lower Q₀).exceptional
  have h1 : cyclicScalarLowerFiniteProduct K L r σ mF mL D C l hUF H t P Q =
      ∏ p : u, DF[Q] p.1 (padRestrictedFiniteTests K UF hUF f₀ p) :=
    (prod_padRestrictedFiniteTests_eq K UF hUF (fun p => DF[Q] p)
      (fun p _ hp => lower_unitTrace_eq_one K L r σ mF mL D C hUF Q p hp) f₀
      (subset_refl _) Finset.subset_union_left).symm
  have h2 : cyclicScalarLowerFiniteProduct K L r σ mF mL D C l hUF H t P Q₀ =
      ∏ p : u, DF[Q₀] p.1 (padRestrictedFiniteTests K UF hUF f₀ p) := by
    refine (prod_padRestrictedFiniteTests_eq K UF hUF (fun p => DF[Q₀] p)
      (fun p _ hp => lower_unitTrace_eq_one K L r σ mF mL D C hUF Q₀ p hp) f₀
      (subset_refl _) ?_).symm
    intro p hp
    rcases Finset.mem_union.mp hp with h | h
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ h)
    · exact Finset.mem_union_right _ h
  rw [h1, h2]
  refine Finset.prod_congr rfl fun p _ => ?_
  by_cases hp : p.1 ∈ t
  · simp only [padRestrictedFiniteTests, dite_eq_left hp]
    exact htr p.1 hp
  · simp only [padRestrictedFiniteTests, dite_eq_right hp]
    exact hunit p.1 hp

local instance lowerFibreWeightsRationalGroup (F : Type u) [Field F] [NumberField F] (m : ℕ) :
    AddCommGroup (Langlands.Automorphic.RationalInvariantFunctions F m) := Submodule.addCommGroup _
local instance lowerFibreWeightsContinuousGroup (F : Type u) [Field F] [NumberField F] (m : ℕ) :
    AddCommGroup (Langlands.Automorphic.ContinuousRationalFunctions F m) := Submodule.addCommGroup _
local instance lowerFibreWeightsSmoothGroup (F : Type u) [Field F] [NumberField F] (m : ℕ) :
    AddCommGroup (Langlands.Automorphic.FiniteSmoothRationalFunctions F m) :=
  Submodule.addCommGroup _
local instance lowerFibreWeightsFormsGroup (F : Type u) [Field F] [NumberField F] (m : ℕ) :
    AddCommGroup (Langlands.Automorphic.AutomorphicForms F m) := Submodule.addCommGroup _
local instance lowerFibreWeightsLocalGroup {F : Type u} [Field F] [NumberField F] {m : ℕ}
    {v : Langlands.Global.FinitePlace F} (A : Langlands.Automorphic.LocalRealization F m v) :
    AddCommGroup A.Space := Submodule.addCommGroup _

local instance lowerFibreWeightsValuativeRel (v : Vf) : ValuativeRel (v.adicCompletion K) :=
  (CompletionPadic.topologicalData v).valuativeRel
local instance lowerFibreWeightsLocalField (v : Vf) :
    IsNonarchimedeanLocalField (v.adicCompletion K) := (CompletionPadic.topologicalData v).localField
local instance lowerFibreWeightsLocalT2 (v : Vf) : T2Space (FiniteLocalGL K n v) :=
  LocalFieldTopology.generalLinear_t2Space (v.adicCompletion K) n
local instance lowerFibreWeightsLocalLC (v : Vf) : LocallyCompactSpace (FiniteLocalGL K n v) :=
  LocalFieldTopology.generalLinear_locallyCompactSpace (v.adicCompletion K) n
local instance lowerFibreWeightsLocalTD (v : Vf) : TotallyDisconnectedSpace (FiniteLocalGL K n v) :=
  LocalFieldTopology.generalLinear_totallyDisconnectedSpace (v.adicCompletion K) n

/-- **Equal traces on norm determinants.** Let `Pr Q` be spectral presentations of realizations
of the lower summands whose local traces are those of the factors `C.lower Q`. If the spectral
systems of the presentations of `j` and `Q₀` have the same residue-degree powers for `L`, then
the local traces of `C.lower j` and `C.lower Q₀` agree on every finite test supported on elements
whose determinant is a norm from `K_v ⊗_K L`. -/
theorem lower_distribution_eq_of_sameResidueDegreePowers [CompactSpace (AdeleQuotient K)]
    (hσl : IsCyclicAlgebra σ l)
    (Sr : D.ordinary → Langlands.Automorphic.CuspidalOperatorRealization K r)
    (Pr : ∀ Q : D.ordinary, Langlands.Automorphic.CuspidalSpectralPresentation.{u, uV} (Sr Q))
    (hloc : ∀ (Q : D.ordinary) (v : Vf),
      ((Pr Q).localComponent v).IsIrreducible ∧ ((Pr Q).localComponent v).IsAdmissible)
    (htrace : ∀ (Q : D.ordinary) (v : Vf) (hπ : IsAdmissible ((Pr Q).localComponent v).representation)
        (f : SchwartzBruhat (FiniteLocalGL K n v)),
      DF[Q] v (baseSpectralFiniteTest K n v f) =
        Character.distribution (finiteIntegralHaar K n v) ((Pr Q).localComponent v).representation
          hπ f)
    (Q₀ j : D.ordinary)
    (hsame : Unramified.SpectralSystem.SameResidueDegreePowers L (Pr j).spectralSystem
      (Pr Q₀).spectralSystem)
    (v : Vf) (f : SchwartzBruhat (FiniteLocalGL K n v))
    (hf : ∀ g, f g ≠ 0 → GeneralLinear.determinant g ∈
      (Units.map (Algebra.norm (v.adicCompletion K) :
        (v.adicCompletion K ⊗[K] L) →* v.adicCompletion K)).range) :
    DF[j] v (baseSpectralFiniteTest K n v f) = DF[Q₀] v (baseSpectralFiniteTest K n v f) := by
  have hgal := hσl.isGalois_and_zpowers
  have : IsGalois K L := hgal.1
  have : IsCyclic (L ≃ₐ[K] L) := ⟨⟨σ, hgal.2⟩⟩
  rw [htrace j v (hloc j v).2 f, htrace Q₀ v (hloc Q₀ v).2 f]
  exact cyclicFibreNormTrace.{u, uV, uV} K L r (Sr j) (Sr Q₀) (Pr j) (Pr Q₀) hsame v
    (hloc j v).1 (hloc Q₀ v).1 (hloc j v).2 (hloc Q₀ v).2 (finiteIntegralHaar K n v) f hf

/-- **Equal unit traces at unramified places.** Under the hypotheses of
`lower_distribution_eq_of_sameResidueDegreePowers`, at a finite place above which `L/K` is
unramified, the local traces of `C.lower j` and `C.lower Q₀` agree on the indicator of the
integral subgroup. -/
theorem lower_unitTrace_eq_of_sameResidueDegreePowers [CompactSpace (AdeleQuotient K)]
    (hσl : IsCyclicAlgebra σ l)
    (Sr : D.ordinary → Langlands.Automorphic.CuspidalOperatorRealization K r)
    (Pr : ∀ Q : D.ordinary, Langlands.Automorphic.CuspidalSpectralPresentation.{u, uV} (Sr Q))
    (hloc : ∀ (Q : D.ordinary) (v : Vf),
      ((Pr Q).localComponent v).IsIrreducible ∧ ((Pr Q).localComponent v).IsAdmissible)
    (htrace : ∀ (Q : D.ordinary) (v : Vf) (hπ : IsAdmissible ((Pr Q).localComponent v).representation)
        (f : SchwartzBruhat (FiniteLocalGL K n v)),
      DF[Q] v (baseSpectralFiniteTest K n v f) =
        Character.distribution (finiteIntegralHaar K n v) ((Pr Q).localComponent v).representation
          hπ f)
    (Q₀ j : D.ordinary)
    (hsame : Unramified.SpectralSystem.SameResidueDegreePowers L (Pr j).spectralSystem
      (Pr Q₀).spectralSystem)
    (p : Vf) (hp : ∀ q : FinitePlacesAbove L p, q.1.asIdeal.ramificationIdx (𝓞 K) = 1) :
    DF[j] p (TestFunction.characteristic (UF p).isClopen (hUF p)) =
      DF[Q₀] p (TestFunction.characteristic (UF p).isClopen (hUF p)) := by
  have h1 : TestFunction.characteristic (UF p).isClopen (hUF p) =
      baseSpectralFiniteTest K n p (finiteSphericalTest p r 1) := by
    rw [← baseSpectralSphericalTest_eq_baseSpectralFiniteTest, baseSpectralSphericalTest_one]
  rw [h1]
  exact lower_distribution_eq_of_sameResidueDegreePowers K L r σ mF mL D C l hσl Sr Pr hloc
    htrace Q₀ j hsame p (finiteSphericalTest p r 1) fun g hg =>
      det_mem_range_tensorNorm_of_unramified p hp g
        (mem_localIntegral_of_finiteSphericalTest_one_ne_zero p r g hg)

/-- **The ordinary weights on a lower fibre do not cancel.** Let `e : X → D.ordinary` index a
family of lower summands whose presentations have the same residue-degree powers for `L` as
that of `Q₀ = e x₀`. Suppose `L/K` is unramified outside the level `t`, the finite tests of `P`
at the places of `t` are supported on norm determinants, the finite factor of `Q₀` is nonzero,
the archimedean traces of all lower summands are nonnegative reals and that of `Q₀` is nonzero,
and the weights of the family are summable. Then their sum is nonzero. -/
theorem tsum_cyclicScalarLowerWeight_ne_zero [CompactSpace (AdeleQuotient K)]
    (hσl : IsCyclicAlgebra σ l)
    (Sr : D.ordinary → Langlands.Automorphic.CuspidalOperatorRealization K r)
    (Pr : ∀ Q : D.ordinary, Langlands.Automorphic.CuspidalSpectralPresentation.{u, uV} (Sr Q))
    (hloc : ∀ (Q : D.ordinary) (v : Vf),
      ((Pr Q).localComponent v).IsIrreducible ∧ ((Pr Q).localComponent v).IsAdmissible)
    (htrace : ∀ (Q : D.ordinary) (v : Vf) (hπ : IsAdmissible ((Pr Q).localComponent v).representation)
        (f : SchwartzBruhat (FiniteLocalGL K n v)),
      DF[Q] v (baseSpectralFiniteTest K n v f) =
        Character.distribution (finiteIntegralHaar K n v) ((Pr Q).localComponent v).representation
          hπ f)
    (t : Finset Vf) (P : CyclicMatchedFiniteTests K L r σ l H t)
    (hram : ∀ p : Vf, p ∉ t → ∀ q : FinitePlacesAbove L p, q.1.asIdeal.ramificationIdx (𝓞 K) = 1)
    (hnorm : ∀ (p : Vf) (hp : p ∈ t) (g : FiniteLocalGL K n p), P.lower ⟨p, hp⟩ g ≠ 0 →
      GeneralLinear.determinant g ∈ (Units.map (Algebra.norm (p.adicCompletion K) :
        (p.adicCompletion K ⊗[K] L) →* p.adicCompletion K)).range)
    {X : Type*} (e : X → D.ordinary) (x₀ : X)
    (hsame : ∀ x, Unramified.SpectralSystem.SameResidueDegreePowers L (Pr (e x)).spectralSystem
      (Pr (e x₀)).spectralSystem)
    (hfin : cyclicScalarLowerFiniteProduct K L r σ mF mL D C l hUF H t P (e x₀) ≠ 0)
    (harch : ∀ Q : D.ordinary, ∃ y : ℝ, 0 ≤ y ∧
      operatorTrace (E := (C.lower Q).H) (integratedIsometricAction μ∞F (C.lower Q).σ
        (C.lower Q).archNorm (C.lower Q).archMeas _ hbF) = y)
    (harch₀ : operatorTrace (E := (C.lower (e x₀)).H) (integratedIsometricAction μ∞F
      (C.lower (e x₀)).σ (C.lower (e x₀)).archNorm (C.lower (e x₀)).archMeas _ hbF) ≠ 0)
    (hsum : Summable fun x => cyclicScalarLowerWeight K L r σ mF mL D C l A hUF hbF H t P (e x)) :
    ∑' x, cyclicScalarLowerWeight K L r σ mF mL D C l A hUF hbF H t P (e x) ≠ 0 := by
  choose y hy0 hy using harch
  let a : X → ℝ := fun x => (C.lower (e x)).scale * y (e x)
  have hw : ∀ x, cyclicScalarLowerWeight K L r σ mF mL D C l A hUF hbF H t P (e x) =
      (a x : ℂ) * cyclicScalarLowerFiniteProduct K L r σ mF mL D C l hUF H t P (e x₀) := by
    intro x
    rw [cyclicScalarLowerWeight_eq, hy (e x),
      cyclicScalarLowerFiniteProduct_eq K L r σ mF mL D C l hUF H t P (e x₀) (e x)
        (fun p hp => lower_distribution_eq_of_sameResidueDegreePowers K L r σ mF mL D C l hσl Sr
          Pr hloc htrace (e x₀) (e x) (hsame x) p _ (hnorm p hp))
        (fun p hp => lower_unitTrace_eq_of_sameResidueDegreePowers K L r σ mF mL D C l hUF hσl Sr
          Pr hloc htrace (e x₀) (e x) (hsame x) p (hram p hp))]
    simp only [a, Complex.ofReal_mul]
  simp_rw [hw] at hsum ⊢
  refine tsum_ofReal_mul_ne_zero a (fun x => mul_nonneg (C.lower (e x)).scale_pos.le (hy0 (e x)))
    x₀ ?_ hfin hsum
  refine mul_pos (C.lower (e x₀)).scale_pos (lt_of_le_of_ne (hy0 (e x₀)) ?_)
  intro h0
  apply harch₀
  rw [hy (e x₀), ← h0, Complex.ofReal_zero]

set_option hygiene false in
local notation "Tail" => {p : Vf // p ∉ s}
set_option hygiene false in
local notation "SF" => cyclicScalarLowerUnitSupport K L r σ mF mL D C hUF s

/-- **The lower character fibre has equal residue-degree powers.** Let `Pr Q` be spectral
presentations of the lower summands with the Satake property of
`CyclicScalarLowerSummandPresentationsStatement`: a character `χ` of the spherical Hecke algebra
at `p ∉ exceptional` whose ratio formula holds against a nonzero trace of the integral indicator
is the Satake character of the spectrum of `Pr Q` at `p`. Let `χF j p` (for `j` in the lower unit
support `SF` at the level `s` and `p ∉ s`) satisfy the ratio formula, and `b p q` be unramified
base change homomorphisms. If `χF j p ∘ b p q = χF j₀ p ∘ b p q` for all `p ∉ s` and `q | p`,
the presentations of `j` and `j₀` have the same residue-degree powers for `L`. -/
theorem sameResidueDegreePowers_of_lowerFibre [CompactSpace (AdeleQuotient K)]
    (Sr : D.ordinary → Langlands.Automorphic.CuspidalOperatorRealization K r)
    (Pr : ∀ Q : D.ordinary, Langlands.Automorphic.CuspidalSpectralPresentation.{u, uV} (Sr Q))
    (hsat : ∀ (Q : D.ordinary) (p : Vf) (hp : p ∉ (Pr Q).spectralSystem.exceptional)
      (χ : SphericalHeckeAlgebra (CompletionPadic.padicField p) r →ₐ[ℂ] ℂ),
      Character.distribution (μF p) ((C.lower Q).ρ p) ((C.lower Q).admissible p)
          (TestFunction.characteristic (baseSpectralIntegralSubgroup K n p).isClopen
            (isCompact_glIntegralSubgroup K n p)) ≠ 0 →
      (∀ x : SphericalHeckeAlgebra (CompletionPadic.padicField p) r,
        Character.distribution (μF p) ((C.lower Q).ρ p) ((C.lower Q).admissible p)
            (baseSpectralFiniteTest K n p (finiteSphericalTest p r x)) =
          Character.distribution (μF p) ((C.lower Q).ρ p) ((C.lower Q).admissible p)
              (TestFunction.characteristic (baseSpectralIntegralSubgroup K n p).isClopen
                (isCompact_glIntegralSubgroup K n p)) * χ x) →
      Langlands.BaseChange.IsSatakeCharacter (CompletionPadic.padicField p) r
        ((Pr Q).spectralSystem.eigenvalues p hp) χ)
    (b : (p : Tail) → (q : FinitePlacesAbove L p.1) →
      SphericalHeckeAlgebra (FiniteExtension.towerPadicField p.1 q.1) r →ₐ[ℂ]
        SphericalHeckeAlgebra (CompletionPadic.padicField p.1) r)
    (hb : ∀ (p : Tail) (q : FinitePlacesAbove L p.1), q.1.asIdeal.ramificationIdx (𝓞 K) = 1 ∧
      IsUnramifiedBaseChangeHom (CompletionPadic.padicField p.1)
        (FiniteExtension.towerPadicField p.1 q.1) (q.1.asIdeal.inertiaDeg (𝓞 K)) r (b p q))
    (χF : SF → (p : Tail) → SphericalHeckeAlgebra (CompletionPadic.padicField p.1) r →ₐ[ℂ] ℂ)
    (hχF : ∀ (j : SF) (p : Tail) (x : SphericalHeckeAlgebra (CompletionPadic.padicField p.1) r),
      DF[j.1] p.1 (baseSpectralFiniteTest K n p.1 (finiteSphericalTest p.1 r x)) =
        DF[j.1] p.1 (TestFunction.characteristic (UF p.1).isClopen (hUF p.1)) * χF j p x)
    (j j₀ : SF) (hfib : ∀ (p : Tail) (q : FinitePlacesAbove L p.1),
      (χF j p).comp (b p q) = (χF j₀ p).comp (b p q)) :
    Unramified.SpectralSystem.SameResidueDegreePowers L (Pr j.1).spectralSystem
      (Pr j₀.1).spectralSystem := by
  have hsatF (i : SF) : ∀ᶠ p : Vf in Filter.cofinite,
      ∃ (hp : p ∉ s) (hs : p ∉ (Pr i.1).spectralSystem.exceptional),
        Langlands.BaseChange.IsSatakeCharacter (CompletionPadic.padicField p) r
          ((Pr i.1).spectralSystem.eigenvalues p hs) (χF i ⟨p, hp⟩) := by
    filter_upwards [s.eventually_cofinite_notMem,
      (Pr i.1).spectralSystem.exceptional.eventually_cofinite_notMem] with p hps hpe
    exact ⟨hps, hpe, hsat i.1 p hpe _ (i.2 p hps) (hχF i ⟨p, hps⟩)⟩
  exact sameResidueDegreePowers_of_comp_eq s (Pr j.1) (Pr j₀.1) b hb (χF j) (χF j₀)
    (hsatF j) (hsatF j₀) hfib

end LowerFibre

end Langlands.TraceFormula
