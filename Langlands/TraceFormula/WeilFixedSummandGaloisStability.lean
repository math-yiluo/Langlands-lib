import Langlands.TraceFormula.WeilGeneralLinearCuspidalSummandRealizationProof
import Langlands.TraceFormula.WeilCuspidalRealizationTwistInvariant
import Langlands.Automorphic.GeneralLinearSummandFormsIrreducibleProof
import Langlands.TraceFormula.GlobalizationLocalIdentification

/-! # Galois stability and unitarity for the realization of a Weil cuspidal summand

See `WeilFixedSummandGaloisStability.md`.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry NumberField MeasureTheory
open scoped CategoryTheory.MonObj
open Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.Global.PositiveRealTorus Langlands.GroupScheme
open Langlands.Automorphic Langlands.Automorphic.GroupSchemeFunctions
open Langlands.QuotientIntegration Langlands.Analysis

namespace Langlands.TraceFormula

open AdelicGroupAutomorphism WeilGeneralLinearCuspidalTransport
open AdelicGLTransport AdelicWeilRestriction
open Langlands.Automorphic.GroupSchemeFunctions.WeilCuspidalTransport

local instance weilFixedSummandIsAffine (K : Type u) [Field K] (n : ℕ) :
    IsAffine (GeneralLinear.groupScheme (Fin n) (CommRingCat.of K)).X.left :=
  GeneralLinear.isAffine_groupScheme (Fin n) (CommRingCat.of K)

local instance weilFixedSummandSmooth (K : Type u) [Field K] (n : ℕ) :
    Smooth (GeneralLinear.groupScheme (Fin n) (CommRingCat.of K)).X.hom :=
  GeneralLinear.smoothStatement (Fin n) (CommRingCat.of K)

local instance weilFixedSummandRationalAddCommGroup
    (F : Type u) [Field F] [NumberField F] (n : ℕ) :
    AddCommGroup (Automorphic.RationalInvariantFunctions F n) := Submodule.addCommGroup _
local instance weilFixedSummandContinuousAddCommGroup
    (F : Type u) [Field F] [NumberField F] (n : ℕ) :
    AddCommGroup (Automorphic.ContinuousRationalFunctions F n) := Submodule.addCommGroup _
local instance weilFixedSummandSmoothAddCommGroup
    (F : Type u) [Field F] [NumberField F] (n : ℕ) :
    AddCommGroup (Automorphic.FiniteSmoothRationalFunctions F n) := Submodule.addCommGroup _
local instance weilFixedSummandFormsAddCommGroup
    (F : Type u) [Field F] [NumberField F] (n : ℕ) :
    AddCommGroup (Automorphic.AutomorphicForms F n) := Submodule.addCommGroup _
local instance weilFixedSummandStableAddCommGroup
    (F : Type u) [Field F] [NumberField F] (n : ℕ) :
    AddCommGroup (Automorphic.StableAutomorphicFunctions F n) := Submodule.addCommGroup _
local instance weilFixedSummandRealizationAddCommGroup
    {F : Type u} [Field F] [NumberField F] {n : ℕ} (R : OperatorRealization F n) : AddCommGroup R.Space :=
  Submodule.addCommGroup _

local notation "GLᵣ(" K ", " r ")" =>
  GeneralLinear.groupScheme (Fin (r + 1)) (CommRingCat.of K)

local notation "Wᵣ(" K ", " L ", " r ")" => weilGroup K L GLᵣ(K, r)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
set_option backward.isDefEq.respectTransparency false in
/-- In matrix coordinates, the inverse adelic Galois twist is the entrywise automorphism
`σ⁻¹` of `GL_{r+1}(𝔸_L)`. -/
theorem weilMatrixPoint_adelicAut_symm
    (K : Type u) [Field K] [NumberField K] (L : Type u) [Field L] [NumberField L]
    [Algebra K L] [FiniteDimensional K L] (r : ℕ) (σ : L ≃ₐ[K] L)
    (g : AdelicGroupPoints K Wᵣ(K, L, r)) :
    matrixPoint K L r ((adelicAut K (unitGaloisAut K L GLᵣ(K, r) σ)).symm g) =
      adelicEquiv (r + 1) σ.toRingEquiv.symm (matrixPoint K L r g) := by
  let Θ := adelicAut K (unitGaloisAut K L GLᵣ(K, r) σ)
  have h := (generalLinearWeilAdelicTwist K L (r + 1)).2.1 σ (Θ.symm g)
  change matrixPoint K L r (Θ (Θ.symm g)) =
    adelicEquiv (r + 1) σ.toRingEquiv (matrixPoint K L r (Θ.symm g)) at h
  rw [Θ.apply_symm_apply] at h
  change matrixPoint K L r (Θ.symm g) = _
  rw [h, ← ContinuousMulEquiv.trans_apply, ← adelicEquiv_trans, RingEquiv.self_trans_symm,
    adelicEquiv_refl]
  rfl

section Unitary

variable (K : Type u) [Field K] [NumberField K] (L : Type u) [Field L] [NumberField L]
  [Algebra K L] [FiniteDimensional K L] [CompactSpace (AdeleQuotient L)] (r : ℕ)
  (hPD : ParabolicDynamicStatement.{u}) (hW : IsConnectedReductive Wᵣ(K, L, r))
  (T : CommGroupScheme (Spec (CommRingCat.of K))) (i : T.toGrp ⟶ Wᵣ(K, L, r))
  (hi : Function.Injective (characterRestrict i)) [(characterRestrict i).range.FiniteIndex]
  (I : Type u) [Fintype I]
  (e : T.toGrp ≅ splitTorus (Spec (CommRingCat.of K)) I) (hc : IsCentral i)
  [(Measure.haar : Measure (normOneSubgroup K Wᵣ(K, L, r))).IsMulRightInvariant]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2400000 in
set_option backward.isDefEq.respectTransparency false in
/-- A cuspidal realization over `L` whose forms have `L²` classes in the cuspidal spectrum of
`Res_{L/K} GL_{r+1}` has a unitary central character. -/
theorem weilCuspidalRealization_hasUnitaryCentralCharacter
    (R : CuspidalOperatorRealization L r)
    (Ψ : R.Space →ₗ[ℂ] fullAEL2CuspidalSubmodule K Wᵣ(K, L, r) hPD hW T i hi I e hc)
    (hForms : ∀ f, IsWeilFormClass K L r T i (Ψ f).val (R.realization.toContinuous f)) :
    ClassFieldTheory.Global.RelativeWeilGroup.HasUnitaryCentralCharacter R := by
  let W := Wᵣ(K, L, r)
  let affineW : IsAffine W.X.left := by
    let : IsAffineHom W.X.hom := hW.isAffineHom
    exact isAffine_of_isAffineHom W.X.hom
  let finiteW : LocallyOfFiniteType W.X.hom := by
    let : Smooth W.X.hom := hW.smooth
    infer_instance
  let G := GLᵣ(L, r)
  let hG := isConnectedReductive_generalLinear L (Fin (r + 1))
  let Z := Gm (Spec (CommRingCat.of L))
  let z := GeneralLinear.scalarTorus (Fin (r + 1)) (CommRingCat.of L)
  let hj := scalarCharacter_injective L r
  let hc' := scalar_isCentral L r
  let ez := splitTorus.gmIso (Spec (CommRingCat.of L))
  let w := weilIso K L r
  let hw := map_positiveImage K L r T i hi I e hc
  let hIndexL : (characterRestrict z).range.FiniteIndex := scalarCharacter_finiteIndex L r
  let hHaarL : (Measure.haar : Measure (normOneSubgroup L G)).IsMulRightInvariant :=
    normOneHaar_rightInvariant K L w
  let U := cuspidalEquiv K L w hw hi I e hc hj PUnit ez hc' hPD hW hG
  let Φ : R.Space →ₗ[ℂ] fullAEL2CuspidalSubmodule L G hPD hG Z z hj PUnit ez hc' :=
    U.symm.toLinearMap ∘ₗ Ψ
  have hΦ (f : R.Space) :
      IsGeneralLinearFormClass L r Z z (Φ f) (R.realization.toContinuous f) := by
    have h := hForms f
    have hU : (Ψ f).val = (U (Φ f)).val := by
      change (Ψ f).val = (U (U.symm (Ψ f))).val
      rw [U.apply_symm_apply]
    rw [hU, cuspidalEquiv_val] at h
    exact (isWeilFormClass_iff K L r T i hi I e hc hw
      (R.realization.toContinuous f) (Φ f).val).mp h
  exact GlobalizationIdentification.hasUnitaryCentralCharacter_of_formClass L r hPD Z z hj
    PUnit ez hc' R Φ hΦ

end Unitary

/-- Two cuspidal operator realizations with the same underlying realization are equal. -/
theorem cuspidalOperatorRealization_eq_of_realization_eq (L : Type u) [Field L] [NumberField L]
    [CompactSpace (AdeleQuotient L)] {r : ℕ} {X Y : CuspidalOperatorRealization L r}
    (h : X.realization = Y.realization) : X = Y := by
  cases X
  cases Y
  cases h
  rfl

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
/-- **The realization of a twist-fixed Weil cuspidal summand is Galois stable.** Let `P` be an
irreducible closed summand of the full almost-everywhere cuspidal space `S` of
`L²([Res_{L/K} GL_{r+1}])` that the twist `Θ` induced by `σ ∈ Gal(L/K)` carries into itself,
and let `R` be a cuspidal operator realization over `L` with a linear map `Ψ` to `S` sending
each vector to the `L²` class of the function it induces on `[Res_{L/K} GL_{r+1}]`, all lying
in `P`. Then the class of `R` is `σ`-stable. -/
def WeilFixedSummandGaloisStableStatement : Prop :=
  ∀ (K : Type u) [Field K] [NumberField K] (L : Type u) [Field L] [NumberField L]
    [Algebra K L] [FiniteDimensional K L] [CompactSpace (AdeleQuotient L)] (r : ℕ)
    (hPD : ParabolicDynamicStatement.{u}) (hW : IsConnectedReductive Wᵣ(K, L, r))
    (T : CommGroupScheme (Spec (CommRingCat.of K))) (i : T.toGrp ⟶ Wᵣ(K, L, r))
    (hi : Function.Injective (characterRestrict i)) [(characterRestrict i).range.FiniteIndex]
    (I : Type u) [Fintype I]
    (e : T.toGrp ≅ splitTorus (Spec (CommRingCat.of K)) I) (hc : IsCentral i)
    [(Measure.haar : Measure (normOneSubgroup K Wᵣ(K, L, r))).IsMulRightInvariant],
    let W := Wᵣ(K, L, r)
    let S := fullAEL2CuspidalSubmodule K W hPD hW T i hi I e hc
    let π := fullAEL2CuspidalBoundedRightAction K W hPD hW T i hi I e hc
    let Γ := positiveRationalSubgroup K W T i
    let mQ := positiveRationalQuotientHaarMeasure K W T i
    ∀ σ : L ≃ₐ[K] L,
      let Θ := adelicAut K (unitGaloisAut K L GLᵣ(K, r) σ)
      ∀ (hΘ : ∀ g, Θ g ∈ Γ ↔ g ∈ Γ)
        (hΘμ : MeasurePreserving (quotientAutomorphism Γ Θ hΘ).symm mQ mQ)
        (P : Submodule ℂ S), IsIrreducibleClosedSummand π P →
        (∀ x ∈ P, ∃ y ∈ P, (y : Lp ℂ 2 mQ) = twistOperator Γ Θ hΘ mQ hΘμ (x : Lp ℂ 2 mQ)) →
        ∀ (R : CuspidalOperatorRealization L r) (Ψ : R.Space →ₗ[ℂ] S),
          (∀ f, IsWeilFormClass K L r T i (Ψ f).val (R.realization.toContinuous f)) →
          (∀ f, Ψ f ∈ P) →
          R.isoClass.IsGaloisStable σ

set_option allowUnsafeReducibility true in
attribute [local irreducible] AffineWeil.groupScheme

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4800000 in
set_option backward.isDefEq.respectTransparency false in
/-- Proof of `WeilFixedSummandGaloisStableStatement`: after transport to `GL_{r+1}` over `L`,
both `R` and its Galois conjugate `R ∘ σ⁻¹` are contained in the forms attached to the
transported summand, so both equal them by algebraic irreducibility. -/
theorem weilFixedSummandGaloisStable : WeilFixedSummandGaloisStableStatement.{u} := by
  intro K _ _ L _ _ _ _ _ r hPD hW T i hi _ I _ e hc _ W S π Γ mQ σ Θ hΘ hΘμ P hP hTwist R Ψ
    hForms hRange
  let affineW : IsAffine W.X.left := by
    let : IsAffineHom W.X.hom := hW.isAffineHom
    exact isAffine_of_isAffineHom W.X.hom
  let finiteW : LocallyOfFiniteType W.X.hom := by
    let : Smooth W.X.hom := hW.smooth
    infer_instance
  let G := GLᵣ(L, r)
  let hG := isConnectedReductive_generalLinear L (Fin (r + 1))
  let Z := Gm (Spec (CommRingCat.of L))
  let z := GeneralLinear.scalarTorus (Fin (r + 1)) (CommRingCat.of L)
  let hj := scalarCharacter_injective L r
  let hc' := scalar_isCentral L r
  let ez := splitTorus.gmIso (Spec (CommRingCat.of L))
  let w := weilIso K L r
  let hw := map_positiveImage K L r T i hi I e hc
  let hIndexL : (characterRestrict z).range.FiniteIndex := scalarCharacter_finiteIndex L r
  let hHaarL : (Measure.haar : Measure (normOneSubgroup L G)).IsMulRightInvariant :=
    normOneHaar_rightInvariant K L w
  let SL := fullAEL2CuspidalSubmodule L G hPD hG Z z hj PUnit ez hc'
  let πL := fullAEL2CuspidalBoundedRightAction L G hPD hG Z z hj PUnit ez hc'
  let U := cuspidalEquiv K L w hw hi I e hc hj PUnit ez hc' hPD hW hG
  let a := ambientEquiv K L w
  have hE : ∀ g x, U.symm (π (a.symm g) x) = πL g (U.symm x) := by
    intro g x
    have h := cuspidalEquiv_rightAction K L w hw hi I e hc hj PUnit ez hc' hPD hW hG
      (a.symm g) (U.symm x)
    apply U.symm_apply_eq.mpr
    exact (congrArg (fun y => π (a.symm g) y) (U.apply_symm_apply x).symm).trans
      (h.symm.trans (congrArg (fun g' => U (πL g' (U.symm x))) (a.apply_symm_apply g)))
  let PL : Submodule ℂ SL := P.comap U.toLinearMap
  have hPL : IsIrreducibleClosedSummand πL PL :=
    IsIrreducibleClosedSummand.comap_symm_of_intertwining hP U.symm a.symm a.symm.surjective hE
  -- Weil form classes become `GL_{r+1}` form classes over `L`.
  have hClassL (F : Langlands.Automorphic.ContinuousRationalFunctions L (r + 1)) (y : S)
      (h : IsWeilFormClass K L r T i y.val F) :
      IsGeneralLinearFormClass L r Z z (U.symm y).val F := by
    have hU : y.val = (U (U.symm y)).val := by
      rw [U.apply_symm_apply]
    rw [hU, cuspidalEquiv_val] at h
    exact (isWeilFormClass_iff K L r T i hi I e hc hw F (U.symm y).val).mp h
  have hMemL (y : S) (hy : y ∈ P) : (U.symm y).val ∈ PL.map SL.subtype := by
    refine ⟨U.symm y, ?_, rfl⟩
    change U (U.symm y) ∈ P
    rwa [U.apply_symm_apply]
  let A := summandForms L r Z z (PL.map SL.subtype)
  have hIrr := generalLinearSummandFormsIrreducible L r hPD Z z hj PUnit ez hc' PL hPL
  -- Every cuspidal realization contained in the forms of the summand fills them.
  have hFill (X : CuspidalOperatorRealization L r) (hX : X.realization.toSubmodule ≤ A) :
      X.realization.toSubmodule = A := by
    rcases hIrr X.realization hX with h | h
    · exfalso
      obtain ⟨x, hx⟩ := exists_ne (0 : X.Space)
      have hm : (x : StableAutomorphicFunctions L (r + 1)) ∈ X.realization.toSubmodule := x.2
      have hbot : X.realization.toSubmodule = ⊥ := congrArg Subrepresentation.toSubmodule h
      rw [hbot] at hm
      exact hx (Subtype.ext hm)
    · exact h
  have hR : R.realization.toSubmodule ≤ A := by
    intro f hf
    exact (mem_summandForms L r Z z _ f).mpr
      ⟨R.isCuspidal_vector ⟨f, hf⟩, (U.symm (Ψ ⟨f, hf⟩)).val, hMemL _ (hRange _),
        hClassL _ _ (hForms ⟨f, hf⟩)⟩
  let ε := σ.toRingEquiv.symm
  let R' := R.arithmeticComap ε
  let q := quotientAutomorphism Γ Θ hΘ
  have hR' : R'.realization.toSubmodule ≤ A := by
    intro f' hf'
    obtain ⟨f, hf, rfl⟩ := Submodule.mem_map.mp hf'
    let g : R.Space := ⟨f, hf⟩
    let g' : R'.Space := R.realization.arithmeticComapEquiv ε g
    obtain ⟨y, hyP, hy⟩ := hTwist (Ψ g) (hRange g)
    have hWy : IsWeilFormClass K L r T i y.val (R'.realization.toContinuous g') := by
      obtain ⟨F₀, hF₀, hAe₀⟩ := hForms g
      refine ⟨F₀.comp ⟨q.symm, q.symm.continuous⟩, fun x => ?_, ?_⟩
      · have key₀ := hF₀ (Θ.symm x)
        change F₀ (LeftCosetSpace.mk Γ (Θ.symm x)) =
          Langlands.Automorphic.ContinuousRationalFunctions.evaluate L (r + 1)
            (R.realization.toContinuous g) (matrixPoint K L r (Θ.symm x)) at key₀
        change F₀ (LeftCosetSpace.mk Γ (Θ.symm x)) =
          Langlands.Automorphic.ContinuousRationalFunctions.evaluate L (r + 1)
            (R'.realization.toContinuous g') (matrixPoint K L r x)
        rw [key₀, weilMatrixPoint_adelicAut_symm]
        exact (R.realization.evaluate_arithmeticComapEquiv ε g (matrixPoint K L r x)).symm
      · change (y : Lp ℂ 2 mQ) =ᵐ[mQ] fun x => F₀ (q.symm x)
        rw [hy]
        have hAlong : (fun x => (Ψ g).val (q.symm x)) =ᵐ[mQ] fun x => F₀ (q.symm x) :=
          hΘμ.quasiMeasurePreserving.ae hAe₀
        exact (twistOperator_coeFn Γ Θ hΘ mQ hΘμ (Ψ g).val).trans hAlong
    exact (mem_summandForms L r Z z _ _).mpr
      ⟨R'.isCuspidal_vector g', (U.symm y).val, hMemL y hyP, hClassL _ y hWy⟩
  have hReal : R'.realization = R.realization :=
    Subrepresentation.toSubmodule_injective ((hFill R' hR').trans (hFill R hR).symm)
  have hRR : R' = R := cuspidalOperatorRealization_eq_of_realization_eq L hReal
  rw [CuspidalOperatorRealization.IsoClass.isGaloisStable_iff]
  change R'.isoClass = R.isoClass
  rw [hRR]

end Langlands.TraceFormula
