import Langlands.TraceFormula.GeneralLinearSphericalCornerComparison
import Langlands.Automorphic.GeneralLinearCanonicalCuspidalSummandRealizationProof
import Langlands.Automorphic.CuspidalOperatorMultiplicityOneProof
import Langlands.Automorphic.Unramified.CuspidalSpectralAttachmentExistenceProof
import Langlands.Representation.Smooth.FixedVectors.LawsProof
import Langlands.Representation.Unramified.TwistedHeckeScalars
import Langlands.TraceFormula.CuspidalHeckeFamilyIsolation

/-!
# Strong multiplicity one for irreducible cuspidal summands of `L²([GL_{r+1}])`

Let `F` be a number field. Assume Jacquet–Shalika constituent recovery for finite families over
`F`, in the form `CuspidalEulerConstituentRecoveryAt.{0, 0} F`; the proof uses only its instance
for two one-element families. The theorem
`canonicalCuspidal_eq_of_cornerCharacter` shows: two irreducible closed invariant subspaces `P`
and `Q` of the cuspidal subspace of the canonical `L²([GL_{r+1}])` are equal as soon as, at
every finite place `p` outside a finite set, the Hecke algebra of `GL_{r+1}(O_p)` (for any Haar
measure on the local points) acts by one character on the `GL_{r+1}(O_p)`-fixed smooth vectors
lying in `P` or in `Q`.

The proof realizes `P` and `Q` by cuspidal operator realizations
(`generalLinearCanonicalCuspidalSummandRealization`), compares their Satake parameters through
the standard Hecke scalars, identifies the two cuspidal classes by constituent recovery and the
realizations by operator multiplicity one, and concludes from the uniqueness of the canonical
class of a cusp form. See `GeneralLinearCanonicalCuspidalStrongMultiplicityOne.md`.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField MeasureTheory Filter
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.TraceFormula

open Langlands.Global Langlands.GroupScheme Langlands.Global.AdelicGroupPoints
open Langlands.Automorphic Langlands.Automorphic.DiscreteHeckeIsolation
open RestrictionSplitCentre HeckeIsolation Langlands.Unramified

section Local

variable {F : Type} [Field F] [NumberField F] {r : ℕ} {p : Global.FinitePlace F}

local instance strongMultOneLocalTopology (n : ℕ) : TopologicalSpace (FiniteLocalGL F n p) :=
  (CompletionPadic.padicField p).canonicalGeneralLinearTopology n
local instance strongMultOneLocalTopologicalGroup (n : ℕ) :
    IsTopologicalGroup (FiniteLocalGL F n p) :=
  (CompletionPadic.padicField p).canonicalGeneralLinearTopologicalGroup n
local instance strongMultOneLocalMeasurable (n : ℕ) : MeasurableSpace (FiniteLocalGL F n p) :=
  borel _
local instance strongMultOneLocalBorel (n : ℕ) : BorelSpace (FiniteLocalGL F n p) := ⟨rfl⟩
local instance strongMultOneLocalHaar (r : ℕ) :
    (sphericalHaar (CompletionPadic.padicField p) r).IsHaarMeasure :=
  sphericalHaar_isHaar (CompletionPadic.padicField p) r

variable {W : Type} [AddCommGroup W] [Module ℂ W]
  {σ : Representation ℂ (FiniteLocalGL F (r + 1) p) W}

variable [CompactSpace (AdeleQuotient F)] {S : CuspidalOperatorRealization F r}

private local instance : AddCommGroup (RationalInvariantFunctions F (r + 1)) := Submodule.addCommGroup _
private local instance : AddCommGroup (ContinuousRationalFunctions F (r + 1)) := Submodule.addCommGroup _
private local instance : AddCommGroup (FiniteSmoothRationalFunctions F (r + 1)) :=
  Submodule.addCommGroup _
private local instance : AddCommGroup (AutomorphicForms F (r + 1)) := Submodule.addCommGroup _
private local instance : AddCommGroup (StableAutomorphicFunctions F (r + 1)) := Submodule.addCommGroup _
private local instance : AddCommGroup S.Space := Submodule.addCommGroup _
private local instance (L : LocalRealization F (r + 1) p) : AddCommGroup L.Space :=
  Submodule.addCommGroup _

set_option maxHeartbeats 1000000 in
/-- Let `A` be a spectral presentation of the cuspidal realization `S` and `p` a finite place
outside its chosen exceptional set `A.exceptional`, so that `A` supplies a spherical Hecke
spectrum of its local component at `p`. Let `j` be an injective intertwining map from the local representation of `S` at `p` into `σ`, with
image in a set `X`. If the standard spherical Hecke element `h_i` acts by the scalar `c` on the
spherical smooth vectors of `σ` lying in `X`, then the `i`-th standard Hecke scalar of the
Satake parameter of `A` at `p` is `c`. -/
theorem standardHeckeScalar_eq_of_intertwiner (A : CuspidalSpectralPresentation.{0, 0} S)
    (hp : p ∉ A.exceptional)
    (j : (S.realization.localRepresentation p).IntertwiningMap σ) (hj : Function.Injective j)
    (X : Set W) (hX : ∀ f : S.Space, j f ∈ X) (i : Fin (r + 2)) (c : ℂ)
    (hc : ∀ y : fixedVectors (smoothPart σ)
        (Correspondence.sphericalSubgroup (CompletionPadic.padicField p) r),
      y.1.1 ∈ X → smoothSphericalHeckeAction σ
        (standardHeckeElement (CompletionPadic.padicField p) r i) y = c • y) :
    standardHeckeScalar (CompletionPadic.padicField p) (r := r)
      (A.spectralSystem.eigenvalues p hp) i = c := by
  let L := A.localComponent p
  let e := S.realization.localSubspaceInclusion p L (A.localComponent_le_full p)
  have he := S.realization.localSubspaceInclusion_injective p L (A.localComponent_le_full p)
  let b := Langlands.smoothLift L.isSmooth_canonical (j.comp e)
  have hb : Function.Injective b := by
    intro v w hvw
    apply he
    apply hj
    exact congrArg Subtype.val hvw
  let J := Langlands.fixedVectorsMap b
    (sphericalOpenSubgroup (CompletionPadic.padicField p) r).toSubgroup
  have hJ := Langlands.fixedVectorsMap_injective b hb
    (sphericalOpenSubgroup (CompletionPadic.padicField p) r).toSubgroup
  have hA := A.hasSpectrum p hp
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hA.1
  let v : L.SphericalVectors := ⟨x, hx⟩
  have hv : v ≠ 0 := fun h => hx0 (congrArg Subtype.val h)
  have hv' : J v ≠ 0 := fun h => hv (hJ (h.trans J.map_zero.symm))
  let a := standardHeckeElement (CompletionPadic.padicField p) r i
  have hnat := Hecke.cornerAction_intertwiner (sphericalHaar (CompletionPadic.padicField p) r)
    L.representation L.isSmooth_canonical (sphericalOpenSubgroup (CompletionPadic.padicField p) r)
    (sphericalOpenSubgroup_isCompact (CompletionPadic.padicField p) r)
    (Langlands.isSmooth_smoothPart σ) b a v
  change J (L.standardHeckeOperator i v) = smoothSphericalHeckeAction σ a (J v) at hnat
  have hc' := hc (J v) (hX (e x))
  apply smul_left_injective ℂ hv'
  calc
    _ = J (standardHeckeScalar (CompletionPadic.padicField p)
          (A.spectralSystem.eigenvalues p hp) i • v) :=
      (J.map_smul _ v).symm
    _ = J (L.standardHeckeOperator i v) := congrArg J (hA.2 i v).symm
    _ = _ := hnat.trans hc'

end Local

section Global

local instance strongMultOneIsAffine (F : Type) [Field F] (d : ℕ) :
    IsAffine (GroupScheme.GeneralLinear.groupScheme (Fin d) (CommRingCat.of F)).X.left :=
  GroupScheme.GeneralLinear.isAffine_groupScheme (Fin d) (CommRingCat.of F)
local instance strongMultOneSmooth (F : Type) [Field F] (d : ℕ) :
    Smooth (GroupScheme.GeneralLinear.groupScheme (Fin d) (CommRingCat.of F)).X.hom :=
  GroupScheme.GeneralLinear.smoothStatement (Fin d) (CommRingCat.of F)

variable (F : Type) [Field F] [NumberField F] [CompactSpace (AdeleQuotient F)] (r : ℕ)

private local instance : AddCommGroup (RationalInvariantFunctions F (r + 1)) := Submodule.addCommGroup _
private local instance : AddCommGroup (ContinuousRationalFunctions F (r + 1)) := Submodule.addCommGroup _
private local instance : AddCommGroup (FiniteSmoothRationalFunctions F (r + 1)) :=
  Submodule.addCommGroup _
private local instance : AddCommGroup (AutomorphicForms F (r + 1)) := Submodule.addCommGroup _
private local instance : AddCommGroup (StableAutomorphicFunctions F (r + 1)) := Submodule.addCommGroup _
private local instance (R : OperatorRealization F (r + 1)) : AddCommGroup R.Space :=
  Submodule.addCommGroup _

/-- Every cuspidal operator realization has a spectral presentation. -/
theorem exists_cuspidalSpectralPresentation (R : CuspidalOperatorRealization F r) :
    Nonempty (CuspidalSpectralPresentation.{0, 0} R) := by
  obtain ⟨s, hs⟩ := Automorphic.Unramified.cuspidalSpectralAttachmentExistence.{0, 0} F r R
  obtain ⟨A, _⟩ := (CuspidalOperatorRealization.IsoClass.hasSpectralSystem_iff R s).mp hs
  exact ⟨A⟩

/-- The spectral system of a presentation of `S` is attached to the cuspidal class of `S`. -/
theorem hasSpectralSystem_of_presentation (S : CuspidalOperatorRealization F r)
    (A : CuspidalSpectralPresentation.{0, 0} S) :
    PositiveRankCuspidalClass.HasSpectralSystem.{0, 0}
      (PositiveRankCuspidalClass.ofFixedRank S.isoClass) A.spectralSystem :=
  ⟨S, A, rfl, rfl⟩

set_option maxHeartbeats 1600000 in
/-- **Strong multiplicity one for irreducible cuspidal summands of `L²([GL_{r+1}])`, from
constituent recovery.** Assume `CuspidalEulerConstituentRecoveryAt.{0, 0} F` (recovery for
finite families over `F`; only one-element families are used). Let `P` and `Q` be
irreducible closed invariant subspaces of the cuspidal subspace of the canonical `L²([GL_{r+1}])`,
`U p` the subgroup `GL_{r+1}(O_p)` as an open compact subgroup of the local points at each finite
place `p`, `μp p` Haar measures and `T` a finite set of finite places. Suppose that for every
`p ∉ T` some character `χ` of the Hecke algebra `Corner (μp p) (U p)` gives the action of every
element `h` on every `U p`-fixed smooth vector of the restriction to the local points at `p`
that lies in `P` or in `Q`. Then `P = Q`. -/
theorem canonicalCuspidal_eq_of_cornerCharacter
    (hRec : Automorphic.Unramified.CuspidalEulerConstituentRecoveryAt.{0, 0} F)
    (P Q : Submodule ℂ (Lp ℂ 2 (canonicalMeasure F
      (GroupScheme.GeneralLinear.groupScheme (Fin (r + 1)) (CommRingCat.of F)))))
    (hirrP : Langlands.Analysis.IsIrreducibleSubrepresentation
      (canonicalL2RightAction F
        (GroupScheme.GeneralLinear.groupScheme (Fin (r + 1)) (CommRingCat.of F))
        centralSplitTorusCharacter (isConnectedReductive_generalLinear F (Fin (r + 1)))) P)
    (hP : P ≤ canonicalFullAEL2CuspidalSubmodule F
      (GroupScheme.GeneralLinear.groupScheme (Fin (r + 1)) (CommRingCat.of F))
      centralSplitTorusCharacter parabolicDynamic
      (isConnectedReductive_generalLinear F (Fin (r + 1))))
    (hirrQ : Langlands.Analysis.IsIrreducibleSubrepresentation
      (canonicalL2RightAction F
        (GroupScheme.GeneralLinear.groupScheme (Fin (r + 1)) (CommRingCat.of F))
        centralSplitTorusCharacter (isConnectedReductive_generalLinear F (Fin (r + 1)))) Q)
    (hQ : Q ≤ canonicalFullAEL2CuspidalSubmodule F
      (GroupScheme.GeneralLinear.groupScheme (Fin (r + 1)) (CommRingCat.of F))
      centralSplitTorusCharacter parabolicDynamic
      (isConnectedReductive_generalLinear F (Fin (r + 1))))
    (U : ∀ v : Global.FinitePlace F, OpenSubgroup (PlaceGroupPoints F
      (GroupScheme.GeneralLinear.groupScheme (Fin (r + 1)) (CommRingCat.of F)) (.inr v)))
    (hU : ∀ v, IsCompact (U v : Set (PlaceGroupPoints F
      (GroupScheme.GeneralLinear.groupScheme (Fin (r + 1)) (CommRingCat.of F)) (.inr v))))
    (hUeq : ∀ v, (U v).toSubgroup = glIntegralSubgroup F (r + 1) v)
    (μp : ∀ v : Global.FinitePlace F, Measure (PlaceGroupPoints F
      (GroupScheme.GeneralLinear.groupScheme (Fin (r + 1)) (CommRingCat.of F)) (.inr v)))
    [∀ v, (μp v).IsHaarMeasure] (T : Finset (Global.FinitePlace F))
    (hT : ∀ p ∉ T, ∃ χ : Hecke.HeckeAlgebra.Corner (μp p) (U p) (hU p) →ₐ[ℂ] ℂ,
      ∀ (h : Hecke.HeckeAlgebra.Corner (μp p) (U p) (hU p))
        (x : fixedVectors (smoothPart ((canonicalL2RightAction F
          (GroupScheme.GeneralLinear.groupScheme (Fin (r + 1)) (CommRingCat.of F))
          centralSplitTorusCharacter (isConnectedReductive_generalLinear F (Fin (r + 1)))).comp
            (ofPlace F (GroupScheme.GeneralLinear.groupScheme (Fin (r + 1)) (CommRingCat.of F))
              (.inr p)))) (U p).toSubgroup),
        (x.1.1 ∈ P ∨ x.1.1 ∈ Q) →
          Hecke.cornerAction (μp p) _ (isSmooth_smoothPart _) (U p) (hU p) h x = χ h • x) :
    P = Q := by
  obtain ⟨R₁, j₁, hj₁, hclass₁, hclosure₁, hint₁⟩ :=
    generalLinearCanonicalCuspidalSummandRealization F r P hirrP hP
  obtain ⟨R₂, j₂, hj₂, hclass₂, hclosure₂, hint₂⟩ :=
    generalLinearCanonicalCuspidalSummandRealization F r Q hirrQ hQ
  obtain ⟨A⟩ := exists_cuspidalSpectralPresentation F r R₁
  obtain ⟨B⟩ := exists_cuspidalSpectralPresentation F r R₂
  have hEq : A.spectralSystem.SameEulerPolynomials B.spectralSystem := by
    filter_upwards [T.finite_toSet.eventually_cofinite_notMem] with p hp ha hb
    obtain ⟨χ, hχ⟩ := hT p hp
    let X : Set (Lp ℂ 2 (canonicalMeasure F
      (GroupScheme.GeneralLinear.groupScheme (Fin (r + 1)) (CommRingCat.of F)))) :=
      {v | v ∈ P ∨ v ∈ Q}
    let k₁ := j₁.intertwiningMap_of_isIntertwiningMap
      (R₁.realization.localRepresentation p) (canonicalL2LocalAction F r p) (hint₁ p)
    let k₂ := j₂.intertwiningMap_of_isIntertwiningMap
      (R₂.realization.localRepresentation p) (canonicalL2LocalAction F r p) (hint₂ p)
    have hk₁ (f : R₁.Space) : k₁ f ∈ X := by
      left
      rw [← hclosure₁]
      exact (LinearMap.range j₁).le_topologicalClosure ⟨f, rfl⟩
    have hk₂ (f : R₂.Space) : k₂ f ∈ X := by
      right
      rw [← hclosure₂]
      exact (LinearMap.range j₂).le_topologicalClosure ⟨f, rfl⟩
    change (A.spectralSystem.eigenvalues p ha).eulerPolynomial =
      (B.spectralSystem.eigenvalues p hb).eulerPolynomial
    apply congrArg Eigenvalues.eulerPolynomial
    apply eq_of_standardHeckeScalar_eq (CompletionPadic.padicField p)
    intro i
    obtain ⟨c, hc⟩ := exists_sphericalHecke_eigen_of_cornerCharacter F p r (U p) (hU p)
      (hUeq p) (μp p) X χ (fun h x hx => hχ h x hx)
      (standardHeckeElement (CompletionPadic.padicField p) r i)
    exact (standardHeckeScalar_eq_of_intertwiner A ha k₁ hj₁ X hk₁ i c hc).trans
      (standardHeckeScalar_eq_of_intertwiner B hb k₂ hj₂ X hk₂ i c hc).symm
  have hiso := eq_of_sameEulerPolynomials hRec (hasSpectralSystem_of_presentation F r R₁ A)
    (hasSpectralSystem_of_presentation F r R₂ B) hEq
  have hreal := cuspidalOperatorMultiplicityOne F r R₁ R₂
    ((PositiveRankCuspidalClass.ofFixedRank_isoClass_eq_iff R₁ R₂).mp hiso)
  have h12 : R₁ = R₂ := by
    cases R₁
    cases R₂
    cases hreal
    rfl
  subst h12
  have hj : j₁ = j₂ := LinearMap.ext fun f =>
    (canonicalL2Equiv F
      (GroupScheme.GeneralLinear.groupScheme (Fin (r + 1)) (CommRingCat.of F))).symm.injective
      (GroupSchemeFunctions.IsGeneralLinearFormClass.unique (hclass₁ f) (hclass₂ f))
  rw [← hclosure₁, ← hclosure₂, hj]

end Global

end Langlands.TraceFormula
