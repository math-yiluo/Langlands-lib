import Langlands.Stabilization.TwistedElliptic.TorusAdjoint

/-! # Compatible torus pairings over a common splitting field -/

noncomputable section

open CategoryTheory AlgebraicGeometry

namespace Langlands.Stabilization.TwistedElliptic.HasseCharacters.Splitting

open GroupScheme AlgebraicFundamentalGroup Elliptic Coefficient ProfiniteCohomology
open Singular (dualCentreMap dualCentreShaMap)
open ClassFieldTheory.Global NumberFieldHasseKernel
open TorusShaAssembly TorusShaBridge TorusShaFinite TorusShaPairing TorusShaPairingNatural
open TorusShaGaloisNatural TorusShaLattice KerOneFiniteLevel GlobalTateNakayama
open TorusHasseConnecting TorusShaDualityProof

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 150000
set_option maxRecDepth 5000

variable {F : Type} [Field F] [NumberField F]
  (K : IntermediateField F (AlgebraicClosure F)) [IsGalois F K]
  {T U : CommGroupScheme (Spec (CommRingCat.of F))}
  (hT : IsTorus T.toGrp)
  (sT : IsSplitTorus ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj T).toGrp)
  (hU : IsTorus U.toGrp)
  (sU : IsSplitTorus ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj U).toGrp)

local notation "hR" => hT.isConnectedReductive_of_fieldSplitting
local notation "hS" => hU.isConnectedReductive_of_fieldSplitting
local notation "aT" => chosenChoice F T.toGrp hR
local notation "aU" => chosenChoice F U.toGrp hS
local notation "X" => TorusPointsTensorGalois.latticeRepresentation F K T
local notation "Y" => TorusPointsTensorGalois.latticeRepresentation F K U
local notation "hreal" => realFundamentalClassStatement

/-- Extend cocharacters and pass to fundamental group coordinates. -/
def toFundamental (hT : IsTorus T.toGrp)
    (sT : IsSplitTorus ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj T).toGrp) :
    X ≃+ (chosenChoice F T.toGrp hT.isConnectedReductive_of_fieldSplitting).atChoice
      (AlgebraicClosure F) :=
  (latticeEquiv K T sT).trans (torusLatticeEquiv hT).toAddEquiv

theorem galois (σ : Gal(AlgebraicClosure F/F)) (x : X) :
    toFundamental K hT sT ((X).ρ (res K σ) x) =
      centreAction aT σ (toFundamental K hT sT x) := by
  apply (torusLatticeEquiv hT).symm.injective
  rw [torusLatticeEquiv_galois]
  change (torusLatticeEquiv hT).symm (torusLatticeEquiv hT
    (latticeEquiv K T sT ((X).ρ (res K σ) x))) =
    cocharacterLattice.galoisRepresentation F (AlgebraicClosure F) T σ
      ((torusLatticeEquiv hT).symm (torusLatticeEquiv hT (latticeEquiv K T sT x)))
  rw [LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply, latticeEquiv_galois]

include sT in
theorem ker_le : (res (F := F) K).ker ≤ (centreAction aT).ker := by
  intro σ hσ
  rw [MonoidHom.mem_ker] at hσ ⊢
  apply LinearMap.ext
  intro x
  obtain ⟨y, rfl⟩ := (toFundamental K hT sT).surjective x
  rw [← galois, hσ, map_one]
  rfl

omit [IsGalois F K] in
theorem natural (p : T ⟶ U) (x : X) :
    fundamentalGroupMap F (AlgebraicClosure F) T.toGrp U.toGrp hR hS
      (CommGroupScheme.groupHom p) (toFundamental K hT sT x) =
    toFundamental K hU sU ((TorusShaLattice.latticeMap T p K).hom x) := by
  change fundamentalGroupMap F (AlgebraicClosure F) T.toGrp U.toGrp hR hS
    (CommGroupScheme.groupHom p) (torusLatticeEquiv hT (latticeEquiv K T sT x)) =
    torusLatticeEquiv hU (latticeEquiv K U sU ((TorusShaLattice.latticeMap T p K).hom x))
  rw [torusLatticeEquiv_natural, latticeEquiv_latticeMap K T sT p sU]

variable [FiniteDimensional F K] [NumberField K]

/-- The finite splitting field construction of torus duality, expressed on
the dual centre of the torus itself. -/
def pairing (hT : IsTorus T.toGrp)
    (sT : IsSplitTorus ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj T).toGrp) :
    HasseCharacters hT.isConnectedReductive_of_fieldSplitting := by
  let : IsAffine T.toGrp.X.left := SplittingAssembly.isAffine_of_isTorus _ hT
  let : Smooth T.toGrp.X.hom := hT.smooth
  let : Module.Free (ULift.{0} ℤ) X := TorusPointsTensorGalois.latticeRepresentation_free F K T sT
  let : Module.Finite (ULift.{0} ℤ) X :=
    NumberFieldTorusCyclotomicSplittingReduction.latticeRepresentation_finite F K T sT
  let hρ := centreAction_open (chosenChoice F T.toGrp hT.isConnectedReductive_of_fieldSplitting)
  refine ⟨charEquiv numberFieldHasseKernelGalois hreal T hT K sT hρ
    (toFundamental K hT sT) (galois K hT sT) (ker_le K hT sT), ?_⟩
  refine DFunLike.ext _ _ fun c => ?_
  have hx : (galoisKernelEquiv T K sT hT 0).1 = galoisClass T.toGrp trivial :=
    (galoisKernelEquiv_zero K sT hT).trans (galoisClass_trivial T.toGrp).symm
  refine (charEquiv_apply numberFieldHasseKernelGalois hreal T hT K sT hρ
    (toFundamental K hT sT) (galois K hT sT) (ker_le K hT sT) trivial _ hx c).trans ?_
  rw [map_zero, AddChar.map_zero_eq_one]
  rfl

/-- A single choice at this level intertwines all morphisms between tori
split by the field. -/
theorem adjoint (p : T ⟶ U) :
    (pairing K hT sT).Adjoint (pairing K hU sU) (CommGroupScheme.groupHom p) := by
  let : IsAffine T.toGrp.X.left := SplittingAssembly.isAffine_of_isTorus _ hT
  let : Smooth T.toGrp.X.hom := hT.smooth
  let : IsAffine U.toGrp.X.left := SplittingAssembly.isAffine_of_isTorus _ hU
  let : Smooth U.toGrp.X.hom := hU.smooth
  let : Module.Free (ULift.{0} ℤ) X := TorusPointsTensorGalois.latticeRepresentation_free F K T sT
  let : Module.Finite (ULift.{0} ℤ) X :=
    NumberFieldTorusCyclotomicSplittingReduction.latticeRepresentation_finite F K T sT
  let : Module.Free (ULift.{0} ℤ) Y := TorusPointsTensorGalois.latticeRepresentation_free F K U sU
  let : Module.Finite (ULift.{0} ℤ) Y :=
    NumberFieldTorusCyclotomicSplittingReduction.latticeRepresentation_finite F K U sU
  let φ := TorusShaLattice.latticeMap T p K
  let f := dualCentreMap hR hS (CommGroupScheme.groupHom p)
  let eX := toFundamental K hT sT
  let eY := toFundamental K hU sU
  let ρ := centreAction aT
  let σ := centreAction aU
  have hf : ∀ χ m, asLin ρ (f.hom χ) m = asLin σ χ (eY (φ.hom (eX.symm m))) := by
    intro χ m
    obtain ⟨z, rfl⟩ := eX.surjective m
    rw [AddEquiv.symm_apply_apply]
    exact congrArg (asLin σ χ) (natural K hT sT hU sU p z)
  let hρ := centreAction_open aT
  let hσ := centreAction_open aU
  let := centreRep_smooth ρ hρ
  let := centreRep_smooth σ hσ
  intro a b
  obtain ⟨x, hx⟩ := exists_galoisKernelEquiv_eq numberFieldHasseKernelGalois T hT K sT a
  have hx' : (galoisKernelEquiv U K sU hU (TorusShaNatural.cokMap φ x)).1 =
      galoisClass U.toGrp (NumberFieldHasseKernel.map (CommGroupScheme.groupHom p) a) :=
    (galoisKernelEquiv_natural p K sT sU hT hU x).trans
      ((congrArg (h1Map (pointMap (CommGroupScheme.groupHom p) (AlgebraicClosure F))
        (pointMap_smul (CommGroupScheme.groupHom p))) hx).trans
        (galoisClass_map (CommGroupScheme.groupHom p) a).symm)
  let c := dualCentreShaMap hR hS (CommGroupScheme.groupHom p) b
  let kX := kerOneEquiv hρ (galois K hT sT) (ker_le K hT sT)
  let kY := kerOneEquiv hσ (galois K hU sU) (ker_le K hU sU)
  have hpull : pullSha φ (decomp K) (kY.symm b) = kX.symm c := by
    rw [AddEquiv.eq_symm_apply]
    apply Subtype.ext
    unfold kX kY
    rw [kerOneEquiv_natural φ hρ hσ (galois K hT sT) (galois K hU sU)
      (ker_le K hT sT) (ker_le K hU sU) f hf, AddEquiv.apply_symm_apply]
    rfl
  refine (charEquiv_apply numberFieldHasseKernelGalois hreal U hU K sU hσ eY
    (galois K hU sU) (ker_le K hU sU) _ _ hx' b).trans ?_
  refine Eq.trans ?_ (charEquiv_apply numberFieldHasseKernelGalois hreal T hT K sT hρ eX
    (galois K hT sT) (ker_le K hT sT) a x hx c).symm
  refine (congrArg (shaCharEquiv Y (decomp K) (kY.symm b))
    (cokernelHomologyEquiv_natural K hreal φ x)).trans ?_
  refine (shaCharEquiv_natural φ (decomp K) _ _).trans ?_
  exact congrArg (fun s => shaCharEquiv X (decomp K) s (cokernelHomologyEquiv K hreal X x)) hpull

end Langlands.Stabilization.TwistedElliptic.HasseCharacters.Splitting
