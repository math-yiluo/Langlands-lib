import Langlands.Stabilization.TwistedElliptic.SplitCentre
import Langlands.Global.AdelicLogSection
import Langlands.Global.AdelicSplitComponentIndependence
import Langlands.Global.AdelicRestrictionSplitCentreCanonical
import Langlands.GroupScheme.Rational.CharacterRestrictionProof
import Langlands.GroupScheme.SplitComponent.AffineTargetBridge
import Langlands.GroupScheme.Absolute.ParabolicTransport
import Mathlib.RingTheory.Flat.Equalizer
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.LinearAlgebra.TensorProduct.Pi
import Langlands.Stabilization.TwistedElliptic.StableCentralizer
import Langlands.GroupScheme.CorepresentedComultiplication
import Langlands.GroupScheme.Rational.MaximalSplitTorusSubgroup
import Langlands.GroupScheme.Dynamic.ParabolicLieCriterion
import Langlands.GroupScheme.Dynamic.RepresentedStructure
import Langlands.GroupScheme.ClosedSubgroupMonomorphism
import Langlands.Global.AdelicIwasawaHeight

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Global Global.AdelicGroupPoints

universe u

variable {F : Type u} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}

/-- The positive split centre is the positive image of any split component. -/
theorem positiveCentre_eq_imageSubgroup [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
    {T : CommGroupScheme (Spec (CommRingCat.of F))} {i : T.toGrp ⟶ G}
    (hi : IsSplitComponent i) :
    positiveCentre G = PositiveRealTorus.imageSubgroup F T G i := by
  apply le_antisymm
  · refine iSup_le fun T' => iSup_le fun j => iSup_le fun hj => ?_
    obtain ⟨f, hf⟩ := hi.exists_comp_eq (finiteType_coordinateAlgebra G) hj
    exact PositiveRealTorus.imageSubgroup_le_of_factor F G (Additive.ofMul f) hf
  · exact le_iSup_of_le T (le_iSup_of_le i (le_iSup_of_le hi.1 le_rfl))

/-- For a split component with injective finite-index character restriction, the character
logarithm is a bijection from the positive image onto the real character dual. -/
theorem bijective_characterLog_imageSubgroup
    {T : CommGroupScheme (Spec (CommRingCat.of F))} (i : T.toGrp ⟶ G)
    (hinj : Function.Injective (characterRestrict i))
    [(characterRestrict i).range.FiniteIndex] (hT : IsSplitTorus T.toGrp) :
    Function.Bijective
      (fun a : PositiveRealTorus.imageSubgroup F T G i => characterLog F G a.val) := by
  obtain ⟨I, hI, ⟨e⟩⟩ := hT
  have : Fintype I := Fintype.ofFinite I
  constructor
  · rintro ⟨_, a, ha, rfl⟩ ⟨_, b, hb, rfl⟩ h
    have h' := congrArg Multiplicative.ofAdd h
    change characterLogHom F G
        (PositiveRealTorus.positivePointMap F G T i ⟨a, ha⟩) =
      characterLogHom F G
        (PositiveRealTorus.positivePointMap F G T i ⟨b, hb⟩) at h'
    rw [PositiveRealTorus.characterLogHom_positivePointMap F G T i hinj I e,
      PositiveRealTorus.characterLogHom_positivePointMap F G T i hinj I e] at h'
    have := (PositiveRealTorus.positiveAmbientLogEquiv F G T i hinj I e).injective h'
    simp only [Subtype.mk.injEq] at this
    subst this
    rfl
  · intro ℓ
    refine ⟨⟨PositiveRealTorus.logSection F G T i hinj I e (Multiplicative.ofAdd ℓ), ?_⟩, ?_⟩
    · rw [← PositiveRealTorus.logSection_range F G T i hinj I e]
      exact ⟨_, rfl⟩
    · exact congrArg Multiplicative.toAdd
        (PositiveRealTorus.characterLogHom_logSection F G T i hinj I e (Multiplicative.ofAdd ℓ))

omit [NumberField F] in
/-- Injective finite-index restriction to a split torus makes the real character dual
finite dimensional. -/
theorem finiteDimensional_realCharacterDual
    {T : CommGroupScheme (Spec (CommRingCat.of F))} (i : T.toGrp ⟶ G)
    (hinj : Function.Injective (characterRestrict i))
    [(characterRestrict i).range.FiniteIndex] (hT : IsSplitTorus T.toGrp) :
    FiniteDimensional ℝ (RealCharacterDual F G) := by
  obtain ⟨I, hI, ⟨e⟩⟩ := hT
  have : Fintype I := Fintype.ofFinite I
  exact LinearEquiv.finiteDimensional
    ((PositiveRealTorus.dualCoordinatesEquiv F T I e).symm ≪≫ₗ
      (realCharacterDualRestrictionEquiv F G T.toGrp i hinj).toLinearEquiv)

/-- The first two clauses: finite dimensionality and bijectivity of the logarithm on the
positive split centre. -/
theorem finiteDimensional_and_bijective (hG : IsConnectedReductive G) :
    FiniteDimensional ℝ (RealCharacterDual F G) ∧
      Function.Bijective (fun a : positiveCentre G => characterLog F G a.val) := by
  have : IsAffineHom G.X.hom := hG.isAffineHom
  have : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  have : Smooth G.X.hom := hG.smooth
  obtain ⟨T, i, hi⟩ := exists_isSplitComponent G
  obtain ⟨hinj, hfin⟩ := characterRestriction F G hG T i hi
  refine ⟨finiteDimensional_realCharacterDual i hinj hi.1.1.1, ?_⟩
  rw [positiveCentre_eq_imageSubgroup hi]
  exact bijective_characterLog_imageSubgroup i hinj hi.1.1.1

section Automorphism

/-- A homomorphism carries the positive image of `i` into the positive image of `i ≫ f`. -/
theorem map_mem_imageSubgroup {T : CommGroupScheme (Spec (CommRingCat.of F))}
    {G' : GroupScheme (Spec (CommRingCat.of F))} (i : T.toGrp ⟶ G) (f : G ⟶ G')
    {x : AdelicGroupPoints F G} (hx : x ∈ PositiveRealTorus.imageSubgroup F T G i) :
    AdelicGroupPoints.map F G G' f x ∈ PositiveRealTorus.imageSubgroup F T G' (i ≫ f) := by
  obtain ⟨a, ha, rfl⟩ := hx
  exact ⟨a, ha, (AdelicGroupPoints.map_comp_apply_of_hom (p := f) i a).symm⟩

omit [NumberField F] in
/-- Composing a central split torus with an automorphism gives a central split torus. -/
theorem isCentralSplitTorus_comp_iso {T : CommGroupScheme (Spec (CommRingCat.of F))}
    {i : T.toGrp ⟶ G} (hi : IsCentralSplitTorus i) (θ : G ≅ G) :
    IsCentralSplitTorus (i ≫ θ.hom) :=
  ⟨hi.1.comp (IsClosedSubgroup.of_iso θ), hi.2.comp_iso θ⟩

/-- An automorphism preserves the positive split centre. -/
theorem map_mem_positiveCentre [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
    {T : CommGroupScheme (Spec (CommRingCat.of F))} {i : T.toGrp ⟶ G}
    (hi : IsSplitComponent i) (θ : G ≅ G) {x : AdelicGroupPoints F G}
    (hx : x ∈ positiveCentre G) : AdelicGroupPoints.map F G G θ.hom x ∈ positiveCentre G := by
  rw [positiveCentre_eq_imageSubgroup hi] at hx
  have hle : PositiveRealTorus.imageSubgroup F T G (i ≫ θ.hom) ≤ positiveCentre G :=
    le_iSup_of_le T (le_iSup_of_le (i ≫ θ.hom)
      (le_iSup_of_le (isCentralSplitTorus_comp_iso hi.1 θ) le_rfl))
  exact hle (map_mem_imageSubgroup i θ.hom hx)

/-- The third clause: the logarithm maps the twisted positive centre onto the fixed space. -/
theorem range_characterLog_positiveTwistedCentre (hG : IsConnectedReductive G) (θ : G ≅ G) :
    Set.range (fun a : positiveTwistedCentre θ => characterLog F G a.val) =
      (fixedSpace θ : Set (RealCharacterDual F G)) := by
  have : IsAffineHom G.X.hom := hG.isAffineHom
  have : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  have : Smooth G.X.hom := hG.smooth
  obtain ⟨T, i, hi⟩ := exists_isSplitComponent G
  have hbij := (finiteDimensional_and_bijective (F := F) hG).2
  apply Set.Subset.antisymm
  · rintro _ ⟨a, rfl⟩
    exact log_mem_fixedSpace θ a
  · intro v hv
    obtain ⟨⟨x, hx⟩, hxv⟩ := hbij.2 v
    have hxv' : characterLog F G x = v := hxv
    have hθx : AdelicGroupPoints.map F G G θ.hom x ∈ positiveCentre G :=
      map_mem_positiveCentre hi θ hx
    have hv' : realCharacterDualMap F G G θ.hom v = v := by
      have h := LinearMap.mem_ker.mp hv
      rw [splitDifference, LinearMap.sub_apply, LinearMap.id_apply] at h
      exact sub_eq_zero.mp h
    have hfix : AdelicGroupPoints.map F G G θ.hom x = x := by
      have h := @hbij.1 ⟨_, hθx⟩ ⟨x, hx⟩ (by
        change characterLog F G (AdelicGroupPoints.map F G G θ.hom x) = characterLog F G x
        rw [characterLog_map, hxv', hv'])
      exact congrArg Subtype.val h
    exact ⟨⟨x, hx, hfix⟩, hxv'⟩

end Automorphism

section TwistedTorus

omit [NumberField F] in
theorem twistedCenter_le_center (θ : G ≅ G) : twistedCenter θ ≤ center G :=
  fun _ _ hx => hx.1

omit [NumberField F] in
theorem twistedCenter_le_endomorphismFixedSubgroup (θ : G ≅ G) :
    twistedCenter θ ≤ endomorphismFixedSubgroup θ.hom :=
  fun _ _ hx => hx.2

omit [NumberField F] in
/-- The twisted centre has a closed representative: the intersection of closed representatives
of the centre and of the fixed points of `θ`. -/
theorem twistedCenter_isClosedRepresentable (hG : IsConnectedReductive G) (θ : G ≅ G) :
    (twistedCenter θ).IsClosedRepresentable := by
  have : IsAffineHom G.X.hom := hG.isAffineHom
  let C := SubgroupFunctor.ClosedRepresentative.ofIsClosedRepresentable
    (endomorphismFixedSubgroup_isClosedRepresentable θ.hom)
  let Z := Centralizer.ambientCenter hG
  refine ⟨subgroupIntersection Z.hom C.hom, subgroupIntersectionHom Z.hom C.hom, ?_,
    isClosedSubgroup_subgroupIntersectionHom Z.closed C.closed⟩
  have h := isRepresentedBy_subgroupIntersectionHom Z.closed C.closed
  rw [Z.represents.2, C.represents.2] at h
  exact h

omit [NumberField F] in
/-- Every homomorphism into a subgroup scheme whose points are central in `G` is central. -/
theorem isCentral_of_range_le_center {H D : GroupScheme (Spec (CommRingCat.of F))}
    {h : H ⟶ G} [Mono h.hom.hom] (hc : SubgroupFunctor.range h ≤ center G) (ψ : D ⟶ H) :
    IsCentral ψ := by
  intro U x U' a y
  have hz : (a ≫ x ≫ ψ.hom.hom) ≫ h.hom.hom ∈ (center G).carrier U' :=
    hc U' (SubgroupFunctor.mem_range.2 ⟨_, rfl⟩)
  apply Mono.right_cancellation (f := h.hom.hom)
  rw [MonObj.mul_comp, MonObj.mul_comp]
  exact (commute_of_mem_center hz _).eq

omit [NumberField F] in
/-- There is a closed split subtorus inside the twisted centre through which every
homomorphism from a split torus into the twisted centre factors: a split component of a
closed representative of the twisted centre. -/
theorem exists_twistedCentre_torus (hG : IsConnectedReductive G) (θ : G ≅ G) :
    ∃ (A : CommGroupScheme (Spec (CommRingCat.of F))) (a : A.toGrp ⟶ G),
      IsSplitSubtorus a ∧ SubgroupFunctor.range a ≤ twistedCenter θ ∧
      ∀ (D : GroupScheme (Spec (CommRingCat.of F))) (φ : D ⟶ G), IsSplitTorus D →
        SubgroupFunctor.range φ ≤ twistedCenter θ → ∃ f : D ⟶ A.toGrp, f ≫ a = φ := by
  have : IsAffineHom G.X.hom := hG.isAffineHom
  have : Smooth G.X.hom := hG.smooth
  obtain ⟨H, h, hrep, hclosed⟩ := twistedCenter_isClosedRepresentable hG θ
  have : IsAffineHom H.X.hom := hclosed.isAffineHom
  have : IsAffine H.X.left := isAffine_of_isAffineHom H.X.hom
  have : LocallyOfFiniteType H.X.hom := hclosed.locallyOfFiniteType
  have : Mono h.hom.hom := hrep.1
  obtain ⟨A, a₀, ha₀⟩ := exists_isSplitComponent H
  refine ⟨A, a₀ ≫ h, ha₀.1.1.comp hclosed,
    (SubgroupFunctor.range_comp_le a₀ h).trans hrep.2.le, ?_⟩
  intro D φ hD hφ
  have hψ := hrep.liftOfLE_comp φ hφ
  have hc : SubgroupFunctor.range h ≤ center G :=
    hrep.2.le.trans (twistedCenter_le_center θ)
  obtain ⟨f, hf⟩ := ha₀.exists_comp_eq_of_isCentral (finiteType_coordinateAlgebra H)
    (hrep.liftOfLE φ hφ) hD (isCentral_of_range_le_center hc _)
  exact ⟨f, by rw [← hψ, ← hf, Category.assoc]⟩

omit [NumberField F] in
/-- The fourth clause: a twisted split component exists. -/
theorem exists_isTwistedSplitComponent (hG : IsConnectedReductive G) (θ : G ≅ G) :
    ∃ (A : CommGroupScheme (Spec (CommRingCat.of F))) (a : A.toGrp ⟶ G),
      IsTwistedSplitComponent θ a := by
  obtain ⟨A, a, ha, hle, hfac⟩ := exists_twistedCentre_torus hG θ
  refine ⟨A, a, ha, hle, fun B b hb hble => ?_⟩
  obtain ⟨f, hf⟩ := hfac B.toGrp b hb.1 hble
  exact SubgroupFunctor.range_le_of_factor f hf

variable {θ : G ≅ G} {A : CommGroupScheme (Spec (CommRingCat.of F))} {a : A.toGrp ⟶ G}

omit [NumberField F] in
/-- Every homomorphism from a split torus into the twisted centre factors through any twisted
split component. -/
theorem IsTwistedSplitComponent.exists_comp_eq (hG : IsConnectedReductive G)
    (ha : IsTwistedSplitComponent θ a) {D : GroupScheme (Spec (CommRingCat.of F))} (φ : D ⟶ G)
    (hD : IsSplitTorus D) (hφ : SubgroupFunctor.range φ ≤ twistedCenter θ) :
    ∃ f : D ⟶ A.toGrp, f ≫ a = φ := by
  obtain ⟨A', a', ha', hle', hfac'⟩ := exists_twistedCentre_torus hG θ
  obtain ⟨f, hf⟩ := hfac' D φ hD hφ
  have hrep : (SubgroupFunctor.range a).IsRepresentedBy a := ⟨ha.1.2.mono_overHom, rfl⟩
  have h2 : SubgroupFunctor.range φ ≤ SubgroupFunctor.range a := by
    rw [← hf]
    exact (SubgroupFunctor.range_comp_le f a').trans (ha.2.2 A' a' ha' hle')
  exact ⟨hrep.liftOfLE φ h2, hrep.liftOfLE_comp φ h2⟩

omit [NumberField F] in
/-- A twisted split component is a central split torus. -/
theorem IsTwistedSplitComponent.isCentralSplitTorus (ha : IsTwistedSplitComponent θ a) :
    IsCentralSplitTorus a :=
  ⟨ha.1, fun U x => (twistedCenter_le_center θ) U
    (ha.2.1 U (SubgroupFunctor.mem_range.2 ⟨x, rfl⟩))⟩

omit [NumberField F] in
/-- A twisted split component is fixed by `θ`. -/
theorem IsTwistedSplitComponent.comp_hom_eq (ha : IsTwistedSplitComponent θ a) :
    a ≫ θ.hom = a :=
  (range_le_endomorphismFixedSubgroup_iff θ.hom a).mp
    (ha.2.1.trans (twistedCenter_le_endomorphismFixedSubgroup θ))

/-- The positive image of a twisted split component lies in the twisted positive centre. -/
theorem IsTwistedSplitComponent.imageSubgroup_le (ha : IsTwistedSplitComponent θ a) :
    PositiveRealTorus.imageSubgroup F A G a ≤ positiveTwistedCentre θ := by
  intro x hx
  have hle : PositiveRealTorus.imageSubgroup F A G a ≤ positiveCentre G :=
    le_iSup_of_le A (le_iSup_of_le a (le_iSup_of_le ha.isCentralSplitTorus le_rfl))
  refine ⟨hle hx, ?_⟩
  obtain ⟨b, hb, rfl⟩ := hx
  change AdelicGroupPoints.map F G G θ.hom (AdelicGroupPoints.map F A.toGrp G a b) =
    AdelicGroupPoints.map F A.toGrp G a b
  rw [← AdelicGroupPoints.map_comp_apply_of_hom, ha.comp_hom_eq]

end TwistedTorus

section Lattice

open TensorProduct

/-- Real vectors fixed by an operator that preserves an integral structure lie in the real span
of the fixed integral vectors. The integral structure on `V` is given by coordinates
`D : V ≃ (I → ℝ)` and integral points `κ n` with coordinates `n`; the proof uses flatness of `ℝ`
over `ℤ`, so that the kernel of `ψ - 1` commutes with extension of scalars. -/
theorem mem_span_fixed_of_integral {I : Type*} [Fintype I] {V : Type*} [AddCommGroup V]
    [Module ℝ V] (D : V ≃ₗ[ℝ] (I → ℝ)) (κ : (I → ℤ) → V)
    (hκ : ∀ n, D (κ n) = fun j => (n j : ℝ))
    (ψ : (I → ℤ) →ₗ[ℤ] (I → ℤ)) (P : V →ₗ[ℝ] V) (hP : ∀ n, P (κ n) = κ (ψ n))
    {w : V} (hw : P w = w) : w ∈ Submodule.span ℝ (κ '' {n | ψ n = n}) := by
  classical
  have hκ' : ∀ n, κ n = D.symm (fun j => (n j : ℝ)) := fun n => by
    rw [← hκ n, LinearEquiv.symm_apply_apply]
  let K : ℝ ⊗[ℤ] (I → ℤ) ≃ₗ[ℝ] V := (TensorProduct.piScalarRight ℤ ℝ ℝ I).trans D.symm
  have hK : ∀ (r : ℝ) (n : I → ℤ), K (r ⊗ₜ n) = r • κ n := by
    intro r n
    apply D.injective
    rw [map_smul, hκ]
    change D (D.symm (TensorProduct.piScalarRight ℤ ℝ ℝ I (r ⊗ₜ n))) = _
    rw [LinearEquiv.apply_symm_apply, TensorProduct.piScalarRight_apply,
      TensorProduct.piScalarRightHom_tmul]
    funext j
    simp [zsmul_eq_mul, mul_comm]
  let f : (I → ℤ) →ₗ[ℤ] (I → ℤ) := ψ - LinearMap.id
  have hcomm : ∀ x : ℝ ⊗[ℤ] (I → ℤ),
      K (AlgebraTensorModule.lTensor ℝ ℝ f x) = P (K x) - K x := by
    intro x
    induction x using TensorProduct.inductionOn with
    | tmul r n =>
      rw [AlgebraTensorModule.lTensor_tmul, hK, hK]
      have h1 : κ (f n) = κ (ψ n) - κ n := by
        rw [hκ', hκ', hκ', ← map_sub]
        congr 1
        funext j
        simp [f]
      rw [h1, map_smul, hP, smul_sub]
    | add x y hx hy =>
      simp only [map_add, hx, hy]
      abel
  have hx : AlgebraTensorModule.lTensor ℝ ℝ f (K.symm w) = 0 := by
    apply K.injective
    rw [hcomm, LinearEquiv.apply_symm_apply, map_zero, hw, sub_self]
  have hmem : K.symm w ∈
      LinearMap.range (AlgebraTensorModule.lTensor ℝ ℝ (LinearMap.ker f).subtype) := by
    rw [← Module.Flat.ker_lTensor_eq]
    exact hx
  obtain ⟨y, hy⟩ := hmem
  have hwy : w = K (AlgebraTensorModule.lTensor ℝ ℝ (LinearMap.ker f).subtype y) := by
    rw [hy, LinearEquiv.apply_symm_apply]
  rw [hwy]
  clear hwy hy
  induction y using TensorProduct.inductionOn with
  | tmul r k =>
    rw [AlgebraTensorModule.lTensor_tmul, hK]
    apply Submodule.smul_mem
    apply Submodule.subset_span
    refine ⟨k.1, ?_, rfl⟩
    have hk : ψ k.1 - k.1 = 0 := k.2
    exact sub_eq_zero.mp hk
  | add x y hx hy =>
    rw [map_add, map_add]
    exact Submodule.add_mem _ hx hy

end Lattice

section FixedSpace

/-- The real functional on the characters of `𝔾_m` recording the exponent of a power map. -/
def gmExponent : RealCharacterDual F (Gm (Spec (CommRingCat.of F))).toGrp :=
  (Int.castAddHom ℝ).comp (gmEndEquiv F).toAddMonoidHom

variable {θ : G ≅ G} {A : CommGroupScheme (Spec (CommRingCat.of F))} {a : A.toGrp ⟶ G}

omit [NumberField F] in
/-- The fixed space of `θ` lies in the image of the real dual of a twisted split component.
A fixed vector is pulled back to a split component `T` of the centre, where it is fixed by the
endomorphism `φ` of `T` induced by `θ`; it is then a real combination of `φ`-fixed cocharacters,
each of which lands in the twisted centre and hence factors through the twisted split
component. -/
theorem fixedSpace_le_range (hG : IsConnectedReductive G) (ha : IsTwistedSplitComponent θ a) :
    fixedSpace θ ≤ LinearMap.range (realCharacterDualMap F A.toGrp G a) := by
  classical
  have : IsAffineHom G.X.hom := hG.isAffineHom
  have : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  have : Smooth G.X.hom := hG.smooth
  obtain ⟨T, i, hi⟩ := exists_isSplitComponent G
  obtain ⟨hinj, hfin⟩ := characterRestriction F G hG T i hi
  obtain ⟨φ, hφ⟩ := hi.exists_comp_eq (finiteType_coordinateAlgebra G)
    (isCentralSplitTorus_comp_iso hi.1 θ)
  obtain ⟨I, hI, ⟨e⟩⟩ := hi.1.1.1
  have : Fintype I := Fintype.ofFinite I
  intro v hv
  have hv' : realCharacterDualMap F G G θ.hom v = v := by
    have h := LinearMap.mem_ker.mp hv
    rw [splitDifference, LinearMap.sub_apply, LinearMap.id_apply] at h
    exact sub_eq_zero.mp h
  let R := realCharacterDualRestrictionEquiv F G T.toGrp i hinj
  let w := R.symm v
  have hRw : realCharacterDualMap F T.toGrp G i w = v := R.apply_symm_apply v
  have hφw : realCharacterDualMap F T.toGrp T.toGrp φ w = w := by
    apply R.injective
    change realCharacterDualMap F T.toGrp G i (realCharacterDualMap F T.toGrp T.toGrp φ w) =
      realCharacterDualMap F T.toGrp G i w
    rw [realCharacterDualMap_comp_apply, hφ, ← realCharacterDualMap_comp_apply, hRw, hv']
  let L := splitTorus.cocharacterLatticeEquiv F I
  let ν : (I → ℤ) → ((Gm (Spec (CommRingCat.of F))).toGrp ⟶ T.toGrp) := fun n =>
    CommGroupScheme.groupHom (L.symm n) ≫ e.inv
  let κ : (I → ℤ) → RealCharacterDual F T.toGrp := fun n =>
    realCharacterDualMap F _ T.toGrp (ν n) gmExponent
  let Φ : splitTorus.commGroupScheme (Spec (CommRingCat.of F)) I ⟶
      splitTorus.commGroupScheme (Spec (CommRingCat.of F)) I :=
    Additive.ofMul (e.inv ≫ φ ≫ e.hom)
  let ψ : (I → ℤ) →ₗ[ℤ] (I → ℤ) :=
    (L.toAddMonoidHom.comp
      ((Preadditive.rightComp _ Φ).comp L.symm.toAddMonoidHom)).toIntLinearMap
  have hνψ : ∀ n, ν (ψ n) = ν n ≫ φ := by
    intro n
    change CommGroupScheme.groupHom (L.symm (L (L.symm n ≫ Φ))) ≫ e.inv = _
    rw [AddEquiv.symm_apply_apply]
    change (CommGroupScheme.groupHom (L.symm n) ≫ e.inv ≫ φ ≫ e.hom) ≫ e.inv =
      (CommGroupScheme.groupHom (L.symm n) ≫ e.inv) ≫ φ
    simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]
  have hκ : ∀ n, PositiveRealTorus.dualCoordinatesEquiv F T I e (κ n) =
      fun j => (n j : ℝ) := by
    intro n
    funext j
    have h3 : (CommGroupScheme.groupHom (L.symm n) ≫ e.inv) ≫ e.hom ≫
        CommGroupScheme.groupHom (splitTorus.proj (Spec (CommRingCat.of F)) I j) =
        CommGroupScheme.groupHom (L.symm n ≫ splitTorus.proj (Spec (CommRingCat.of F)) I j) := by
      rw [Category.assoc, e.inv_hom_id_assoc]
      rfl
    have h2 : (n j : ℝ) =
        ((gmEndEquiv F (L.symm n ≫ splitTorus.proj (Spec (CommRingCat.of F)) I j) : ℤ) : ℝ) := by
      conv_lhs => rw [← L.apply_symm_apply n]
      rfl
    rw [h2]
    exact congrArg (fun f => ((gmEndEquiv F (Additive.ofMul f) : ℤ) : ℝ)) h3
  have hP : ∀ n, realCharacterDualMap F T.toGrp T.toGrp φ (κ n) = κ (ψ n) := by
    intro n
    change _ = realCharacterDualMap F _ T.toGrp (ν (ψ n)) gmExponent
    rw [hνψ, realCharacterDualMap_comp_apply]
  have hspan := mem_span_fixed_of_integral (PositiveRealTorus.dualCoordinatesEquiv F T I e) κ hκ
    ψ (realCharacterDualMap F T.toGrp T.toGrp φ) hP hφw
  have hmap : Submodule.map (realCharacterDualMap F T.toGrp G i)
      (Submodule.span ℝ (κ '' {n | ψ n = n})) ≤
        LinearMap.range (realCharacterDualMap F A.toGrp G a) := by
    rw [Submodule.map_span_le]
    rintro _ ⟨n, hn, rfl⟩
    have hfix : ν n ≫ φ = ν n := by
      rw [← hνψ]
      exact congrArg ν hn
    have hθ : (ν n ≫ i) ≫ θ.hom = ν n ≫ i := by
      rw [Category.assoc, ← hφ, ← Category.assoc, hfix]
    have hle : SubgroupFunctor.range (ν n ≫ i) ≤ twistedCenter θ := by
      intro U y hy
      refine ⟨?_, (range_le_endomorphismFixedSubgroup_iff θ.hom (ν n ≫ i)).mpr hθ U hy⟩
      obtain ⟨x, rfl⟩ := SubgroupFunctor.mem_range.1 hy
      exact hi.1.2.comp (ν n) U x
    obtain ⟨g, hg⟩ := ha.exists_comp_eq hG (ν n ≫ i) isSplitTorus_gm hle
    refine ⟨realCharacterDualMap F _ A.toGrp g gmExponent, ?_⟩
    change _ = realCharacterDualMap F T.toGrp G i
      (realCharacterDualMap F _ T.toGrp (ν n) gmExponent)
    rw [realCharacterDualMap_comp_apply, realCharacterDualMap_comp_apply, hg]
  rw [← hRw]
  exact hmap (Submodule.mem_map_of_mem hspan)

/-- The twisted positive centre is the positive image of any twisted split component. -/
theorem positiveTwistedCentre_eq_imageSubgroup (hG : IsConnectedReductive G)
    (ha : IsTwistedSplitComponent θ a) :
    positiveTwistedCentre θ = PositiveRealTorus.imageSubgroup F A G a := by
  refine le_antisymm ?_ ha.imageSubgroup_le
  intro x hx
  obtain ⟨I, hI, ⟨e⟩⟩ := ha.1.1
  have : Fintype I := Fintype.ofFinite I
  have hbij := (finiteDimensional_and_bijective (F := F) hG).2
  obtain ⟨u, hu⟩ := fixedSpace_le_range hG ha (log_mem_fixedSpace θ ⟨x, hx⟩)
  let b := (PositiveRealTorus.positiveLogEquiv F A I e).symm (Multiplicative.ofAdd u)
  have hb : characterLog F A.toGrp b.val = u :=
    congrArg Multiplicative.toAdd
      ((PositiveRealTorus.positiveLogEquiv F A I e).apply_symm_apply (Multiplicative.ofAdd u))
  have hy : AdelicGroupPoints.map F A.toGrp G a b.val ∈
      PositiveRealTorus.imageSubgroup F A G a :=
    ⟨b.val, b.property, rfl⟩
  have hyc : AdelicGroupPoints.map F A.toGrp G a b.val ∈ positiveCentre G :=
    (ha.imageSubgroup_le hy).1
  have hxy : x = AdelicGroupPoints.map F A.toGrp G a b.val := by
    have h := @hbij.1 ⟨x, hx.1⟩ ⟨_, hyc⟩ (by
      change characterLog F G x = characterLog F G (AdelicGroupPoints.map F A.toGrp G a b.val)
      rw [characterLog_map, hb, hu])
    exact congrArg Subtype.val h
  rw [hxy]
  exact hy

end FixedSpace

/-- The positive split centre comparison: the character logarithm identifies the positive split
centre with the finite-dimensional real character dual and the twisted positive centre with the
fixed space of `θ`; a twisted split component exists; and the positive centres are the positive
images of any split, respectively twisted split, component. -/
theorem splitCentreStatement : SplitCentreStatement.{u} := by
  intro F _ _ G hG θ
  obtain ⟨hfin, hbij⟩ := finiteDimensional_and_bijective (F := F) hG
  refine ⟨hfin, hbij, range_characterLog_positiveTwistedCentre hG θ,
    exists_isTwistedSplitComponent hG θ, fun T i => ⟨fun hi => ?_,
      positiveTwistedCentre_eq_imageSubgroup hG⟩⟩
  have : IsAffineHom G.X.hom := hG.isAffineHom
  have : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  have : Smooth G.X.hom := hG.smooth
  exact positiveCentre_eq_imageSubgroup hi

end Langlands.Stabilization.TwistedElliptic
