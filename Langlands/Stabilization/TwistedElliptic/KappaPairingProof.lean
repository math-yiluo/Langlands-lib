import Langlands.Stabilization.TwistedElliptic.KappaOrbitGeometryProof
import Langlands.Stabilization.TwistedElliptic.AdelicAbelianizationProof
import Langlands.Stabilization.TwistedElliptic.AdelicOrbitPairingProof
import Langlands.GroupScheme.Reductive.CommutingMultiplicationKernelProjection

/-! # Varying the resolution in an adelic orbit chart -/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open CategoryTheory.CartesianMonoidalCategory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Centralizer

universe u

namespace AdelicPair

variable {F : Type u} [Field F] {G I : GroupScheme (Spec (CommRingCat.of F))}
  [Smooth I.X.hom] [IsAffineHom I.X.hom] {i : I ⟶ G} {S : TorusResolution i}
  (P : AdelicPair S)

/-- In the order with the original group first, multiplication is still fppf. -/
theorem reversed_product : Flat (subgroupMultiplication P.j P.z).left ∧
    Surjective (subgroupMultiplication P.j P.z).left ∧
    LocallyOfFinitePresentation (subgroupMultiplication P.j P.z).left := by
  have he : subgroupMultiplication P.j P.z =
      (β_ G.X P.Z.X).hom ≫ subgroupMultiplication P.z P.j := by
    have hβ : (β_ G.X P.Z.X).hom = lift (snd G.X P.Z.X) (fst G.X P.Z.X) := by
      apply CartesianMonoidalCategory.hom_ext <;> simp
    rw [hβ, comp_subgroupMultiplication]
    exact (commute_of_mem_center (P.central _ ⟨snd G.X P.Z.X, rfl⟩)
      (fst G.X P.Z.X ≫ P.j.hom.hom)).symm.eq
  have := P.flat
  have := P.surjective
  have := P.presentation
  rw [he, Over.comp_left]
  exact ⟨inferInstance, inferInstance, inferInstance⟩

theorem commutes (U : Over (Spec (CommRingCat.of F))) (g : U ⟶ G.X) (w : U ⟶ P.Z.X) :
    Commute (g ≫ P.j.hom.hom) (w ≫ P.z.hom.hom) :=
  (commute_of_mem_center (P.central U ⟨w, rfl⟩) _).symm

/-- The quotient map presenting the given enlarged group. -/
def productMap : G ⊗ P.Z.toGrp ⟶ P.H :=
  commutingSubgroupMultiplicationHom P.j P.z P.commutes

/-- The first projection of the kernel embeds as the full overlap. -/
theorem kernel_fst : IsClosedSubgroup (kernelι P.productMap ≫ fst G P.Z.toGrp) ∧
    SubgroupFunctor.range (kernelι P.productMap ≫ fst G P.Z.toGrp) =
      center G ⊓ SubgroupFunctor.range i := by
  have hp := commutingMultiplicationKernelRightProjection_isPullback P.j P.z P.commutes
  constructor
  · have : IsClosedImmersion P.z.hom.hom.left := P.closedZ
    have : IsIso (ι[P.H.X]).left := (Over.forget _).map_isIso ι[P.H.X]
    change IsClosedImmersion ((kernelι P.productMap).hom.hom ≫ fst G.X P.Z.X).left
    exact MorphismProperty.of_isPullback
      (hp.flip.map (Over.forget (Spec (CommRingCat.of F))))
      (show IsClosedImmersion (P.z.hom.hom ≫ ι[P.H.X]).left by
        rw [Over.comp_left]
        infer_instance)
  · rw [← P.overlap]
    apply SubgroupFunctor.ext
    intro U
    apply Subgroup.ext
    intro g
    rw [SubgroupFunctor.mem_comap]
    constructor
    · intro h
      obtain ⟨x, rfl⟩ := SubgroupFunctor.mem_range.mp h
      let w := x ≫ (commutingMultiplicationKernelRightProjection P.j P.z P.commutes).hom.hom
      refine SubgroupFunctor.mem_range.mpr ⟨w⁻¹, ?_⟩
      rw [GrpObj.inv_comp]
      change (w ≫ P.z.hom.hom)⁻¹ =
        (x ≫ ((kernelι P.productMap).hom.hom ≫ fst G.X P.Z.X)) ≫ P.j.hom.hom
      unfold productMap at x ⊢
      rw [Category.assoc, hp.w]
      simp only [w, Hom.inv_def, Category.assoc]
      exact Category.assoc _ _ _
    · intro h
      obtain ⟨w, hw⟩ := SubgroupFunctor.mem_range.mp h
      have h' : g ≫ P.j.hom.hom = w⁻¹ ≫ P.z.hom.hom ≫ ι[P.H.X] := by
        rw [← Category.assoc, GrpObj.inv_comp, hw, ← Hom.inv_def, inv_inv]
      exact SubgroupFunctor.mem_range.mpr ⟨hp.lift g w⁻¹ h', hp.lift_fst _ _ _⟩

variable (hG : IsConnectedReductive G) (θ : G ≅ G)
    (hover : twistedCenter θ = center G ⊓ SubgroupFunctor.range i)

/-- Recover the central quotient presentation from an arbitrary enlargement. -/
def asQuotient (hover : twistedCenter θ = center G ⊓ SubgroupFunctor.range i) :
    CentralTorusQuotient hG θ where
  ZL := GroupScheme.kernel P.productMap
  zl := kernelι P.productMap ≫ fst G P.Z.toGrp
  closedι := P.kernel_fst.1
  rangeι := P.kernel_fst.2.trans hover.symm
  Z := P.Z
  torus := P.torus
  e := kernelι P.productMap ≫ snd G P.Z.toGrp
  closedE := commutingMultiplicationKernelRightProjection_isClosedSubgroup P.j P.z P.commutes P.closedJ
  H := P.H
  q := P.productMap
  smoothH := P.reductive.smooth
  affineH := P.reductive.isAffineHom
  quotient := by
    refine ⟨P.reversed_product.1, P.reversed_product.2.1, P.reversed_product.2.2, ?_⟩
    congr 1
    apply CartesianMonoidalCategory.hom_ext <;> simp

theorem asQuotient_j : (P.asQuotient hG θ hover).j = P.j := by
  apply Grp.hom_ext
  change (prodInl G P.Z.toGrp).hom.hom ≫ subgroupMultiplication P.j P.z = P.j.hom.hom
  simp only [subgroupMultiplication, MonObj.comp_mul,
    ZExtensionPushout.prodInl_hom_fst_assoc, ZExtensionPushout.prodInl_hom_snd_assoc,
    MonObj.one_comp, mul_one]

theorem asQuotient_z : (P.asQuotient hG θ hover).z = P.z := by
  apply Grp.hom_ext
  change (prodInr G P.Z.toGrp).hom.hom ≫ subgroupMultiplication P.j P.z = P.z.hom.hom
  simp only [subgroupMultiplication, MonObj.comp_mul,
    ZExtensionPushout.prodInr_hom_fst_assoc, ZExtensionPushout.prodInr_hom_snd_assoc,
    MonObj.one_comp, one_mul]

/-- Two closed subgroups containing the central torus agree if their
restrictions along the original group agree. -/
theorem range_eq_of_restrict {B : GroupScheme (Spec (CommRingCat.of F))} (b : B ⟶ P.H)
    (hb : IsClosedSubgroup b) (hz : SubgroupFunctor.range P.z ≤ SubgroupFunctor.range b)
    (hr : (SubgroupFunctor.range b).comap P.j = SubgroupFunctor.range i) :
    SubgroupFunctor.range b = SubgroupFunctor.range P.a := by
  have : Mono b.hom.hom := hb.mono_overHom
  have : Mono P.a.hom.hom := P.closedA.mono_overHom
  apply SubgroupFunctor.ext
  intro U
  apply Subgroup.ext
  intro y
  obtain ⟨V, u, hf, hs, hl, w, g, hw, he⟩ := P.local_product U y
  have aux (N : SubgroupFunctor P.H) (hloc : N.IsFppfLocal)
      (hZ : SubgroupFunctor.range P.z ≤ N) (hN : N.comap P.j = SubgroupFunctor.range i) :
      y ∈ N.carrier U ↔ g ∈ (SubgroupFunctor.range i).carrier V := by
    rw [← hN, SubgroupFunctor.mem_comap]
    constructor
    · intro hy
      have h := N.comp_mem u hy
      rw [he] at h
      exact (N.carrier V).mul_mem_cancel_left (hZ V hw) |>.mp h
    · intro hg
      apply hloc U V u hf hs hl y
      rw [he]
      exact (N.carrier V).mul_mem (hZ V hw) hg
  exact (aux _ (SubgroupFunctor.isFppfLocal_range b) hz hr).trans
    (aux _ (SubgroupFunctor.isFppfLocal_range P.a) P.contains P.restrict).symm

set_option maxHeartbeats 800000 in
/-- Replace the auxiliary torus data while preserving the measured orbit charts. -/
theorem measures_change_resolution [NumberField F] (hG : IsConnectedReductive G) (θ : G ≅ G)
    (hover : twistedCenter θ = center G ⊓ SubgroupFunctor.range i)
    (hgen : ∀ (K : GroupScheme (Spec (CommRingCat.of F))) (c : K ⟶ G),
      IsClosedSubgroup c →
      SubgroupFunctor.range (identityComponentι I ≫ i) ≤ SubgroupFunctor.range c →
      twistedCenter θ ≤ SubgroupFunctor.range c →
      SubgroupFunctor.range i ≤ SubgroupFunctor.range c)
    (R : TorusResolution i) {dx : CosetMeasure i} (hm : P.Measures dx) :
    ∃ Q : AdelicPair R, Q.Measures dx := by
  let hI := R.coverI.isConnectedReductive
  have hZL : twistedCenter θ ≤ SubgroupFunctor.range i :=
    fun U _ hx => (hover.le U hx).2
  obtain ⟨S₀, s₁, f₀, hs₁, hf₀⟩ := exists_maximalTorus_identityComponent_le R
  let X := P.asQuotient hG θ hover
  have hj : X.j = P.j := P.asQuotient_j hG θ hover
  have hz' : X.z = P.z := P.asQuotient_z hG θ hover
  have : Mono i.hom.hom := R.closed.mono_overHom
  have : Mono (identityComponentι I).hom.hom :=
    (IdentityComponent.isClosedSubgroup_identityComponentι I).mono_overHom
  have : Mono (identityComponentι I ≫ i).hom.hom := by
    rw [Grp.comp_hom_hom]
    infer_instance
  have hz : SubgroupFunctor.range X.zl ≤ SubgroupFunctor.range i := by
    rw [X.rangeι]
    exact hZL
  have ha : SubgroupFunctor.range (identityComponentι I ≫ i) ≤ SubgroupFunctor.range i := by
    intro U x hx
    obtain ⟨y, rfl⟩ := SubgroupFunctor.mem_range.mp hx
    exact SubgroupFunctor.mem_range.mpr ⟨y ≫ (identityComponentι I).hom.hom, by
      rw [Category.assoc]
      rfl⟩
  have gen : SubgroupFunctor.range i ≤
      (SubgroupFunctor.range (X.subImageι (identityComponentι I ≫ i) hI)).comap X.j := by
    have hc := SubgroupPreimage.isClosedSubgroup X.j
      (X.subImageι (identityComponentι I ≫ i) hI)
      (X.subImageι_closed (identityComponentι I ≫ i) hI)
    rw [← SubgroupPreimage.range_inclusion]
    refine hgen _ _ hc ?_ ?_
    · rw [SubgroupPreimage.range_inclusion]
      exact X.range_le_comap_j _ _ _ (X.subImageπ_ι (identityComponentι I ≫ i) hI)
    · rw [SubgroupPreimage.range_inclusion]
      exact X.twistedCenter_le_comap_j _ _ _ (X.subImageπ_ι (identityComponentι I ≫ i) hI)
  have he : SubgroupFunctor.range (X.subImageι (identityComponentι I ≫ i) hI) =
      SubgroupFunctor.range P.a := by
    apply P.range_eq_of_restrict _ (X.subImageι_closed (identityComponentι I ≫ i) hI)
    · rw [← hz']
      exact X.range_z_le _ _ _ (X.subImageπ_ι (identityComponentι I ≫ i) hI)
    · rw [← hj]
      exact X.comap_j_eq _ _ _ (X.subImageπ_ι (identityComponentι I ≫ i) hI) i ha hz gen
  have hwker : SubgroupFunctor.range (kernelι R.v) = (SubgroupFunctor.range i).comap R.t :=
    R.quotient.2.2.2.trans (CentralTorusQuotient.comap_toralCentralizer_eq i _ R.t R.centralizes)
  have hk := X.kernel_torusImageπ_comp R.t R.maxT.1 i R.v hwker hz
  have : Surjective R.v.hom.hom.left := R.quotient.2.1
  have hfl := X.torusV_flat_lfp R.t R.maxT.1 R.v hk R.torusV
  let Q : AdelicPair R := {
    H := P.H
    reductive := P.reductive
    Z := P.Z
    torus := P.torus
    j := P.j
    z := P.z
    closedJ := P.closedJ
    closedZ := P.closedZ
    central := P.central
    overlap := P.overlap
    flat := P.flat
    surjective := P.surjective
    presentation := P.presentation
    A := P.A
    connected := P.connected
    a := P.a
    closedA := P.closedA
    contains := P.contains
    restrict := P.restrict
    T := X.torusImage R.t R.maxT.1
    t := X.torusImageι R.t R.maxT.1
    maxT := X.torusImage_isMaximalTorus R.t R.maxT.1 R.maxT
    incl := X.torusIncl R.t R.maxT.1
    incl_spec := by
      rw [← hj]
      exact X.torusIncl_spec R.t R.maxT.1
    restrictT := by
      rw [← hj]
      exact X.torusImage_comap_j R.t R.maxT.1 R.maxT
    S := X.sImage R.t R.maxT.1 hs₁.1 f₀
    s := X.sImageι R.t R.maxT.1 hs₁.1 f₀
    torusS := X.sImage_isTorus R.t R.maxT.1 hs₁.1 f₀
    closedS := X.sImageι_closed R.t R.maxT.1 hs₁.1 f₀
    intersection := by
      rw [← he]
      exact X.range_sImageι R.t R.maxT.1 hs₁.1 f₀ _ hI s₁ hf₀ hs₁
    v := X.torusV R.t R.maxT.1 R.v hk
    quotient := ⟨hfl.1, X.torusV_surjective R.t R.maxT.1 R.v hk, hfl.2,
      X.range_kernel_torusV R.t R.maxT.1 hs₁.1 f₀ _ hI s₁ hf₀ hs₁ i R.v hk hwker ha hz gen⟩
    v_spec := X.torusIncl_torusV R.t R.maxT.1 R.v hk }
  exact ⟨Q, hm⟩

end AdelicPair

open Kappa

set_option maxHeartbeats 600000 in
/-- Continuity on the coset space for an arbitrary resolution and character. -/
theorem kappaPairing : KappaPairingStatement.{u} := by
  intro F _ _ G hG θ _ _ p dx hdx R κ
  let := dx.topology
  obtain ⟨S, P, hm⟩ := hdx
  have hgen := fun (K : GroupScheme (Spec (CommRingCat.of F))) (c : K ⟶ G) hc hI hZ =>
    range_stableι_le hG θ p.val c hc hZ ((range_identityComponent_full_le hG θ p.val).trans hI)
  obtain ⟨Q, hQ⟩ := P.measures_change_resolution hG θ (center_inf_stable hG θ p.val).symm hgen R hm
  have hab := adelicAbelianization hG θ p.val p.property.1 R
  refine continuous_of_measures hQ (pairing p R κ) ?_
  intro x φ hφ
  exact adelicOrbitPairing hG θ p.val p.property.1 R hab Q hQ.1 x κ (ab p R ∘ φ) fun g =>
    ⟨φ g, hφ g, Classical.epsilon_spec (hab.2.1 (φ g)).exists⟩

end Langlands.Stabilization.TwistedElliptic
