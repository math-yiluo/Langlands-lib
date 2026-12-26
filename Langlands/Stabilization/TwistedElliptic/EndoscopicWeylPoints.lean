import Langlands.Stabilization.TwistedElliptic.EndoscopicWeylReflection
import Langlands.Stabilization.TwistedElliptic.InnerFormTransport
import Langlands.Stabilization.Elliptic.DualRealization.Pinning
import Langlands.GroupScheme.Absolute.RationalNormalizer
import Langlands.GroupScheme.CentralIsogeny.CorootCompatibility

/-! # Geometric points, characters and normalizers for the Weyl comparison -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme GaloisH1 GeometricRoot TorusResolution

universe u

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace WeylPoints

variable {k : Type u} [Field k]

/-- Homomorphisms into a split torus are determined by their composites with all
characters. -/
theorem hom_ext_of_isSplitTorus {X T : CommGroupScheme (Spec (CommRingCat.of k))}
    (hT : IsSplitTorus T.toGrp) {f g : X ⟶ T}
    (h : ∀ χ : characterLattice T, f ≫ χ = g ≫ χ) : f = g := by
  obtain ⟨I, hI, ⟨e⟩⟩ := hT
  let _ : Fintype I := Fintype.ofFinite I
  let a : T ⟶ splitTorus.commGroupScheme (Spec (CommRingCat.of k)) I := Additive.ofMul e.hom
  let b : splitTorus.commGroupScheme (Spec (CommRingCat.of k)) I ⟶ T := Additive.ofMul e.inv
  have hab : a ≫ b = 𝟙 T := congrArg Additive.ofMul e.hom_inv_id
  have key : ∀ m : X ⟶ T, m = ∑ i, (m ≫ (a ≫ splitTorus.proj _ I i)) ≫
      (splitTorus.single _ I i ≫ b) := by
    intro m
    conv_lhs => rw [← Category.comp_id m, ← hab, ← Category.id_comp b,
      ← splitTorus.sum_proj_comp_single]
    simp only [Preadditive.sum_comp, Preadditive.comp_sum, Category.assoc]
  rw [key f, key g]
  simp only [h]

/-- On characters, precomposition with `𝟙 T - (α ≫ α^∨)` is the reflection of a root datum
whose pairing is the character pairing. -/
theorem one_sub_comp_comp {T : CommGroupScheme (Spec (CommRingCat.of k))} {J : Type*}
    (P : RootDatum J (characterLattice T) (cocharacterLattice T))
    (hP : P.toLinearMap = latticePairing T) (a : J) (χ : characterLattice T) :
    (𝟙 T - P.root a ≫ P.coroot a) ≫ χ = P.reflection a χ := by
  rw [RootPairing.reflection_apply, Preadditive.sub_comp,
    Category.id_comp, Category.assoc, eq_gmEndEquiv_zsmul k (P.coroot a ≫ χ),
    Preadditive.comp_zsmul, Category.comp_id, ← latticePairing_apply, ← hP]
  rfl

/-- An automorphism of a split torus acting on characters as the reflection of a root
datum on the character lattice is `𝟙 T - (α ≫ α^∨)`. -/
theorem hom_eq_of_characterAut_eq_reflection {T : CommGroupScheme (Spec (CommRingCat.of k))}
    (hT : IsSplitTorus T.toGrp) {J : Type*}
    (P : RootDatum J (characterLattice T) (cocharacterLattice T))
    (hP : P.toLinearMap = latticePairing T) (a : J) (σ : T ≅ T)
    (hσ : characterAut σ = P.reflection a) :
    σ.hom = 𝟙 T - P.root a ≫ P.coroot a := by
  apply hom_ext_of_isSplitTorus hT
  intro χ
  have h1 : σ.hom ≫ χ = (characterAut σ).symm χ := rfl
  rw [h1, hσ, one_sub_comp_comp P hP a χ]
  rfl

/-- Automorphisms of a split torus are determined by their action on characters. -/
theorem characterAut_injective {T : CommGroupScheme (Spec (CommRingCat.of k))}
    (hT : IsSplitTorus T.toGrp) {σ τ : T ≅ T} (h : characterAut σ = characterAut τ) :
    σ = τ := by
  have h' : σ.inv = τ.inv := hom_ext_of_isSplitTorus hT fun χ => LinearEquiv.congr_fun h χ
  ext
  calc σ.hom = σ.hom ≫ τ.inv ≫ τ.hom := by simp
    _ = τ.hom := by rw [← h', Iso.hom_inv_id_assoc]

theorem characterAut_refl {T : CommGroupScheme (Spec (CommRingCat.of k))} :
    characterAut (Iso.refl T) = 1 :=
  LinearEquiv.ext fun χ => Category.id_comp χ

theorem characterAut_trans {T : CommGroupScheme (Spec (CommRingCat.of k))} (σ τ : T ≅ T) :
    characterAut (σ ≪≫ τ) = characterAut τ * characterAut σ :=
  LinearEquiv.ext fun χ => Category.assoc _ _ χ

theorem characterAut_reflectionIso {T : CommGroupScheme (Spec (CommRingCat.of k))} {J : Type*}
    (P : RootDatum J (characterLattice T) (cocharacterLattice T))
    (hP : P.toLinearMap = latticePairing T) (a : J) :
    characterAut (latticeReflectionIso (P.root a) (P.coroot a)
      (by rw [← hP]; exact P.root_coroot_two a)) = P.reflection a :=
  LinearEquiv.ext fun χ => one_sub_comp_comp P hP a χ

section Geometric

variable {F : Type u} [Field F] {G H K : GroupScheme (Spec (CommRingCat.of F))}

theorem atGeom_comp' (f : overClosure G ⟶ overClosure H) (g : overClosure H ⟶ overClosure K)
    (a : Geom G) : atGeom (f ≫ g) a = atGeom g (atGeom f a) := by
  simp [atGeom]
  rfl

theorem onPoints_eq_atGeom (f : G ⟶ H) (a : Geom G) :
    onPoints f a = atGeom ((GroupScheme.baseChange (toAlgebraicClosure F)).map f) a := by
  unfold atGeom geomEquiv
  rw [GaloisPointComparison.baseChangeCoeffEquiv_map, MulEquiv.apply_symm_apply]
  rfl

theorem geomIso_eq_atGeom (e : overClosure G ≅ overClosure H) (a : Geom G) :
    geomIso e a = atGeom e.hom a :=
  rfl

/-- A geometric point normalizing the base change of `i` through `σ` acts by conjugation on
the image of the geometric points through `σ`. -/
theorem conj_onPoints_of_isNormalizingPoint {S : CommGroupScheme (Spec (CommRingCat.of F))}
    (i : S.toGrp ⟶ G) (n : rationalPoints (overClosure G))
    (σ : geometric S ≅ geometric S)
    (h : IsNormalizingPoint ((GroupScheme.baseChange (toAlgebraicClosure F)).map i) n σ)
    (a : Geom S.toGrp) :
    geomEquiv G n * onPoints i a * (geomEquiv G n)⁻¹ =
      onPoints i (atGeom (CommGroupScheme.groupHom σ.hom) a) := by
  rw [← InnerFormTransport.geomIso_innerIso, MulEquiv.symm_apply_apply, geomIso_eq_atGeom,
    onPoints_eq_atGeom, onPoints_eq_atGeom, ← atGeom_comp', ← atGeom_comp']
  exact congrArg (fun f => atGeom f a) h

theorem mem_range_carrier_iff {S : CommGroupScheme (Spec (CommRingCat.of F))}
    (i : S.toGrp ⟶ G) (x : rationalPoints (overClosure G)) :
    x ∈ (SubgroupFunctor.range ((GroupScheme.baseChange (toAlgebraicClosure F)).map i)).carrier
        (Over.mk (𝟙 _)) ↔ geomEquiv G x ∈ (onPoints i).range := by
  rw [SubgroupFunctor.mem_range, MonoidHom.mem_range]
  constructor
  · rintro ⟨t, rfl⟩
    refine ⟨geomEquiv S.toGrp t, ?_⟩
    rw [onPoints_eq_atGeom, atGeom, MulEquiv.symm_apply_apply, rationalPoints.map_apply]
  · rintro ⟨a, ha⟩
    refine ⟨(geomEquiv S.toGrp).symm a, (geomEquiv G).injective ?_⟩
    rw [← ha, onPoints_eq_atGeom, atGeom, rationalPoints.map_apply]

/-- A geometric point normalizing the geometric points of a closed torus normalizes its
base change to the algebraic closure. -/
theorem mem_normalizerPoints_of_normalizes {S : CommGroupScheme (Spec (CommRingCat.of F))}
    (hS : IsSplitTorus (geometric S).toGrp) (i : S.toGrp ⟶ G) (hi : IsClosedSubgroup i)
    {y : Geom G} (hy : ∀ z, z ∈ (onPoints i).range ↔ y * z * y⁻¹ ∈ (onPoints i).range) :
    (geomEquiv G).symm y ∈
      normalizerPoints (T := geometric S)
        ((GroupScheme.baseChange (toAlgebraicClosure F)).map i) := by
  have hi' := hi.baseChange (toAlgebraicClosure F)
  have : IsClosedImmersion
      ((GroupScheme.baseChange (toAlgebraicClosure F)).map i).hom.hom.left := hi'
  have : Smooth ((GroupScheme.baseChange (toAlgebraicClosure F)).obj S.toGrp).X.hom :=
    hS.smooth
  have : IsReduced ((GroupScheme.baseChange (toAlgebraicClosure F)).obj S.toGrp).X.left :=
    AlgebraicGeometry.SmoothReducedProof.isReduced_of_smooth_over_field (AlgebraicClosure F) _
      ((GroupScheme.baseChange (toAlgebraicClosure F)).obj S.toGrp).X.hom
  rw [← torusNormalizer_carrier_base, torusNormalizer,
    SubgroupFunctor.normalizer_range_carrier_base_eq_algClosed_points hi',
    Subgroup.mem_normalizer_iff]
  intro x
  rw [mem_range_carrier_iff, mem_range_carrier_iff, map_mul, map_mul, map_inv,
    MulEquiv.apply_symm_apply]
  exact hy _

variable {S : CommGroupScheme (Spec (CommRingCat.of F))}

/-- An automorphism of the geometric torus, acting on the geometric points. -/
def torusMulAut (τ : geometric S ≅ geometric S) : MulAut (Geom S.toGrp) where
  toFun := atGeom (CommGroupScheme.groupHom τ.hom)
  invFun := atGeom (CommGroupScheme.groupHom τ.inv)
  left_inv a := by rw [← GeometricRoot.atGeom_comp, τ.hom_inv_id, GeometricRoot.atGeom_id]
  right_inv a := by rw [← GeometricRoot.atGeom_comp, τ.inv_hom_id, GeometricRoot.atGeom_id]
  map_mul' := GeometricRoot.atGeom_mul _

theorem torusMulAut_apply (τ : geometric S ≅ geometric S) (a : Geom S.toGrp) :
    torusMulAut τ a = atGeom (CommGroupScheme.groupHom τ.hom) a :=
  rfl

theorem torusMulAut_refl : torusMulAut (Iso.refl (geometric S)) = 1 :=
  MulEquiv.ext fun a => GeometricRoot.atGeom_id a

theorem torusMulAut_trans (σ τ : geometric S ≅ geometric S) :
    torusMulAut (σ ≪≫ τ) = torusMulAut τ * torusMulAut σ :=
  MulEquiv.ext fun a => GeometricRoot.atGeom_comp σ.hom τ.hom a

theorem torusMulAut_reflectionIso (p : Ch S × Adelic.X S)
    (hp : latticePairing (geometric S) p.1 p.2 = 2) :
    torusMulAut (latticeReflectionIso p.1 p.2 hp) = GeometricRoot.reflection p hp :=
  rfl

/-- Every element of the Weyl group of a root datum of the split geometric torus acts on
characters as an automorphism of the torus whose action on the geometric points lies in any
subgroup containing the root reflections. -/
theorem exists_iso_of_mem_weylGroup {J : Type*}
    (P : RootDatum J (Ch S) (Adelic.X S)) (hP : P.toLinearMap = latticePairing (geometric S))
    (W : Subgroup (MulAut (Geom S.toGrp)))
    (hW : ∀ a, GeometricRoot.reflection (P.root a, P.coroot a)
      (by rw [← hP]; exact P.root_coroot_two a) ∈ W)
    {w : RootPairing.Aut P} (hw : w ∈ P.weylGroup) :
    ∃ τ : geometric S ≅ geometric S,
      characterAut τ = RootPairing.Equiv.weightHom P w ∧ torusMulAut τ ∈ W := by
  induction hw using RootPairing.weylGroup.induction with
  | mem a =>
    refine ⟨latticeReflectionIso (P.root a) (P.coroot a) (by rw [← hP]; exact P.root_coroot_two a),
      ?_, ?_⟩
    · rw [characterAut_reflectionIso P hP a, RootPairing.Equiv.weightHom_apply,
        RootPairing.Equiv.reflection_weightEquiv]
    · exact hW a
  | one =>
    refine ⟨Iso.refl _, ?_, ?_⟩
    · rw [characterAut_refl, map_one]
    · rw [torusMulAut_refl]
      exact W.one_mem
  | mul x y _ _ hx hy =>
    obtain ⟨σ, hσ, hσW⟩ := hx
    obtain ⟨τ, hτ, hτW⟩ := hy
    refine ⟨τ ≪≫ σ, ?_, ?_⟩
    · rw [characterAut_trans, hσ, hτ, map_mul]
    · rw [torusMulAut_trans]
      exact W.mul_mem hσW hτW

end Geometric

end WeylPoints

end Langlands.Stabilization.TwistedElliptic
