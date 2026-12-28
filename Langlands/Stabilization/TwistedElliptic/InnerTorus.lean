import Langlands.Stabilization.TwistedElliptic.PeriodExtension

/-! # Rational identifications of the tori across an inner form -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj NumberField

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme TorusClass Elliptic GeometricRoot MarkedCharacters Global Centralizer

universe u

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 100000
set_option maxRecDepth 3000

namespace TorusResolution

variable {S : Scheme.{u}} {T V T' V' : CommGroupScheme S}
  {f : T ⟶ V} {g : T' ⟶ V'} (b : T ⟶ T') (c : V ⟶ V')

open CommGroupScheme in
/-- Transport a point of the full toral kernel along a square. -/
def mapKernel (h : f ≫ c = b ≫ g) : CommGroupScheme.kernel f ⟶ CommGroupScheme.kernel g :=
  kernelLift g (CommGroupScheme.kernelι f ≫ b) (by
    rw [Category.assoc, ← h, ← Category.assoc, kernelι_comp, Limits.zero_comp])

theorem mapKernel_comp (h : f ≫ c = b ≫ g) :
    mapKernel b c h ≫ CommGroupScheme.kernelι g = CommGroupScheme.kernelι f ≫ b :=
  CommGroupScheme.kernelLift_ι _ _ _

/-- The isomorphism of full kernels induced by a square of isomorphisms. -/
def kernelIsoOfSquare {v : T.toGrp ⟶ V.toGrp} {w : T'.toGrp ⟶ V'.toGrp}
    (e : T.toGrp ≅ T'.toGrp) (a : V.toGrp ≅ V'.toGrp) (he : v ≫ a.hom = e.hom ≫ w) :
    GroupScheme.kernel v ≅ GroupScheme.kernel w := by
  let f : T ⟶ V := Additive.ofMul v
  let g : T' ⟶ V' := Additive.ofMul w
  let i : T ⟶ T' := Additive.ofMul e.hom
  let j : T' ⟶ T := Additive.ofMul e.inv
  let k : V ⟶ V' := Additive.ofMul a.hom
  let l : V' ⟶ V := Additive.ofMul a.inv
  have h : f ≫ k = i ≫ g := congrArg Additive.ofMul he
  have h' : g ≫ l = j ≫ f := by
    have hw : w ≫ a.inv = e.inv ≫ v := by
      rw [Iso.eq_inv_comp, ← Category.assoc, ← he, Category.assoc, a.hom_inv_id, Category.comp_id]
    exact congrArg Additive.ofMul hw
  have hij : i ≫ j = 𝟙 _ := congrArg Additive.ofMul e.hom_inv_id
  have hji : j ≫ i = 𝟙 _ := congrArg Additive.ofMul e.inv_hom_id
  refine ⟨CommGroupScheme.groupHom (mapKernel i k h), CommGroupScheme.groupHom (mapKernel j l h'),
    ?_, ?_⟩
  · suffices mapKernel i k h ≫ mapKernel j l h' = 𝟙 _ from congrArg CommGroupScheme.groupHom this
    apply CommGroupScheme.kernel_hom_ext
    rw [Category.assoc, mapKernel_comp, ← Category.assoc, mapKernel_comp, Category.assoc,
      hij, Category.comp_id, Category.id_comp]
  · suffices mapKernel j l h' ≫ mapKernel i k h = 𝟙 _ from congrArg CommGroupScheme.groupHom this
    apply CommGroupScheme.kernel_hom_ext
    rw [Category.assoc, mapKernel_comp, ← Category.assoc, mapKernel_comp, Category.assoc,
      hji, Category.comp_id, Category.id_comp]

theorem kernelIsoOfSquare_comp {v : T.toGrp ⟶ V.toGrp} {w : T'.toGrp ⟶ V'.toGrp}
    (e : T.toGrp ≅ T'.toGrp) (a : V.toGrp ≅ V'.toGrp) (he : v ≫ a.hom = e.hom ≫ w) :
    (kernelIsoOfSquare e a he).hom ≫ GroupScheme.kernelι w = GroupScheme.kernelι v ≫ e.hom :=
  congrArg CommGroupScheme.groupHom (mapKernel_comp (f := (Additive.ofMul v : T ⟶ V))
    (g := (Additive.ofMul w : T' ⟶ V')) (Additive.ofMul e.hom) (Additive.ofMul a.hom)
    (congrArg Additive.ofMul he))

end TorusResolution

namespace EndoscopicTorus

variable {F : Type} [Field F] [NumberField F] {L : QuasiSplitChart F}
  {G : GroupScheme (Spec (CommRingCat.of F))} {θ : G ≅ G} {hG : IsConnectedReductive G}
  {p : EllipticPoint hG θ}

local notation "bc" => GroupScheme.baseChange (toAlgebraicClosure F)

/-- Compatible rational tori at a rational elliptic point. The ambient
embeddings need only be conjugate over the algebraic closure. -/
structure InnerTorusAlignment (T : EndoscopicTorus L) (D : TwistedInnerForm θ L)
    (R : Kappa.Resolution p) where
  torus : T.R.T.toGrp ≅ R.T.toGrp
  sc : T.R.Tsc.toGrp ≅ R.Tsc.toGrp
  quotient : T.R.V.toGrp ≅ R.V.toGrp
  square : T.R.r ≫ torus.hom = sc.hom ≫ R.r
  overQuotient : T.R.v ≫ quotient.hom = torus.hom ≫ R.v
  ambient : ∃ n : rationalPoints (overClosure L.group),
    (bc).map (torus.inv ≫ T.R.t) =
      (bc).map R.t ≫ D.groupIso.hom ≫ ((overClosure L.group).innerIso n).hom

namespace InnerTorusAlignment

variable {T : EndoscopicTorus L} {D : TwistedInnerForm θ L} {R : Kappa.Resolution p}
  (a : T.InnerTorusAlignment D R)

include a in
theorem ambient_restrict (χ : rationalCharacters G) :
    characterRestrict (a.torus.inv ≫ T.R.t) (innerEquiv D hG χ) = characterRestrict R.t χ := by
  obtain ⟨n, hn⟩ := a.ambient
  apply rationalCharacters.algebraBaseChange_injective F (AlgebraicClosure F) R.T.toGrp
  rw [rationalCharacters.baseChange_characterRestrict, innerEquiv_spec,
    rationalCharacters.baseChange_characterRestrict, hn]
  apply Additive.toMul.injective
  rw [characterRestrict_apply, characterRestrict_apply, Category.assoc, Category.assoc,
    rationalCharacters.comp_innerIso_hom]
  change _ ≫ D.groupIso.hom ≫ D.groupIso.inv ≫ _ = _
  rw [Iso.hom_inv_id_assoc]

/-- Isomorphism of the full toral kernels over the ground field. -/
def kernelIso : T.fixedPart.toGrp ≅ R.toralPart.toGrp :=
  TorusResolution.kernelIsoOfSquare a.torus a.quotient a.overQuotient

theorem kernelIso_inv : a.kernelIso.inv ≫ GroupScheme.kernelι T.R.v =
    GroupScheme.kernelι R.v ≫ a.torus.inv := by
  rw [Iso.inv_comp_eq, ← Category.assoc,
    show a.kernelIso.hom ≫ GroupScheme.kernelι R.v = GroupScheme.kernelι T.R.v ≫ a.torus.hom from
      TorusResolution.kernelIsoOfSquare_comp a.torus a.quotient a.overQuotient,
    Category.assoc, a.torus.hom_inv_id, Category.comp_id]

/-- Transport rational characters, retaining torsion from the components. -/
def kernelCharacters : rationalCharacters T.fixedPart.toGrp ≃+ rationalCharacters R.toralPart.toGrp where
  toFun := characterRestrict a.kernelIso.inv
  invFun := characterRestrict a.kernelIso.hom
  map_add' := map_add _
  left_inv χ := by
    rw [← AddMonoidHom.comp_apply, ← characterRestrict_comp, a.kernelIso.hom_inv_id,
      characterRestrict_id, AddMonoidHom.id_apply]
  right_inv χ := by
    rw [← AddMonoidHom.comp_apply, ← characterRestrict_comp, a.kernelIso.inv_hom_id,
      characterRestrict_id, AddMonoidHom.id_apply]

theorem kernelCharacters_restrict (χ : rationalCharacters G) :
    a.kernelCharacters (characterRestrict (CommGroupScheme.groupHom T.fixedPartι ≫ T.R.t)
      (innerEquiv D hG χ)) =
      characterRestrict R.toralPartι (characterRestrict (stableι hG θ p.val) χ) := by
  have h := congrArg Additive.toMul (a.ambient_restrict χ)
  rw [characterRestrict_apply, characterRestrict_apply, Category.assoc] at h
  apply Additive.toMul.injective
  change a.kernelIso.inv ≫ (GroupScheme.kernelι T.R.v ≫ T.R.t) ≫ (innerEquiv D hG χ).toMul =
    R.toralPartι ≫ stableι hG θ p.val ≫ χ.toMul
  rw [Category.assoc, ← Category.assoc a.kernelIso.inv, a.kernelIso_inv, Category.assoc, h,
    ← Category.assoc R.toralPartι, R.toralPartι_comp, Category.assoc]

end InnerTorusAlignment
end EndoscopicTorus

end Langlands.Stabilization.TwistedElliptic
