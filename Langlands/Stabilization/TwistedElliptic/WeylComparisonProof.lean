import Langlands.Stabilization.TwistedElliptic.WeylComparisonPoints
import Langlands.GroupScheme.Reductive.StarActionIndependenceProof
import Langlands.GroupScheme.Reductive.QuasiSplitPinnedRealizationProof
import Langlands.GroupScheme.Reductive.AbsoluteStarAction
import Langlands.Stabilization.Elliptic.DualRealization.Pinning
import Langlands.Stabilization.Elliptic.DualRealization.BasedCorrection
import Langlands.GroupScheme.CentralIsogeny.RootDatumHomAssembly
import Langlands.GroupScheme.Reductive.SplitIsomorphismReduction
import Langlands.GroupScheme.ConjugacyBaseChange
import Langlands.GroupScheme.Reductive.PinningLattice
import Langlands.GroupScheme.Torus.SplitSubtorusRetract
import Langlands.Stabilization.TwistedElliptic.InnerFormTransport
import Langlands.Stabilization.TwistedElliptic.EndoscopicWeylPoints

/-! # Comparison of quasi-split groups with Weyl-compatible tori -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme GaloisH1

universe u

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace WeylComparison

open StarActionIndependence

section RootData

variable {J₁ J₂ J₃ M₁ M₂ M₃ N₁ N₂ N₃ : Type u} [AddCommGroup M₁] [AddCommGroup M₂]
  [AddCommGroup M₃] [AddCommGroup N₁] [AddCommGroup N₂] [AddCommGroup N₃]
  {P₁ : RootDatum J₁ M₁ N₁} {P₂ : RootDatum J₂ M₂ N₂} {P₃ : RootDatum J₃ M₃ N₃}

theorem comp_weightEquiv_apply (a : RootPairing.Equiv P₂ P₃) (b : RootPairing.Equiv P₁ P₂)
    (x : M₁) : (a.comp b).weightEquiv x = a.weightEquiv (b.weightEquiv x) :=
  rfl

/-- Conjugation by a composite is the composite of the conjugations. -/
theorem conjAut_comp (a : RootPairing.Equiv P₂ P₃) (b : RootPairing.Equiv P₁ P₂) (x : P₁.Aut) :
    conjAut (a.comp b) x = conjAut a (conjAut b x) := by
  apply equiv_ext_of_weightMap
  intro y
  obtain ⟨z, rfl⟩ := (a.comp b).weightEquiv.surjective y
  change (a.comp b).weightEquiv (x.weightEquiv ((a.comp b).weightEquiv.symm
      ((a.comp b).weightEquiv z))) =
    a.weightEquiv (b.weightEquiv (x.weightEquiv (b.weightEquiv.symm
      (a.weightEquiv.symm ((a.comp b).weightEquiv z)))))
  rw [LinearEquiv.symm_apply_apply, comp_weightEquiv_apply, comp_weightEquiv_apply,
    LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply]

/-- Conjugation by an automorphism is inner conjugation in the automorphism group. -/
theorem conjAut_eq_mul (w x : P₁.Aut) : conjAut w x = w * x * w⁻¹ := by
  apply equiv_ext_of_weightMap
  intro y
  change w.weightEquiv (x.weightEquiv (w.weightEquiv.symm y)) =
    w.weightEquiv (x.weightEquiv ((w⁻¹).weightEquiv y))
  rw [RootPairing.Equiv.weightEquiv_inv]
  rfl

theorem eq_of_comp_eq (e : RootPairing.Equiv P₁ P₂) {x y : P₂.Aut}
    (h : x.comp e = y.comp e) : x = y := by
  apply equiv_ext_of_weightMap
  intro z
  obtain ⟨t, rfl⟩ := e.weightEquiv.surjective z
  exact congrArg (fun f : RootPairing.Equiv P₁ P₂ => f.weightMap t) h

theorem conjAut_eq_of_comp (e : RootPairing.Equiv P₁ P₂) {x : P₁.Aut} {y : P₂.Aut}
    (h : e.comp x = y.comp e) : conjAut e x = y :=
  eq_of_comp_eq e ((comp_eq_conjAut_comp e x).symm.trans h)

theorem comp_symm_comp (a : RootPairing.Equiv P₁ P₃) (b : RootPairing.Equiv P₁ P₂) :
    (a.comp (RootPairing.Equiv.symm _ _ b)).comp b = a := by
  apply equiv_ext_of_weightMap
  intro χ
  change a.weightEquiv (b.weightEquiv.symm (b.weightEquiv χ)) = a.weightEquiv χ
  rw [LinearEquiv.symm_apply_apply]

end RootData

section Based

variable {K : Type u} [Field K] {G H : GroupScheme (Spec (CommRingCat.of K))}
  [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]
  {J₁ J₂ M₁ M₂ N₁ N₂ : Type u} [AddCommGroup M₁] [AddCommGroup M₂] [AddCommGroup N₁]
  [AddCommGroup N₂] {P_S : RootDatum J₁ M₁ N₁} {P_U : RootDatum J₂ M₂ N₂}

/-- The combinatorial core of the comparison. Let `eH`, `eK` be equivalences intertwining
star actions `sS`, `sU` with based Galois actions `gH`, `gK`, let `sS`, `sU` differ from
Galois actions `gS`, `gU` by Weyl elements, and let `E₀` carry `gS` to `gU` up to the Weyl
group. Then a Weyl correction of `eK ∘ E₀ ∘ eH⁻¹` is based and intertwines `gH` with `gK`. -/
theorem exists_based_intertwining (pH : SplitPinning G) (pK : SplitPinning H) {Γ : Type*}
    (eH : RootPairing.Equiv P_S pH.rootDatum) (eK : RootPairing.Equiv P_U pK.rootDatum)
    (E₀ : RootPairing.Equiv P_S P_U)
    (gS sS : Γ → P_S.Aut) (gU sU : Γ → P_U.Aut)
    (gH : Γ → pH.rootDatum.Aut) (gK : Γ → pK.rootDatum.Aut)
    (hH : ∀ σ, eH.comp (sS σ) = (gH σ).comp eH) (hK : ∀ σ, eK.comp (sU σ) = (gK σ).comp eK)
    (hS : ∀ σ, sS σ * (gS σ)⁻¹ ∈ P_S.weylGroup) (hU : ∀ σ, sU σ * (gU σ)⁻¹ ∈ P_U.weylGroup)
    (hSU : ∀ σ, gU σ * (conjAut E₀ (gS σ))⁻¹ ∈ P_U.weylGroup)
    (hbH : ∀ σ, gH σ ∈ pH.basedRootDatumAut) (hbK : ∀ σ, gK σ ∈ pK.basedRootDatumAut) :
    ∃ w₁ ∈ pK.rootDatum.weylGroup,
      (∀ a, a ∈ pH.base.support ↔
        (w₁.comp (eK.comp (E₀.comp (RootPairing.Equiv.symm _ _ eH)))).indexEquiv a ∈
          pK.base.support) ∧
      ∀ σ, (w₁.comp (eK.comp (E₀.comp (RootPairing.Equiv.symm _ _ eH)))).comp (gH σ) =
        (gK σ).comp (w₁.comp (eK.comp (E₀.comp (RootPairing.Equiv.symm _ _ eH)))) := by
  obtain ⟨w₁, hw₁, hb⟩ := Elliptic.DualRealization.exists_weyl_comp_based pH pK
    (eK.comp (E₀.comp (RootPairing.Equiv.symm _ _ eH)))
  refine ⟨w₁, hw₁, hb, fun σ => ?_⟩
  set f₁ := w₁.comp (eK.comp (E₀.comp (RootPairing.Equiv.symm _ _ eH))) with hf₁
  have h1 : conjAut eH (sS σ) = gH σ := conjAut_eq_of_comp eH (hH σ)
  have h2 : conjAut eK (sU σ) = gK σ := conjAut_eq_of_comp eK (hK σ)
  have h3 : f₁.comp eH = w₁.comp (eK.comp E₀) := by
    apply equiv_ext_of_weightMap
    intro χ
    change w₁.weightEquiv (eK.weightEquiv (E₀.weightEquiv (eH.weightEquiv.symm
      (eH.weightEquiv χ)))) = w₁.weightEquiv (eK.weightEquiv (E₀.weightEquiv χ))
    rw [LinearEquiv.symm_apply_apply]
  have h4 : conjAut f₁ (gH σ) = w₁ * conjAut eK (conjAut E₀ (sS σ)) * w₁⁻¹ := by
    rw [← h1, ← conjAut_comp, h3, conjAut_comp, conjAut_comp, conjAut_eq_mul]
  have h5 : conjAut E₀ (sS σ) =
      (conjAut E₀ (sS σ * (gS σ)⁻¹) * (gU σ * (conjAut E₀ (gS σ))⁻¹)⁻¹ *
        (sU σ * (gU σ)⁻¹)⁻¹) * sU σ := by
    simp only [map_mul, map_inv]
    group
  have hY : conjAut eK (conjAut E₀ (sS σ * (gS σ)⁻¹) * (gU σ * (conjAut E₀ (gS σ))⁻¹)⁻¹ *
      (sU σ * (gU σ)⁻¹)⁻¹) ∈ pK.rootDatum.weylGroup :=
    conjAut_mem_weylGroup eK (mul_mem (mul_mem (conjAut_mem_weylGroup E₀ (hS σ))
      (inv_mem (hSU σ))) (inv_mem (hU σ)))
  have hc : gK σ * w₁⁻¹ * (gK σ)⁻¹ ∈ pK.rootDatum.weylGroup := by
    rw [← conjAut_eq_mul]
    exact conjAut_mem_weylGroup _ (inv_mem hw₁)
  have key : conjAut f₁ (gH σ) * (gK σ)⁻¹ ∈ pK.rootDatum.weylGroup := by
    rw [h4, h5, map_mul, h2]
    have hg : ∀ (c : pK.rootDatum.Aut), w₁ * (c * gK σ) * w₁⁻¹ * (gK σ)⁻¹ =
        w₁ * c * (gK σ * w₁⁻¹ * (gK σ)⁻¹) := fun c => by group
    rw [hg]
    exact mul_mem (mul_mem hw₁ hY) hc
  refine Elliptic.DualRealization.comp_eq_comp_of_weyl pH pK f₁ hb (hbH σ) (hbK σ) key ?_
  rw [comp_eq_conjAut_comp f₁ (gH σ), inv_mul_cancel_right]

end Based

section Pairs

open GeometricRoot

variable {F : Type u} [Field F]

/-- The root-coroot pairs of a maximal torus are those of any one of its root data over the
algebraic closure: the coroot of a root does not depend on the datum. -/
theorem mem_pairs_iff {K : GroupScheme (Spec (CommRingCat.of F))} (hK : IsConnectedReductive K)
    {U : CommGroupScheme (Spec (CommRingCat.of F))} (j : U.toGrp ⟶ K)
    (hs : IsSplitTorus (geometric U).toGrp)
    (hm : IsMaximalTorus (T := geometric U)
      ((GroupScheme.baseChange (toAlgebraicClosure F)).map j))
    [IsAffineHom (overClosure K).X.hom]
    {J : Type u} [Finite J] {P : RootDatum J (Ch U) (Adelic.X U)}
    (hP : IsRootDatumOf (T := geometric U)
      ((GroupScheme.baseChange (toAlgebraicClosure F)).map j) P)
    (p : Ch U × Adelic.X U) :
    p ∈ pairs hK j ↔ ∃ c, (P.root c, P.coroot c) = p := by
  constructor
  · rintro ⟨J', _, Q, hQ, a, rfl⟩
    have := hK.smooth
    have := hK.isAffineHom
    have : LocallyOfFiniteType (overClosure K).X.hom := by
      change LocallyOfFiniteType (Limits.pullback.snd K.X.hom (toAlgebraicClosure F))
      infer_instance
    have : IsClosedImmersion
        ((GroupScheme.baseChange (toAlgebraicClosure F)).map j).hom.hom.left := hm.2.1
    have : Mono ((GroupScheme.baseChange (toAlgebraicClosure F)).map j).hom.hom.left :=
      hm.2.1.mono
    have : Finite (weylImage (T := geometric U)
        ((GroupScheme.baseChange (toAlgebraicClosure F)).map j)) :=
      splitTorusWeylImageFinite (AlgebraicClosure F) (overClosure K) (geometric U) hs
        ((GroupScheme.baseChange (toAlgebraicClosure F)).map j) hm.2.1
    have hr : Q.root a ∈ Set.range P.root := by
      rw [hP.2.1, ← hQ.2.1]
      exact Set.mem_range_self a
    obtain ⟨c, hc⟩ := hr
    exact ⟨c, Prod.ext hc (IsRootDatumOf.coroot_eq_of_comp_of_mono_of_finite_weylImage _ _
      (𝟙 _) (Category.comp_id _) hP hQ hc)⟩
  · rintro ⟨c, rfl⟩
    exact ⟨J, inferInstance, P, hP, c, rfl⟩

end Pairs

section Transport

variable {k : Type u} [Field k] {T T' : CommGroupScheme (Spec (CommRingCat.of k))}
  {J J' : Type u}
  {P : RootDatum J (characterLattice T) (cocharacterLattice T)}
  {P' : RootDatum J' (characterLattice T') (cocharacterLattice T')}

/-- An isomorphism of tori matching the root-coroot pairs of two root data on their actual
lattices induces an equivalence of the root data, acting on characters by pullback. -/
theorem exists_equiv_of_pairs (hP : P.toLinearMap = latticePairing T)
    (hP' : P'.toLinearMap = latticePairing T') (e : T ≅ T')
    (h : ∀ (χ : characterLattice T) (ν : cocharacterLattice T),
      (∃ a, (P.root a, P.coroot a) = (χ, ν)) ↔
        ∃ c, (P'.root c, P'.coroot c) = (e.inv ≫ χ, ν ≫ e.hom)) :
    ∃ E : RootPairing.Equiv P P', ∀ χ, E.weightMap χ = e.inv ≫ χ := by
  have hmap : ∀ a, ∃ c, P'.root c = e.inv ≫ P.root a ∧ P'.coroot c = P.coroot a ≫ e.hom := by
    intro a
    obtain ⟨c, hc⟩ := (h _ _).1 ⟨a, rfl⟩
    exact ⟨c, (Prod.ext_iff.1 hc).1, (Prod.ext_iff.1 hc).2⟩
  have hinj : Function.Injective (fun χ : characterLattice T => e.inv ≫ χ) := by
    intro χ ψ hχψ
    simpa using congrArg (fun x => e.hom ≫ x) hχψ
  have hroot : Set.BijOn (fun χ : characterLattice T => e.inv ≫ χ)
      (Set.range P.root) (Set.range P'.root) := by
    refine ⟨?_, hinj.injOn, ?_⟩
    · rintro _ ⟨a, rfl⟩
      obtain ⟨c, hc, -⟩ := hmap a
      exact ⟨c, hc⟩
    · rintro _ ⟨c, rfl⟩
      obtain ⟨a, ha⟩ := (h (e.hom ≫ P'.root c) (P'.coroot c ≫ e.inv)).2 ⟨c, by simp⟩
      refine ⟨P.root a, ⟨a, rfl⟩, ?_⟩
      change e.inv ≫ P.root a = P'.root c
      have hra : P.root a = e.hom ≫ P'.root c := congrArg Prod.fst ha
      rw [hra]
      simp
  have hcoroot : ∀ (c : J') (a : J), e.inv ≫ P.root a = P'.root c →
      P'.coroot c ≫ e.inv = P.coroot a := by
    intro c a hca
    obtain ⟨c', hc', hc''⟩ := hmap a
    have hcc : c = c' := P'.root.injective (hca.symm.trans hc'.symm)
    subst hcc
    rw [hc'']
    simp
  refine ⟨{
      toHom := RootDatumHom.ofRootCoroot P' P e.inv hP' hP hroot hcoroot
      bijective_weightMap := ?_
      bijective_coweightMap := ?_ }, fun χ => rfl⟩
  · refine Function.bijective_iff_has_inverse.mpr ⟨fun χ => e.hom ≫ χ, fun χ => ?_, fun χ => ?_⟩
    · change e.hom ≫ e.inv ≫ χ = χ
      simp
    · change e.inv ≫ e.hom ≫ χ = χ
      simp
  · refine Function.bijective_iff_has_inverse.mpr ⟨fun ν => ν ≫ e.hom, fun ν => ?_, fun ν => ?_⟩
    · change (ν ≫ e.inv) ≫ e.hom = ν
      simp
    · change (ν ≫ e.hom) ≫ e.inv = ν
      simp

end Transport

section Discrepancy

open GeometricRoot

variable {F : Type u} [Field F] {S U : CommGroupScheme (Spec (CommRingCat.of F))}

/-- If the Galois discrepancy of `w` lies in the Weyl group of the pairs of a root datum
`P_U`, then the Galois actions on `P_U` and on `P_S`, transported along the equivalence
`E₀` induced by `e`, differ by an element of the Weyl group of `P_U`. -/
theorem galois_mul_inv_mem_weylGroup (hU : IsTorus U.toGrp) {J_S J_U : Type u}
    {P_S : RootDatum J_S (Ch S) (Adelic.X S)} {P_U : RootDatum J_U (Ch U) (Adelic.X U)}
    (hPU : P_U.toLinearMap = latticePairing (geometric U))
    (w : Adelic.Points S (AlgebraicClosure F) ≃* Adelic.Points U (AlgebraicClosure F))
    (e : geometric S ≅ geometric U)
    (hw : ∀ a, TorusResolution.atGeom (CommGroupScheme.groupHom e.hom) a = w a)
    (R : Pairs U) (hR : ∀ p ∈ R, ∃ c, (P_U.root c, P_U.coroot c) = p)
    (E₀ : RootPairing.Equiv P_S P_U) (hE : ∀ χ, E₀.weightMap χ = e.inv ≫ χ)
    (gS : Gal F → P_S.Aut) (gU : Gal F → P_U.Aut)
    (hgS : ∀ σ χ, (gS σ).weightMap χ =
      characterLattice.galoisRepresentation F (AlgebraicClosure F) S σ χ)
    (hgU : ∀ σ χ, (gU σ).weightMap χ =
      characterLattice.galoisRepresentation F (AlgebraicClosure F) U σ χ)
    (σ : Gal F) (hd : discrepancy w σ ∈ weyl R) :
    gU σ * (conjAut E₀ (gS σ))⁻¹ ∈ P_U.weylGroup := by
  obtain ⟨ω, hω, hωev⟩ := weyl_le_weylPoints P_U hPU R hR hd
  obtain ⟨Ω, hΩ, rfl⟩ := Subgroup.mem_map.1 hω
  have hΩχ : ∀ χ, Ω.weightMap χ =
      characterLattice.galoisRepresentation F (AlgebraicClosure F) U σ
        (e.inv ≫ characterLattice.galoisRepresentation F (AlgebraicClosure F) S σ⁻¹
          (e.hom ≫ χ)) := by
    intro χ
    refine ev_injective hU fun b => ?_
    rw [← ev_discrepancy w e hw σ χ b, hωev]
    rfl
  have hE' : ∀ χ, E₀.weightEquiv.symm χ = e.hom ≫ χ := by
    intro χ
    apply E₀.weightEquiv.injective
    rw [LinearEquiv.apply_symm_apply]
    change χ = E₀.weightMap (e.hom ≫ χ)
    rw [hE]
    simp
  have hmul : gU σ = Ω * conjAut E₀ (gS σ) := by
    apply equiv_ext_of_weightMap
    intro χ
    change _ = Ω.weightMap ((conjAut E₀ (gS σ)).weightMap χ)
    have hEe : ∀ χ, E₀.weightEquiv χ = e.inv ≫ χ := hE
    have hgSe : ∀ χ, (gS σ).weightEquiv χ =
        characterLattice.galoisRepresentation F (AlgebraicClosure F) S σ χ := hgS σ
    rw [conjAut_weightMap, hE', hΩχ, hgU, hEe, hgSe, Iso.hom_inv_id_assoc,
      Representation.inv_self_apply, Iso.inv_hom_id_assoc]
  rw [hmul, mul_inv_cancel_right]
  exact hΩ

end Discrepancy

section Points

open GeometricRoot

variable {F : Type u} [Field F]

theorem atGeom_innerIso {K : GroupScheme (Spec (CommRingCat.of F))}
    (y : rationalPoints (overClosure K)) (g : Geom K) :
    TorusResolution.atGeom ((overClosure K).innerIso y).hom g =
      geomEquiv K y * g * (geomEquiv K y)⁻¹ := by
  have h := InnerFormTransport.geomIso_innerIso (geomEquiv K y) g
  rw [MulEquiv.symm_apply_apply] at h
  exact h

/-- A geometric identity of torus embeddings, up to an inner automorphism, gives the
conjugacy of the geometric points. -/
theorem onPoints_eq_of_comp_eq {H K : GroupScheme (Spec (CommRingCat.of F))}
    {S U : CommGroupScheme (Spec (CommRingCat.of F))} (i : S.toGrp ⟶ H) (j : U.toGrp ⟶ K)
    (w : Adelic.Points S (AlgebraicClosure F) ≃* Adelic.Points U (AlgebraicClosure F))
    (e : geometric S ≅ geometric U)
    (hw : ∀ a, TorusResolution.atGeom (CommGroupScheme.groupHom e.hom) a = w a)
    (f : H ⟶ K) (y : rationalPoints (overClosure K))
    (h : (GroupScheme.baseChange (toAlgebraicClosure F)).map i ≫
        (GroupScheme.baseChange (toAlgebraicClosure F)).map f =
      CommGroupScheme.groupHom e.hom ≫ (GroupScheme.baseChange (toAlgebraicClosure F)).map j ≫
        ((overClosure K).innerIso y).hom)
    (a : Adelic.Points S (AlgebraicClosure F)) :
    onPoints f (onPoints i a) = geomEquiv K y * onPoints j (w a) * (geomEquiv K y)⁻¹ := by
  rw [WeylPoints.onPoints_eq_atGeom, WeylPoints.onPoints_eq_atGeom, ← WeylPoints.atGeom_comp',
    h, WeylPoints.atGeom_comp', WeylPoints.atGeom_comp', hw, ← WeylPoints.onPoints_eq_atGeom,
    atGeom_innerIso]

end Points

section Conjugation

variable {B : Scheme.{u}} {H K : GroupScheme B} {S U TH TK : CommGroupScheme B}

theorem groupHom_comp {A C D : CommGroupScheme B} (f : A ⟶ C) (g : C ⟶ D) :
    CommGroupScheme.groupHom (f ≫ g) =
      CommGroupScheme.groupHom f ≫ CommGroupScheme.groupHom g :=
  rfl

/-- Assemble the conjugations of the tori into a single identity of embeddings. If `gH`
conjugates `ιS` onto `ιH`, `gK` conjugates `ιU` onto `ιK`, `n` normalizes `ιK` through
`θ`, and `f` carries `ιH` to `ιK` through `φH.inv ≫ e.hom ≫ φK.hom ≫ θ.hom`, then `ιS ≫ f` is `e.hom ≫ ιU`
followed by an inner automorphism. -/
theorem comp_eq_of_conj (ιS : S.toGrp ⟶ H) (ιH : TH.toGrp ⟶ H) (ιU : U.toGrp ⟶ K)
    (ιK : TK.toGrp ⟶ K) (f : H ⟶ K) (gH : Over.mk (𝟙 B) ⟶ H.X)
    (gK n : Over.mk (𝟙 B) ⟶ K.X) (φH : S ≅ TH) (φK : U ≅ TK) (θ : TK ≅ TK) (e : S ≅ U)
    (τ : TH ⟶ TK)
    (hgH : ιS ≫ (H.innerIso gH).hom = CommGroupScheme.groupHom φH.hom ≫ ιH)
    (hgK : ιU ≫ (K.innerIso gK).hom = CommGroupScheme.groupHom φK.hom ≫ ιK)
    (hn : ιK ≫ (K.innerIso n).hom = CommGroupScheme.groupHom θ.hom ≫ ιK)
    (hsq : ιH ≫ f = CommGroupScheme.groupHom τ ≫ ιK)
    (hτ : τ = φH.inv ≫ e.hom ≫ φK.hom ≫ θ.hom) :
    ιS ≫ f = CommGroupScheme.groupHom e.hom ≫ ιU ≫
      (K.innerIso ((gH⁻¹ ≫ f.hom.hom) * n * gK)).hom := by
  have h1 : ιS = CommGroupScheme.groupHom φH.hom ≫ ιH ≫ (H.innerIso gH⁻¹).hom := by
    rw [innerIso_inv_hom, ← Category.assoc, ← hgH, Category.assoc, Iso.hom_inv_id,
      Category.comp_id]
  have h2 : CommGroupScheme.groupHom φH.hom ≫ CommGroupScheme.groupHom τ =
      CommGroupScheme.groupHom e.hom ≫ CommGroupScheme.groupHom φK.hom ≫
        CommGroupScheme.groupHom θ.hom := by
    rw [← groupHom_comp, hτ, Iso.hom_inv_id_assoc, groupHom_comp, groupHom_comp]
  rw [h1, innerIso_mul_hom, innerIso_mul_hom, Category.assoc, Category.assoc,
    innerIso_hom_comp, ← Category.assoc ιH, hsq, Category.assoc, ← Category.assoc
      (CommGroupScheme.groupHom φH.hom), h2]
  simp only [Category.assoc]
  rw [← reassoc_of% hn, ← reassoc_of% hgK]

end Conjugation

end WeylComparison

set_option maxHeartbeats 1600000 in
open WeylComparison GeometricRoot StarActionIndependence in
/-- Quasi-split groups with maximal tori identified over the algebraic closure compatibly with
the root-coroot pairs, and with the Galois actions up to the Weyl group, are isomorphic over
`F` compatibly with the tori up to geometric conjugacy. -/
theorem weylComparison : WeylComparisonStatement.{u} := by
  intro F _ _ H K hH hK S U i j hi hj w e hw hpairs hdisc
  have hHc := hH.isConnectedReductive
  have hKc := hK.isConnectedReductive
  have := hHc.isAffineHom
  have := hKc.isAffineHom
  have := hHc.smooth
  have := hKc.smooth
  have : LocallyOfFiniteType H.X.hom := inferInstance
  have : LocallyOfFiniteType K.X.hom := inferInstance
  have : IsAffineHom (overClosure H).X.hom := by
    change IsAffineHom (Limits.pullback.snd H.X.hom (toAlgebraicClosure F))
    infer_instance
  have : IsAffineHom (overClosure K).X.hom := by
    change IsAffineHom (Limits.pullback.snd K.X.hom (toAlgebraicClosure F))
    infer_instance
  let dS := GaloisPinningData.ofSplittingField hHc S i hi (AlgebraicClosure F)
    (Elliptic.DualRealization.isSplitTorus_algebraicClosure S hi.1)
  let dU := GaloisPinningData.ofSplittingField hKc U j hj (AlgebraicClosure F)
    (Elliptic.DualRealization.isSplitTorus_algebraicClosure U hj.1)
  obtain ⟨dH, -, hbH⟩ := Elliptic.DualRealization.exists_basedPinning hH
  obtain ⟨dK, -, hbK⟩ := Elliptic.DualRealization.exists_basedPinning hK
  obtain ⟨gH, φH, eH, hgH, heH, -, hsH⟩ :=
    StarActionIndependence.starActionIndependence F (AlgebraicClosure F) H dS dH
  obtain ⟨gK, φK, eK, hgK, heK, -, hsK⟩ :=
    StarActionIndependence.starActionIndependence F (AlgebraicClosure F) K dU dK
  have hRS : ∀ p, p ∈ pairs hHc i ↔ ∃ c, (dS.toSplitPinning.rootDatum.root c,
      dS.toSplitPinning.rootDatum.coroot c) = p :=
    mem_pairs_iff hHc i dS.isSplitTorus dS.isMaximalTorus (P := dS.toSplitPinning.rootDatum)
      dS.toSplitPinning.isRootDatum
  have hRU : ∀ p, p ∈ pairs hKc j ↔ ∃ c, (dU.toSplitPinning.rootDatum.root c,
      dU.toSplitPinning.rootDatum.coroot c) = p :=
    mem_pairs_iff hKc j dU.isSplitTorus dU.isMaximalTorus (P := dU.toSplitPinning.rootDatum)
      dU.toSplitPinning.isRootDatum
  obtain ⟨E₀, hE₀⟩ := exists_equiv_of_pairs (P := dS.toSplitPinning.rootDatum)
    (P' := dU.toSplitPinning.rootDatum)
    dS.toSplitPinning.isRootDatum.1 dU.toSplitPinning.isRootDatum.1 e
    (fun χ ν => (hRS (χ, ν)).symm.trans ((hpairs (χ, ν)).trans (hRU _)))
  have hSU : ∀ σ, dU.galoisAction σ * (conjAut E₀ (dS.galoisAction σ))⁻¹ ∈
      dU.toSplitPinning.rootDatum.weylGroup := fun σ =>
    galois_mul_inv_mem_weylGroup hj.1 dU.toSplitPinning.isRootDatum.1 w e hw (pairs hKc j)
      (fun p hp => (hRU p).1 hp) E₀ hE₀ dS.galoisAction dU.galoisAction
      (galoisAction_weightMap_apply dS) (galoisAction_weightMap_apply dU) σ (hdisc σ)
  obtain ⟨w₁, hw₁, hb₁, hc₁⟩ := exists_based_intertwining dH.toSplitPinning dK.toSplitPinning
    eH eK E₀ dS.galoisAction (fun σ => (dS.starAction σ).val) dU.galoisAction
    (fun σ => (dU.starAction σ).val) dH.galoisAction dK.galoisAction
    (fun σ => by rw [hsH σ, dH.starAction_eq_galoisAction σ (hbH σ)])
    (fun σ => by rw [hsK σ, dK.starAction_eq_galoisAction σ (hbK σ)])
    dS.starAction_mul_galoisAction_inv_mem dU.starAction_mul_galoisAction_inv_mem hSU hbH hbK
  obtain ⟨fH, τ, hsq, hτ⟩ := Langlands.GroupScheme.quasiSplitPinnedRealization F
    (AlgebraicClosure F) H K dH dK hbH _ hb₁ hc₁
  have : IsClosedImmersion dK.toSplitPinning.inclusion.hom.hom.left :=
    dK.toSplitPinning.isMaximalTorus.2.1
  have hW := (Langlands.GroupScheme.weylGroup (AlgebraicClosure F) _
    dK.toSplitPinning.isConnectedReductive dK.toSplitPinning.torus dK.toSplitPinning.isSplitTorus
    dK.toSplitPinning.inclusion dK.toSplitPinning.isMaximalTorus dK.toSplitPinning.rootIndex
    dK.toSplitPinning.rootDatum dK.toSplitPinning.isRootDatum).1
  have hwi : RootPairing.Equiv.weightHom dK.toSplitPinning.rootDatum w₁ ∈
      weylImage dK.toSplitPinning.inclusion := by
    rw [hW]
    exact Subgroup.mem_map_of_mem _ hw₁
  obtain ⟨n, hn⟩ := MonoidHom.mem_range.1 hwi
  have hθ := isNormalizingPoint_normalizingAut dK.toSplitPinning.inclusion n
  have hθχ : ∀ χ, w₁.weightMap χ = (normalizingAut dK.toSplitPinning.inclusion n).inv ≫ χ :=
    fun χ => (DFunLike.congr_fun hn χ).symm
  let θ := normalizingAut dK.toSplitPinning.inclusion n
  let eT : dS.toSplitPinning.torus ≅ dU.toSplitPinning.torus := e
  let κ : dH.toSplitPinning.torus ≅ dK.toSplitPinning.torus := φH.symm ≪≫ eT ≪≫ φK ≪≫ θ
  have hκchar : (characterLattice.congr κ).toIntLinearEquiv =
      (w₁.comp (eK.comp (E₀.comp (RootPairing.Equiv.symm _ _ eH)))).weightEquiv := by
    ext χ
    have h1 : eH.weightEquiv.symm χ = φH.hom ≫ χ := by
      rw [LinearEquiv.symm_apply_eq]
      change χ = eH.weightMap (φH.hom ≫ χ)
      rw [congrFun heH, characterLattice.congr_apply, Iso.inv_hom_id_assoc]
    change κ.inv ≫ χ = w₁.weightMap (eK.weightMap (E₀.weightMap (eH.weightEquiv.symm χ)))
    rw [h1, hE₀, congrFun heK, characterLattice.congr_apply, hθχ]
    simp only [κ, eT, θ, Iso.trans_inv, Iso.symm_inv, Category.assoc]
  have hcoch := SplitPinning.cocharacter_congr_eq_of_character_congr dH.toSplitPinning
    dK.toSplitPinning _ κ hκchar
  have hτκ : ((CommGroupScheme.baseChange (algebraBaseMap F (AlgebraicClosure F))).mapIso
      τ).hom = κ.hom := by
    apply IsSplitTorus.hom_ext_of_cocharacters_over_field dH.toSplitPinning.isSplitTorus
    intro ν
    exact DFunLike.congr_fun (hτ.trans hcoch.symm) ν
  have hsq' : dH.toSplitPinning.inclusion ≫
      (GroupScheme.baseChange (algebraBaseMap F (AlgebraicClosure F))).map fH.hom =
      CommGroupScheme.groupHom κ.hom ≫ dK.toSplitPinning.inclusion := by
    have h := congrArg (GroupScheme.baseChange (algebraBaseMap F (AlgebraicClosure F))).map hsq
    rw [Functor.map_comp, Functor.map_comp] at h
    rw [← hτκ]
    exact h
  have hmor := comp_eq_of_conj dS.toSplitPinning.inclusion dH.toSplitPinning.inclusion
    dU.toSplitPinning.inclusion dK.toSplitPinning.inclusion
    ((GroupScheme.baseChange (algebraBaseMap F (AlgebraicClosure F))).map fH.hom)
    gH gK n.val φH φK θ eT κ.hom hgH hgK hθ hsq' rfl
  exact ⟨fH, _, onPoints_eq_of_comp_eq i j w e hw fH.hom _ hmor⟩

end Langlands.Stabilization.TwistedElliptic
