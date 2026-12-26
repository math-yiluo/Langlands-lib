import Langlands.Stabilization.TwistedElliptic.RestrictionComparison
import Langlands.Stabilization.TwistedElliptic.CriterionAdelic
import Langlands.GroupScheme.Absolute.MaximalTorusCentralizerProof
import Langlands.GroupScheme.Rational.CharacterLine
import Langlands.GroupScheme.Rational.LeviFactorization
import Langlands.GroupScheme.Rational.SplitComponentProof
import Langlands.GroupScheme.Rational.CharacterRestrictionProof
import Langlands.GroupScheme.Torus.LatticeBaseInvariants

/-! # Comparing the two groups of rational characters on the marked torus -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj NumberField NumberField.AdeleRing

namespace Langlands.Stabilization.TwistedElliptic.MarkedCharacters

open GroupScheme Global Global.AdelicGroupPoints Adelic

universe u

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {F : Type u} [Field F] {G : GroupScheme (Spec (CommRingCat.of F))}
  {θ : G ≅ G} {L : QuasiSplitChart F}

/-- It suffices to restrict to a subgroup containing the scheme centre.
The split component already detects rational characters. -/
theorem injective_of_center (hG : IsConnectedReductive G)
    {S : GroupScheme (Spec (CommRingCat.of F))} (t : S ⟶ G)
    (hc : center G ≤ SubgroupFunctor.range t) :
    Function.Injective (characterRestrict t) := by
  obtain ⟨A,i,hi⟩ := (splitComponentStatement F G hG).1
  intro χ ψ he
  apply (characterRestriction F G hG A i hi).1
  apply rationalCharacters.ext_characterEval
  intro V x
  obtain ⟨y,hy⟩ := SubgroupFunctor.mem_range.mp (hc V (hi.1.2 V x))
  rw [characterEval_characterRestrict, characterEval_characterRestrict, ← hy,
    ← characterEval_characterRestrict, ← characterEval_characterRestrict, he]

variable [NumberField F] (A : EllipticEndoscopy L) (D : TwistedInnerForm θ L)

abbrev Fixed (θ : G ≅ G) := LinearMap.ker ((twistOnCharacters θ).toLinearMap - 1)

abbrev Lattice := rationalCharacters (overClosure A.E.torus.R.T.toGrp)

/-- Pull back first along the endoscopic inclusion and the coinvariant quotient,
then extend scalars. -/
def endoscopic : rationalCharacters A.M.group →+ Lattice A :=
  (rationalCharacters.baseChange (toAlgebraicClosure F)).comp
    (characterRestrict (A.E.torus.norm ≫ A.H.i))

/-- Extend scalars, transport by the inner twist, then restrict to the
original marked torus. -/
def ambient : Fixed θ →+ Lattice A :=
  (characterRestrict ((GroupScheme.baseChange (toAlgebraicClosure F)).map A.E.torus.R.t ≫
    D.groupIso.inv)).comp ((rationalCharacters.baseChange (toAlgebraicClosure F)).comp
      (Fixed θ).subtype.toAddMonoidHom)

theorem endoscopic_injective : Function.Injective (endoscopic A) := by
  have h := injective_of_center A.M.reductive A.H.i (by
    rw [← maximalTorusCentralizer _ _ A.M.reductive _ A.H.i A.H.maximal]
    exact center_le_torusCentralizer _)
  let _ := A.E.torus.quotient.1
  let _ := A.E.torus.quotient.2.1
  let _ := A.E.torus.quotient.2.2.1
  let _ : Epi A.E.torus.norm.hom.hom.left := Flat.epi_of_flat_of_surjective _
  have hq := characterRestrict_injective_of_scheme_epi A.E.torus.norm
  rw [endoscopic, characterRestrict_comp, AddMonoidHom.coe_comp, AddMonoidHom.coe_comp]
  exact (rationalCharacters.algebraBaseChange_injective F (AlgebraicClosure F)
    A.E.torus.R.T.toGrp).comp (hq.comp h)

theorem ambient_injective : Function.Injective (ambient A D) := by
  have h := injective_of_center L.reductiveClosure
    ((GroupScheme.baseChange (toAlgebraicClosure F)).map A.E.torus.R.t) (by
      obtain ⟨P,hP⟩ := A.E.torus.admissible.2
      rw [hP, ← maximalTorusCentralizer _ _ L.reductiveClosure _ P.t P.pair.2.1]
      exact center_le_torusCentralizer _)
  intro χ ψ he
  simp only [ambient, characterRestrict_comp, AddMonoidHom.comp_apply] at he
  have H := congrArg (characterRestrict D.groupIso.hom) (h he)
  simp only [← AddMonoidHom.comp_apply (characterRestrict D.groupIso.hom)
    (characterRestrict D.groupIso.inv), ← characterRestrict_comp, D.groupIso.hom_inv_id,
    characterRestrict_id] at H
  exact Subtype.ext (rationalCharacters.algebraBaseChange_injective F (AlgebraicClosure F) G H)

private def isoOfRanges {X Y Z : Type*} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
    (f : X →+ Z) (g : Y →+ Z) (hf : Function.Injective f) (hg : Function.Injective g)
    (h : f.range = g.range) : X ≃+ Y :=
  (AddMonoidHom.ofInjective hf).trans
    ((AddEquiv.addSubgroupCongr h).trans (AddMonoidHom.ofInjective hg).symm)

def transport (h : (endoscopic A).range = (ambient A D).range) :
    rationalCharacters A.M.group ≃+ Fixed θ :=
  isoOfRanges _ _ (endoscopic_injective A) (ambient_injective A D) h

theorem transport_spec (h : (endoscopic A).range = (ambient A D).range)
    (χ : rationalCharacters A.M.group) :
    endoscopic A χ = ambient A D (transport A D h χ) := by
  let g := AddMonoidHom.ofInjective (ambient_injective A D)
  exact congrArg Subtype.val (g.apply_symm_apply
    ((AddEquiv.addSubgroupCongr h) (AddMonoidHom.ofInjective (endoscopic_injective A) χ))).symm

private theorem character_eq {H : GroupScheme (Spec (CommRingCat.of F))}
    (χ : rationalCharacters H) (ψ : rationalCharacters G)
    (y : AdelicGroupPoints F H) (x : AdelicGroupPoints F G)
    (he : wideMap χ.toMul (extend H y) = wideMap ψ.toMul (extend G x)) :
    character F H χ.toMul y = character F G ψ.toMul x := by
  let f : 𝔸[F] →ₐ[F] GeomAdeles F := Algebra.TensorProduct.includeRight
  have hf : Function.Injective f :=
    Algebra.TensorProduct.includeRight_injective (algebraMap F (AlgebraicClosure F)).injective
  have hv := congrArg (Gm.affineUnitsEquiv (CommRingCat.of F) (CommAlgCat.of F (GeomAdeles F))) he
  change characterUnits F H χ.toMul _ (H.affinePointMap (CommAlgCat.ofHom f) y) =
    characterUnits F G ψ.toMul _ (G.affinePointMap (CommAlgCat.ofHom f) x) at hv
  rw [characterUnits_naturality, characterUnits_naturality] at hv
  exact Units.ext (hf (congrArg Units.val hv))

private abbrev overAdeles (H : GroupScheme (Spec (CommRingCat.of F))) :=
  Lie.affineBaseChangeEquiv F (AlgebraicClosure F) H (GeomAdeles F)

private theorem geometric_map {H : GroupScheme (Spec (CommRingCat.of F))}
    (f : G ⟶ H) (x : WidePoints G) :
    (overAdeles H).symm (wideMap f x) =
      (overAdeles G).symm x ≫ ((GroupScheme.baseChange (toAlgebraicClosure F)).map f).hom.hom := by
  apply (overAdeles H).injective
  rw [MulEquiv.apply_symm_apply]
  unfold overAdeles
  erw [Lie.affineBaseChangeEquiv_target, MulEquiv.apply_symm_apply]
  rfl

variable {A D} {ha : EndoscopicAutomorphismStatement.{u}} (m : A.Measures D ha)

private theorem character_of_lift
    {S H : GroupScheme (Spec (CommRingCat.of F))} (i : S ⟶ L.group) (q : S ⟶ H)
    (χ : rationalCharacters H) (ψ : rationalCharacters G)
    (he : rationalCharacters.baseChange (toAlgebraicClosure F) (characterRestrict q χ) =
      characterRestrict ((GroupScheme.baseChange (toAlgebraicClosure F)).map i ≫ D.groupIso.inv)
        (rationalCharacters.baseChange (toAlgebraicClosure F) ψ))
    (x : AdelicGroupPoints F G) (y : AdelicGroupPoints F H) (t : WidePoints S)
    (ht : wideMap i t = D.linearPart x) (hn : wideMap q t = extend H y) :
    character F H χ.toMul y = character F G ψ.toMul x := by
  rw [TwistedInnerForm.linearPart, TwistedInnerForm.phiAdelic_eq, mul_inv_cancel_right,
    TwistedInnerForm.psiAdelic_apply] at ht
  have ht' := congrArg (overAdeles L.group).symm ht
  rw [geometric_map, overAdeles, MulEquiv.symm_apply_apply] at ht'
  have hχ := congrArg Additive.toMul he
  simp only [characterRestrict_apply, rationalCharacters.baseChange_toMul, Functor.map_comp,
    ← Category.assoc] at hχ
  have eχ := (cancel_mono (Gm.baseChangeIso (toAlgebraicClosure F)).hom).mp hχ
  rw [Category.assoc _ D.groupIso.inv] at eχ
  apply character_eq
  apply (overAdeles (Gm (Spec (CommRingCat.of F))).toGrp).symm.injective
  rw [← hn, geometric_map, geometric_map, geometric_map]
  have e := congrArg (fun f => f.hom.hom) eχ
  simp only [Grp.comp_hom_hom] at e
  unfold overAdeles
  rw [Category.assoc, e, ← Category.assoc, ht', Category.assoc, ← Category.assoc
    D.groupIso.hom.hom.hom, ← Grp.comp_hom_hom D.groupIso.hom D.groupIso.inv,
    D.groupIso.hom_inv_id, Grp.id_hom_hom, Category.id_comp]

/-- Equality as characters on the marked torus implies equality of ideles
on corresponding split points, even for an inner form. -/
theorem character_conorm (χ : rationalCharacters A.M.group) (ψ : Fixed θ)
    (he : endoscopic A χ = ambient A D ψ) (z : positiveTwistedCentre θ) :
    character F A.M.group χ.toMul (m.n z).val = character F G ψ.val.toMul z.val := by
  obtain ⟨t, ht, hn⟩ := m.conorm z
  exact character_of_lift (D := D) A.E.torus.R.t (A.E.torus.norm ≫ A.H.i)
    χ ψ.val he z.val (m.n z).val t ht hn

theorem log_conorm (χ : rationalCharacters A.M.group) (ψ : Fixed θ)
    (he : endoscopic A χ = ambient A D ψ) (z : positiveTwistedCentre θ) :
    characterLog F A.M.group (m.n z).val χ = characterLog F G z.val ψ.val := by
  exact congrArg (fun a => Real.log ((IdeleAbsoluteValue.full F a).val : ℝ))
    (character_conorm m χ ψ he z)

def identification (h : (endoscopic A).range = (ambient A D).range) :
    ConormIdentification m where
  chars := transport A D h
  logs z χ := log_conorm m χ _ (transport_spec A D h χ) z

end Langlands.Stabilization.TwistedElliptic.MarkedCharacters
