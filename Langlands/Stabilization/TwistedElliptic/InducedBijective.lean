import Langlands.Stabilization.TwistedElliptic.InducedTransport
import Langlands.Stabilization.TwistedElliptic.TransportBijective

/-! # Transports induced by alignments are bijective on classes -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Global Adelic GaloisH1

universe u

namespace TorusResolution

variable {F : Type u} [Field F] [NumberField F]
  {G H K : GroupScheme (Spec (CommRingCat.of F))}

theorem atWide_comp (h : overClosure G ⟶ overClosure H) (h' : overClosure H ⟶ overClosure K)
    (x : WidePoints G) : atWide (h ≫ h') x = atWide h' (atWide h x) := by
  simp only [atWide, MulEquiv.symm_apply_apply, Grp.comp_hom_hom, Category.assoc]

theorem atWide_id (x : WidePoints G) : atWide (𝟙 (overClosure G)) x = x := by
  simp only [atWide, Grp.id_hom_hom, Category.comp_id, MulEquiv.apply_symm_apply]

theorem atWide_diagonal (h : overClosure G ⟶ overClosure H) (x : Geom G) :
    atWide h (diagonal G x) = diagonal H
      (Lie.affineBaseChangeEquiv F (AlgebraicClosure F) H (AlgebraicClosure F)
        ((Lie.affineBaseChangeEquiv F (AlgebraicClosure F) G (AlgebraicClosure F)).symm x ≫
          h.hom.hom)) := by
  obtain ⟨y, rfl⟩ :=
    (Lie.affineBaseChangeEquiv F (AlgebraicClosure F) G (AlgebraicClosure F)).surjective x
  rw [MulEquiv.symm_apply_apply]
  let incl : AlgebraicClosure F →ₐ[AlgebraicClosure F] GeomAdeles F :=
    Algebra.TensorProduct.includeLeft
  have hG := Lie.affineBaseChangeEquiv_naturality F (AlgebraicClosure F) G incl y
  have hH := Lie.affineBaseChangeEquiv_naturality F (AlgebraicClosure F) H incl
    (y ≫ h.hom.hom)
  change atWide h (Lie.affineMap G (incl.restrictScalars F) _) =
    Lie.affineMap H (incl.restrictScalars F) _
  rw [← hG, ← hH]
  simp only [atWide, MulEquiv.symm_apply_apply, Lie.affineMap_apply, Category.assoc]

theorem atWide_diagonal_mem (h : overClosure G ⟶ overClosure H) (x : Geom G) :
    atWide h (diagonal G x) ∈ (diagonal H).range :=
  ⟨_, (atWide_diagonal h x).symm⟩

/-- A homomorphism of adelic class groups that lifts the evaluation of a
geometric isomorphism of tori is bijective. -/
theorem classes_bijective {T T' : CommGroupScheme (Spec (CommRingCat.of F))}
    (e : overClosure T.toGrp ≅ overClosure T'.toGrp) (f : Classes T →* Classes T')
    (hf : ∀ x, f (proj T x) = proj T' (atWide e.hom x)) : Function.Bijective f := by
  constructor
  · rw [injective_iff_map_eq_one]
    intro w hw
    induction w using QuotientGroup.induction_on with
    | H x =>
    change f (proj T x) = 1 at hw
    rw [hf] at hw
    obtain ⟨d, hd⟩ := (QuotientGroup.eq_one_iff _).mp hw
    have hx : x = atWide e.inv (atWide e.hom x) := by
      rw [← atWide_comp, e.hom_inv_id, atWide_id]
    change proj T x = 1
    refine (QuotientGroup.eq_one_iff _).mpr ?_
    rw [hx, ← hd]
    exact atWide_diagonal_mem e.inv d
  · intro w
    induction w using QuotientGroup.induction_on with
    | H y =>
    refine ⟨proj T (atWide e.inv y), ?_⟩
    rw [hf, ← atWide_comp, e.inv_hom_id, atWide_id]
    rfl

end TorusResolution

namespace ThreeTori

open TorusResolution

variable {F : Type u} [Field F] [NumberField F]

/-- A transport of class complexes whose three components lift evaluations
of geometric isomorphisms of tori is bijective on degree-zero classes. -/
theorem onH0_bijective_of_lifts {D E : ThreeTori F} (φ : D.classes.Transport E.classes)
    (ea : overClosure D.A.toGrp ≅ overClosure E.A.toGrp)
    (eb : overClosure D.B.toGrp ≅ overClosure E.B.toGrp)
    (ec : overClosure D.C.toGrp ≅ overClosure E.C.toGrp)
    (ha : ∀ x, φ.a (proj D.A x) = proj E.A (atWide ea.hom x))
    (hb : ∀ x, φ.b (proj D.B x) = proj E.B (atWide eb.hom x))
    (hc : ∀ x, φ.c (proj D.C x) = proj E.C (atWide ec.hom x)) :
    Function.Bijective φ.onH0 :=
  φ.onH0_bijective (classes_bijective ea φ.a ha) (classes_bijective eb φ.b hb)
    (classes_bijective ec φ.c hc)

end ThreeTori

namespace TorusResolution

/-- A transport induced by an alignment and a correction is bijective on
degree-zero classes. -/
theorem inducedBijective : InducedBijectiveStatement.{u} := by
  intro F _ _ G H I J _ _ _ _ i j R S e A B φ hφ
  exact ThreeTori.onH0_bijective_of_lifts φ A.a A.b A.c hφ.1 hφ.2.1 hφ.2.2.1

end TorusResolution

end Langlands.Stabilization.TwistedElliptic
