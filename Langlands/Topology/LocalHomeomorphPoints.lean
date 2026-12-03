import Langlands.Topology.LocalHomeomorphOpens
import Mathlib.CategoryTheory.Functor.TypeValuedFlat
import Mathlib.CategoryTheory.Sites.Point.Conservative

/-! # Points of the site of local homeomorphisms -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace

namespace TopCat.LocalHomeomorphOver

variable {X : TopCat.{u}} (x : X)

/-- The arrow from a singleton with image `x`, in the ordinary topological slice. -/
def singletonOver : Over X :=
  Over.mk (TopCat.ofHom ⟨fun _ : PUnit.{u + 1} => x, continuous_const⟩)

/-- The fibre functor on local homeomorphisms, given by arrows from that singleton. -/
abbrev fiberAt : X.LocalHomeomorphOver ⥤ Type u :=
  MorphismProperty.Over.forget TopCat.isLocalHomeomorph ⊤ X ⋙
    coyoneda.obj (op (singletonOver x))

/-- A fibre element is a point in the domain above `x`. -/
def fiberAtEquiv (U : X.LocalHomeomorphOver) :
    (fiberAt x).obj U ≃ {y : U.left // U.hom y = x} where
  toFun f := ⟨f.left PUnit.unit, ConcreteCategory.congr_hom (Over.w f) PUnit.unit⟩
  invFun y := Over.homMk (TopCat.ofHom ⟨fun _ => y.1, continuous_const⟩)
    (by ext z; exact y.2)
  left_inv f := by
    change (Over.homMk _ _ : singletonOver x ⟶ _) = _
    ext z
    cases z
    rfl
  right_inv y := rfl

@[simp] theorem fiberAtEquiv_map {U V : X.LocalHomeomorphOver} (f : U ⟶ V)
    (y : (fiberAt x).obj U) :
    ((fiberAtEquiv x V) ((fiberAt x).map f y)).val = f.left ((fiberAtEquiv x U) y).val :=
  rfl

instance : IsCofiltered (fiberAt x).Elements := Functor.isCofiltered_elements _

/-- The point of the local-homeomorphism site determined by `x`. -/
def point : (topology X).Point.{u} where
  fiber := fiberAt x
  initiallySmall := by
    apply initiallySmall_of_essentiallySmall_weakly_initial_objectProperty
      (Functor.Elements.precomp (opensInclusion X) (fiberAt x)).essImage
    intro e
    let U := e.obj
    let y := (fiberAtEquiv x U) e.val
    obtain ⟨V, f, ⟨B, a, b, hab⟩, z, hz⟩ := mem_topology_iff.mp
      (Functor.is_cover_of_isCoverDense (opensInclusion X) (topology X) U) y.val
    have hb : b.left (a.left z) = y.val := by
      change (a ≫ b).left z = y.val
      rw [hab]
      exact hz
    have hB : ((opensInclusion X).obj B).hom (a.left z) = x := by
      rw [← ConcreteCategory.congr_hom (MorphismProperty.Over.w b) (a.left z)]
      exact (congrArg (fun w : U.left => U.hom w) hb).trans y.property
    let v := (fiberAtEquiv x ((opensInclusion X).obj B)).symm ⟨a.left z, hB⟩
    refine ⟨(fiberAt x).elementsMk _ v,
      ⟨((opensInclusion X) ⋙ fiberAt x).elementsMk B v, ⟨Iso.refl _⟩⟩,
      ⟨Functor.Elements.homMk b ?_⟩⟩
    apply (fiberAtEquiv x U).injective
    exact Subtype.ext hb
  jointly_surjective {U} S hS y := by
    let z := (fiberAtEquiv x U) y
    obtain ⟨V, f, hf, v, hv⟩ := mem_topology_iff.mp hS z.val
    have hV : V.hom v = x := by
      rw [← ConcreteCategory.congr_hom (MorphismProperty.Over.w f) v]
      exact (congrArg (fun w : U.left => U.hom w) hv).trans z.property
    refine ⟨V, f, hf, (fiberAtEquiv x V).symm ⟨v, hV⟩, ?_⟩
    apply (fiberAtEquiv x U).injective
    exact Subtype.ext hv

/-- The fibre of the site point is the fibre of the local homeomorphism. -/
def pointFiberEquiv (U : X.LocalHomeomorphOver) :
    (point x).fiber.obj U ≃ {y : U.left // U.hom y = x} :=
  fiberAtEquiv x U

private instance : HasSheafify (topology X) (Type u) :=
  Functor.IsDenseSubsite.hasSheafify_of_isEquivalence
    (Opens.grothendieckTopology X) (topology X) (opensInclusion X)

/-- The ordinary points of `X` are a conservative family on the local-homeomorphism site. -/
theorem isConservativeFamilyOfPoints (X : TopCat.{u}) :
    (ObjectProperty.ofObj (fun x : X => point x)).IsConservativeFamilyOfPoints :=
  .mk' fun U S hS => mem_topology_iff.mpr fun y => by
    let x := U.hom y
    let z := (pointFiberEquiv x U).symm ⟨y, rfl⟩
    obtain ⟨V, f, hf, a, ha⟩ := hS ⟨point x, ⟨x⟩⟩ z
    refine ⟨V, f, hf, ((pointFiberEquiv x V) a).val, ?_⟩
    change ((pointFiberEquiv x U) ((point x).fiber.map f a)).val = y
    rw [ha]
    exact congrArg Subtype.val ((pointFiberEquiv x U).apply_symm_apply ⟨y, rfl⟩)

end TopCat.LocalHomeomorphOver
