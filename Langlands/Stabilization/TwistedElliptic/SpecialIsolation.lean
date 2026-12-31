import Langlands.Stabilization.TwistedElliptic.GeometricSpecial
import Langlands.Stabilization.TwistedElliptic.SpecialGeometric
import Langlands.Stabilization.TwistedElliptic.RegularPrenormPair
import Langlands.Stabilization.TwistedElliptic.CriterionAdelic
import Langlands.GroupScheme.Derived.RelativeMaximalTorusProduct

/-! # Adelic isolation of rational orbits without special points -/

noncomputable section

open CategoryTheory AlgebraicGeometry Filter
open scoped CategoryTheory.MonObj NumberField NumberField.AdeleRing TensorProduct Topology

namespace Langlands.Stabilization.TwistedElliptic.SpecialSupport

open GroupScheme Global Adelic Centralizer SpecialPrenormInner
open Langlands.AlgebraicGeometry.PointTopology
open private project project_tmul finite_coordinates from
  Langlands.Stabilization.TwistedElliptic.SpecialValues

universe u

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000
set_option maxRecDepth 1500

variable {F : Type u} [Field F] [NumberField F]

section Tensor

variable {X : Type u} [TopologicalSpace X] {A E : Type u} [CommRing A] [Algebra F A]
  [Field E] [Algebra F E]

private theorem isolate_scalar (f : X → 𝔸[F]) (hf : Continuous f) (x : X) (a : F)
    (ha : f x = algebraMap F 𝔸[F] a) :
    ∀ᶠ y in 𝓝 x, ∀ b : F, f y = algebraMap F 𝔸[F] b → a = b := by
  obtain ⟨U,hU,he⟩ := discreteTopology_subtype_iff'.mp (principalAdeles_discreteTopology F)
    (algebraMap F 𝔸[F] a) ⟨a,rfl⟩
  have hm : f x ∈ U := by
    rw [ha]
    exact (show algebraMap F 𝔸[F] a ∈ U ∩ principalAdeles F by rw [he]; exact rfl).1
  filter_upwards [hf.continuousAt (hU.mem_nhds hm)] with y hy b hb
  apply NumberField.AdeleRing.algebraMap_injective (NumberField.RingOfIntegers F) F
  have h : algebraMap F 𝔸[F] b ∈ U ∩ principalAdeles F := ⟨hb ▸ hy, b, rfl⟩
  rw [he] at h
  exact (Set.mem_singleton_iff.mp h).symm

/-- A constant specialization cannot change its value to a different constant
in a sufficiently small neighbourhood. -/
theorem isolate_constant (f : X → (A →ₐ[F] 𝔸[F])) (hf : ∀ a, Continuous fun x => f x a)
    (t : E ⊗[F] A) (x : X) (a : E) (ha : specialize f x t = a ⊗ₜ[F] (1 : 𝔸[F])) :
    ∀ᶠ y in 𝓝 x, ∀ b : E, specialize f y t = b ⊗ₜ[F] (1 : 𝔸[F]) → a = b := by
  let B := Module.Free.chooseBasis F E
  obtain ⟨s, hs⟩ := finite_coordinates f B hf t
  let g := fun i y => project (B.coord i) (specialize f y t)
  have hval (y : X) (b : E) (hb : specialize f y t = b ⊗ₜ[F] (1 : 𝔸[F])) (i) :
      g i y = algebraMap F 𝔸[F] (B.coord i b) := by
    dsimp only [g]
    rw [hb, project_tmul, mul_one]
  have h : ∀ᶠ y in 𝓝 x, ∀ i ∈ s, ∀ b : F, g i y = algebraMap F 𝔸[F] b → B.coord i a = b :=
    (eventually_all_finset s).mpr fun i _ =>
      isolate_scalar (g i) (hs i).1 x (B.coord i a) (hval x a ha i)
  filter_upwards [h] with y hy b hb
  apply B.repr.injective
  ext i
  change B.coord i a = B.coord i b
  by_cases hi : i ∈ s
  · exact hy i hi _ (hval y b hb i)
  · apply NumberField.AdeleRing.algebraMap_injective (NumberField.RingOfIntegers F) F
    rw [← hval x a ha i, ← hval y b hb i]
    exact ((hs i).2 hi x).trans ((hs i).2 hi y).symm

end Tensor

variable {G : GroupScheme (Spec (CommRingCat.of F))} {θ : G ≅ G} {L : QuasiSplitChart F}
local notation "K" => AlgebraicClosure F

omit [NumberField F] in
private theorem preserved_phi (D : TwistedInnerForm θ L) (p : rationalPoints G)
    (hp : IsQuasiSemisimple θ p) : Nonempty (L.PreservedPair (D.phi (geometricPoint p))) := by
  obtain ⟨B,T,b,t,⟨hb,ht,f,hf⟩,hb',ht'⟩ := hp
  have he : D.translate 1 (geometricPoint p) = D.phi (geometricPoint p) := by
    change (1 : Geom L.group)⁻¹⁻¹ * _ * geomAut L.twist 1⁻¹ = _
    rw [inv_one, inv_one, one_mul, map_one, mul_one]
  rw [← he]
  refine ⟨⟨B,T,b ≫ (transport D 1).hom,t ≫ (transport D 1).hom,
    ⟨hb.comp_iso _, ht.comp_iso _, f, by rw [← Category.assoc, hf]⟩, ?_, ?_⟩⟩
  · rw [Category.assoc, ← RegularPrenormPair.transport_intertwines, ← Category.assoc]
    exact SubgroupFunctor.range_comp_eq_of_range_eq _ _ _ hb'
  · rw [Category.assoc, ← RegularPrenormPair.transport_intertwines, ← Category.assoc]
    exact SubgroupFunctor.range_comp_eq_of_range_eq _ _ _ ht'

/-- Adelic points admitting a special prenorm locally everywhere for some
stable model, torus resolution and enlargement. -/
def specialLocus (D : TwistedInnerForm θ L) : Set (AdelicGroupPoints F G) :=
  {δ | ∃ (q : Geom L.group) (M : StableModel L q) (R : TorusResolution M.i)
    (P : Enlargement M R), P.LocallyEverywhere D δ}

/-- A quasi-semisimple rational point in the closure of the adelic special locus
has a special point on its geometric orbit. -/
theorem geometric_of_mem_closure (hG : IsConnectedReductive G) (D : TwistedInnerForm θ L)
    (p : rationalPoints G) (hp : IsQuasiSemisimple θ p)
    (h : adelicPoint p ∈ closure (specialLocus D)) : D.GeometricallySpecial p := by
  have := hG.isAffineHom
  have : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  let := L.reductiveClosure.isAffineHom
  obtain ⟨S, hS, hInv, hSep⟩ := twistedOrbitSeparation L
  let t := Lie.pointCoordinates (overClosure L.group) (universalImage D)
  let v := fun (q : Geom L.group) => Lie.pointCoordinates (overClosure L.group) (liftPoint L.group K q)
  let r := D.phi (geometricPoint p)
  have h0 (s) : specialize (evalAdelic G) (adelicPoint p) (t s) = v r s ⊗ₜ[F] (1 : 𝔸[F]) := by
    dsimp only [v,t,r]
    trans Lie.pointCoordinates (overClosure L.group)
      (liftPoint L.group (GeomAdeles F) (D.phiAdelic (adelicPoint p))) s
    · rw [← specialize_image, Lie.pointCoordinates_naturality, AlgHom.comp_apply]
    · rw [D.phiAdelic_adelicPoint, liftPoint_diagonal, Lie.pointCoordinates_naturality,
        AlgHom.comp_apply]
      rfl
  have hev : ∀ᶠ δ in 𝓝 (adelicPoint p : AdelicGroupPoints F G), ∀ s ∈ S, ∀ b : K,
      specialize (evalAdelic G) δ (t s) = b ⊗ₜ[F] (1 : 𝔸[F]) → v r s = b :=
    (eventually_all_finite hS).mpr fun s _ => isolate_constant (evalAdelic G)
      (continuous_evalAdelic G) (t s) _ _ (h0 s)
  obtain ⟨δ, hδ, q, M, R, P, hP⟩ := (mem_closure_iff_nhds.mp h) _ hev
  obtain ⟨A,ha,hA⟩ := hP.1
  have hq : Nonempty (L.PreservedPair q) := ha ▸ A.quasiSemisimple
  obtain ⟨y, hy⟩ := hSep r q (preserved_phi D p hp) hq (fun s hs => by
    apply hδ s hs (v q s)
    refine Eq.trans ?_ (value_eq s (fun B _ _ g x => hInv B g x s hs) hP)
    dsimp only [t]
    rw [← specialize_image, Lie.pointCoordinates_naturality, AlgHom.comp_apply])
  refine ⟨y⁻¹, A, ?_, hA⟩
  rw [TwistedInnerForm.translate, inv_inv]
  exact ha.trans hy.symm

/-- Exclude all special endpoints on one adelic neighbourhood of the identity. -/
theorem isolation_one (hG : IsConnectedReductive G) (D : TwistedInnerForm θ L)
    (hqs : IsQuasiSemisimple θ 1) (hno : ¬ D.GeometricallySpecial 1) :
    ∃ U ∈ 𝓝 (1 : AdelicGroupPoints F G), ∀ {q : Geom L.group} {M : StableModel L q}
      {R : TorusResolution M.i} (P : Enlargement M R) (δ : AdelicGroupPoints F G),
      δ ∈ U → ¬ P.LocallyEverywhere D δ := by
  have h : (1 : AdelicGroupPoints F G) ∉ closure (specialLocus D) := by
    have he : adelicPoint (1 : rationalPoints G) = 1 := by simp only [adelicPoint,map_one]
    rw [← he]
    exact mt (geometric_of_mem_closure hG D 1 hqs) hno
  exact ⟨_, isClosed_closure.isOpen_compl.mem_nhds h, fun {q M R} P δ hδ hP =>
    hδ (subset_closure (show δ ∈ specialLocus D from ⟨q,M,R,P,hP⟩))⟩

end Langlands.Stabilization.TwistedElliptic.SpecialSupport
