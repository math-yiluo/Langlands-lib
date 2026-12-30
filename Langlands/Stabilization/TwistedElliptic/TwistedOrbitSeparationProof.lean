import Langlands.Stabilization.TwistedElliptic.TwistedOrbitSeparation
import Langlands.Stabilization.TwistedElliptic.TwistedInvariantLift
import Langlands.Endoscopy.SimultaneousTransfer.TwistedClassZariskiClosed
import Langlands.AlgebraicGeometry.GlobalVanishingIdeal
import Langlands.GroupScheme.Lie.GroupAlgebraCoordinates
import Langlands.GroupScheme.Rational.MinimalPseudoParabolicRangeReduction
import Langlands.GroupScheme.Reductive.GeometricReductivityProof
import Langlands.GroupScheme.Reductive.ToPseudoReductive
import Langlands.Geometry.Building.RootPointLieFieldExtension
import Mathlib.RingTheory.FiniteStability

/-! # Finite invariant separation on the geometric quasi-semisimple locus -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Topology
open scoped CategoryTheory.MonObj TensorProduct

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer

set_option backward.isDefEq.respectTransparency false

namespace OrbitSeparation

open Langlands.AlgebraicGeometry

variable {k : Type u} [Field k]

/-- Any set of regular functions on an affine variety admits a finite subset
which detects the same equalities of values. -/
private theorem finite_tests {C : Type u} [CommRing C] [Algebra k C] [Algebra.FiniteType k C]
    (U : Set C) : ∃ S ⊆ U, S.Finite ∧ ∀ x y : C →ₐ[k] k,
      (∀ s ∈ S, x s = y s) → ∀ s ∈ U, x s = y s := by
  let _ : Algebra.FiniteType k (C ⊗[k] C) :=
    Algebra.FiniteType.trans (R := k) (S := C) (A := C ⊗[k] C) inferInstance inferInstance
  let _ : IsNoetherianRing (C ⊗[k] C) := Algebra.FiniteType.isNoetherianRing k _
  let δ : C → C ⊗[k] C := fun s => s ⊗ₜ[k] 1 - 1 ⊗ₜ[k] s
  have hfg : (Ideal.span (δ '' U)).FG := IsNoetherian.noetherian _
  obtain ⟨t, ht, he⟩ := (Submodule.fg_span_iff_fg_span_finset_subset (δ '' U)).mp hfg
  obtain ⟨S, hS, hfin, hδ⟩ := t.finite_toSet.exists_subset_finite_image_eq ht
  have hspan : Ideal.span (δ '' U) = Ideal.span (δ '' S) := by rw [hδ]; exact he
  refine ⟨S, hS, hfin, ?_⟩
  intro x y hxy s hs
  let z : C ⊗[k] C →ₐ[k] k := Algebra.TensorProduct.lift x y (fun _ _ => Commute.all _ _)
  have hz (a : C) : δ a ∈ RingHom.ker z ↔ x a = y a := by
    rw [RingHom.mem_ker]
    simp only [z, δ, map_sub, Algebra.TensorProduct.lift_tmul, map_one, mul_one, one_mul,
      sub_eq_zero]
  have hle : Ideal.span (δ '' U) ≤ RingHom.ker z := by
    rw [hspan, Ideal.span_le]
    rintro _ ⟨a, ha, rfl⟩
    exact (hz a).2 (hxy a ha)
  exact (hz s).1 (hle (Ideal.subset_span (Set.mem_image_of_mem δ hs)))

variable {G : GroupScheme (Spec (CommRingCat.of k))}

private theorem value_zero {Z : Set G.X.left} {s : Sections G.X}
    (hs : s ∈ globalVanishingIdeal G.X.left Z) (x : rationalPoints G)
    (hx : x.left (IsLocalRing.closedPoint k) ∈ Z) : value x s = 0 := by
  have hm : IsLocalRing.closedPoint k ∉ x.left ⁻¹ᵁ G.X.left.basicOpen s :=
    (mem_globalVanishingIdeal _ _).1 hs _ hx
  rw [Scheme.preimage_basicOpen_top] at hm
  let e := (Scheme.ΓSpecIso (CommRingCat.of k)).commRingCatIsoToRingEquiv
  change e (x.left.appTop s) = 0
  by_contra h
  have hu : IsUnit (x.left.appTop s) := (isUnit_map_iff e _).1 (IsUnit.mk0 _ h)
  exact hm (by rw [Scheme.basicOpen_of_isUnit _ hu]; trivial)

/-- Distinct closed twisted classes give a regular function with prescribed
values on the two entire rational orbits. -/
private theorem separate_classes [IsAlgClosed k] [IsAffine G.X.left]
    [LocallyOfFiniteType G.X.hom] (θ : G ≅ G) (p r : rationalPoints G)
    (hne : ¬ ∃ g, (rationalTwist θ).conj g p = r)
    {Z W : Set G.X.left} (hZ : IsClosed Z) (hW : IsClosed W)
    (hp : ∀ y : rationalPoints G, y.left (IsLocalRing.closedPoint k) ∈ Z ↔
      ∃ g, y = (rationalTwist θ).conj g p)
    (hr : ∀ y : rationalPoints G, y.left (IsLocalRing.closedPoint k) ∈ W ↔
      ∃ g, y = (rationalTwist θ).conj g r) :
    ∃ s : Sections G.X, (∀ g, value ((rationalTwist θ).conj g p) s = 0) ∧
      ∀ g, value ((rationalTwist θ).conj g r) s = 1 := by
  have hd : Disjoint Z W := by
    apply Set.disjoint_left.mpr
    intro z hz hw
    have : JacobsonSpace G.X.left := LocallyOfFiniteType.jacobsonSpace G.X.hom
    obtain ⟨y, ⟨hyZ, hyW⟩, hyc⟩ := nonempty_inter_closedPoints
      (⟨z, hz, hw⟩ : (Z ∩ W).Nonempty) (hZ.inter hW).isLocallyClosed
    obtain ⟨x, rfl⟩ := BorelPointContainment.exists_rationalPoint_of_isClosed (X := G.X) y hyc
    obtain ⟨a, ha⟩ := (hp x).1 hyZ
    obtain ⟨b, hb⟩ := (hr x).1 hyW
    apply hne
    refine ⟨a * b⁻¹, ?_⟩
    rw [TwistedSpace.conj_mul, ← ha, hb, ← TwistedSpace.conj_mul, mul_inv_cancel,
      TwistedSpace.conj, inv_one, TwistedSpace.one_left, TwistedSpace.right_one]
  have htop := globalVanishingIdeal_sup_eq_top hZ hW hd
  obtain ⟨s, hs, t, ht, he⟩ := Submodule.mem_sup.mp
    (show (1 : Γ(G.X.left, ⊤)) ∈ globalVanishingIdeal G.X.left Z ⊔
      globalVanishingIdeal G.X.left W by rw [htop]; trivial)
  refine ⟨s, fun g => value_zero hs _ ((hp _).2 ⟨g, rfl⟩), ?_⟩
  intro g
  have ht0 := value_zero (G := G) ht _ ((hr _).2 ⟨g, rfl⟩)
  have h := congrArg (value ((rationalTwist θ).conj g r)) he
  rwa [map_add, ht0, add_zero, map_one] at h

variable [IsAffineHom G.X.hom]

/-- Express a global function in the chosen affine presentation. -/
private def coordinate (G : GroupScheme (Spec (CommRingCat.of k))) [IsAffineHom G.X.hom]
    (s : Sections G.X) : Lie.coordinateAlgebra G :=
  (Scheme.ΓSpecIso (CommRingCat.of (Lie.coordinateAlgebra G))).hom
    ((Lie.coordinateIso G).hom.left.appTop s)

private theorem coordinate_eval {A : Type u} [CommRing A] [Algebra k A]
    (x : Lie.AffinePoints G A) (s : Sections G.X) :
    Lie.pointCoordinates G x (coordinate G s) =
      (Scheme.ΓSpecIso (CommRingCat.of A)).hom (x.left.appTop s) := by
  obtain ⟨f, rfl⟩ := (Lie.pointCoordinates G).symm.surjective x
  rw [Equiv.apply_symm_apply]
  change f (coordinate G s) = (Scheme.ΓSpecIso (CommRingCat.of A)).hom
    ((Spec.map (CommRingCat.ofHom f.toRingHom) ≫ (Lie.coordinateIso G).hom.left).appTop s)
  rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply]
  exact (ConcreteCategory.congr_hom (Scheme.ΓSpecIso_naturality
    (CommRingCat.ofHom f.toRingHom)) ((Lie.coordinateIso G).hom.left.appTop s)).symm

private def invariants (θ : G ≅ G) : Set (Lie.coordinateAlgebra G) :=
  {s | ∀ (A : Type u) [CommRing A] [Algebra k A] (g x : Lie.AffinePoints G A),
    Lie.pointCoordinates G (g⁻¹ * x * (g ≫ θ.hom.hom.hom)) s = Lie.pointCoordinates G x s}

private theorem coordinate_mem (θ : G ≅ G) (s : Sections G.X)
    (hs : ∀ (T : Over (Spec (CommRingCat.of k))) (x g : T ⟶ G.X),
      pull (g⁻¹ * x * (g ≫ θ.hom.hom.hom)) s = pull x s) :
    coordinate G s ∈ invariants θ := by
  intro A _ _ g x
  rw [coordinate_eval, coordinate_eval]
  exact congrArg (Scheme.ΓSpecIso (CommRingCat.of A)).hom.hom (hs _ x g)

section Geometric

variable {F : Type u} [Field F] (L : QuasiSplitChart F)

private theorem closed [CharZero F] (q : Geom L.group) (P : L.PreservedPair q) :
    ∃ Z : Set (overClosure L.group).X.left, IsClosed Z ∧
      ∀ y : rationalPoints (overClosure L.group),
        y.left (IsLocalRing.closedPoint (AlgebraicClosure F)) ∈ Z ↔ ∃ g,
          y = (rationalTwist L.twistClosure).conj g ((geomEquiv L.group).symm q) := by
  let _ := L.reductiveClosure.isAffineHom
  let _ := L.reductiveClosure.smooth
  let _ := isAffine_of_isAffineHom (overClosure L.group).X.hom
  apply twistedClassZariskiClosedGeneral _ _ L.reductiveClosure L.twistClosure
  have hb := P.pair.1.isClosedSubgroup
  have ht := P.pair.2.1.2.1
  have hb' := hb.comp_iso (L.actionAt q)
  have ht' := ht.comp_iso (L.actionAt q)
  exact ⟨P.borel, P.torus, P.b, P.t, P.pair,
    hb'.sourceIsoOfRangeEq hb P.preservesBorel, ht'.sourceIsoOfRangeEq ht P.preservesTorus,
    (hb'.sourceIsoOfRangeEq_hom_comp hb P.preservesBorel).symm,
    (ht'.sourceIsoOfRangeEq_hom_comp ht P.preservesTorus).symm⟩

private theorem geom_conj (q : Geom L.group) (g : rationalPoints (overClosure L.group)) :
    geomEquiv L.group ((rationalTwist L.twistClosure).conj g ((geomEquiv L.group).symm q)) =
      (geomChart L.twist).conj (geomEquiv L.group g) q := by
  let e := geomEquiv L.group
  change e (g⁻¹ * e.symm q * rationalPoints.mapEquiv L.twistClosure g) =
    (e g)⁻¹ * q * e (rationalPoints.mapEquiv L.twistClosure (e.symm (e g)))
  rw [map_mul, map_mul, map_inv, MulEquiv.apply_symm_apply, MulEquiv.symm_apply_apply]

private theorem geom_value [IsAffineHom (overClosure L.group).X.hom]
    (q : Geom L.group) (s : Sections (overClosure L.group).X) :
    Lie.pointCoordinates (overClosure L.group) ((Lie.affineBaseChangeEquiv F
      (AlgebraicClosure F) L.group (AlgebraicClosure F)).symm q) (coordinate _ s) =
      value ((geomEquiv L.group).symm q) s := by
  obtain ⟨x, rfl⟩ := (geomEquiv L.group).surjective q
  have he : (Lie.affineBaseChangeEquiv F (AlgebraicClosure F) L.group (AlgebraicClosure F)).symm
      (geomEquiv L.group x) =
      GaloisPointComparison.rationalCoeffEquiv (AlgebraicClosure F) (overClosure L.group) x := by
    rw [MulEquiv.symm_apply_eq]
    exact (GaloisPointComparison.affineBaseChangeEquiv_rationalCoeffEquiv x).symm
  rw [he, coordinate_eval, GaloisPointComparison.rationalCoeffEquiv_left,
    MulEquiv.symm_apply_apply]
  rfl

end Geometric

end OrbitSeparation

open OrbitSeparation

/-- Finitely many all-test twisted invariants suffice on the geometric
quasi-semisimple locus. -/
theorem twistedOrbitSeparation : TwistedOrbitSeparationStatement.{u} := by
  intro F _ _ L
  let K := AlgebraicClosure F
  let G := overClosure L.group
  let _ := L.reductiveClosure.isAffineHom
  let _ := L.reductiveClosure.smooth
  let _ : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  let _ : Algebra.FiniteType K (Lie.coordinateAlgebra G) := Lie.coordinateAlgebraFiniteType G
  obtain ⟨S, hS, hfin, htest⟩ := finite_tests (k := K) (invariants L.twistClosure)
  refine ⟨S, hfin, fun A _ _ g x s hs => hS hs A g x, ?_⟩
  intro q r hq hr he
  by_contra hne
  obtain ⟨Z, hZ, hpZ⟩ := OrbitSeparation.closed L q hq.some
  obtain ⟨W, hW, hrW⟩ := OrbitSeparation.closed L r hr.some
  let p := (geomEquiv L.group).symm q
  let b := (geomEquiv L.group).symm r
  have hn : ¬ ∃ g, (rationalTwist L.twistClosure).conj g p = b := by
    rintro ⟨g, hg⟩
    apply hne
    exact ⟨geomEquiv L.group g, (geom_conj L q g).symm.trans
      ((congrArg (geomEquiv L.group) hg).trans ((geomEquiv L.group).apply_symm_apply r))⟩
  obtain ⟨s, hs, hs'⟩ := separate_classes L.twistClosure p b hn hZ hW hpZ hrW
  have hG := isGeometricallyReductive_of_statement reductiveGeometricReductivity
    L.reductiveClosure.isPseudoReductive
  obtain ⟨t, ht0, ht1, ht⟩ := invariant_separator L.twistClosure hG p b s hs hs'
  have h := htest (Lie.pointCoordinates G ((Lie.affineBaseChangeEquiv F K L.group K).symm q))
    (Lie.pointCoordinates G ((Lie.affineBaseChangeEquiv F K L.group K).symm r)) he
    (coordinate G t) (coordinate_mem L.twistClosure t ht)
  exact zero_ne_one (ht0.symm.trans ((geom_value L q t).symm.trans
    (h.trans ((geom_value L r t).trans ht1))))

end Langlands.Stabilization.TwistedElliptic
