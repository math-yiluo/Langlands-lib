import Langlands.Stabilization.TwistedElliptic.LiftedConjugationProof
import Langlands.Stabilization.TwistedElliptic.AdelicPairTori
import Langlands.Stabilization.TwistedElliptic.AdelicPrenorm
import Langlands.GroupScheme.Rational.TorusNormalizer

/-! # Commutativity of the toral centralizer in a stable model -/

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme

universe u

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {F : Type u} [Field F] {A B C : GroupScheme (Spec (CommRingCat.of F))}
  {S : CommGroupScheme (Spec (CommRingCat.of F))}

/-- In the connected reductive case, the centralizer of the image of a maximal
cover torus is commutative. A centralizing point lifts locally modulo the center,
and every such lift is in the maximal torus. -/
theorem commute_of_mem_coverTorusCentralizer {d : B ⟶ A} {π : C ⟶ B}
    (hc : IsSimplyConnectedDerivedCover d π) {s : S.toGrp ⟶ C} (hs : IsMaximalTorus s)
    {U : Over (Spec (CommRingCat.of F))} {x y : U ⟶ A.X}
    (hx : x ∈ (torusCentralizer (s ≫ π ≫ d)).carrier U)
    (hy : y ∈ (torusCentralizer (s ≫ π ≫ d)).carrier U) : Commute x y := by
  have : Mono d.hom.hom := hc.isDerivedSubgroup.isRepresentedBy.1
  have hπ := hc.isSimplyConnectedCover
  have hpre : (torusCentralizer (s ≫ π ≫ d)).comap (π ≫ d) = SubgroupFunctor.range s := by
    rw [← Category.assoc s π d, SubgroupFunctor.comap_comp π d,
      torusCentralizer_comp_comap_of_mono, hπ.isCentralIsogeny.torusCentralizer_comap hs.1]
    exact maximalTorusCentralizer F C hπ.isSimplyConnected.isSemisimple.isConnectedReductive S s hs
  obtain ⟨V, p, hf, hsurj, hl, w, k, hw, he⟩ := LiftedConjugation.connectedLift hc y
  have hw' : w ∈ (torusCentralizer (s ≫ π ≫ d)).carrier V := fun W q t =>
    mem_center.mp hw W q _
  have hk : k ∈ (SubgroupFunctor.range s).carrier V := by
    rw [← hpre, SubgroupFunctor.mem_comap]
    have hm := (torusCentralizer (s ≫ π ≫ d)).comp_mem p hy
    rw [he] at hm
    exact (mul_mem_cancel_left hw').mp hm
  obtain ⟨t, rfl⟩ := SubgroupFunctor.mem_range.mp hk
  have : Epi p := Over.epi_of_epi_left _
  apply (commute_iff_eq _ _).mpr
  apply (cancel_epi p).mp
  rw [MonObj.comp_mul, MonObj.comp_mul, he, Category.assoc]
  exact ((commute_of_mem_center hw _).symm.mul_right (hx V p t)).eq

private theorem mem_coverCentralizer {H I J : GroupScheme (Spec (CommRingCat.of F))}
    {a : S.toGrp ⟶ I} {i : I ⟶ A} {j : A ⟶ H} {b : J ⟶ H}
    (P : CentralFactor b (i ≫ j)) (hi : IsClosedSubgroup i)
    {U : Over (Spec (CommRingCat.of F))} {x : U ⟶ I.X}
    (hx : x ≫ i.hom.hom ∈ (SubgroupFunctor.range (a ≫ i)).centralizer.carrier U) :
    x ≫ P.inclusion.hom.hom ∈ (torusCentralizer (a ≫ P.inclusion)).carrier U := by
  have : Mono i.hom.hom := hi.mono_overHom
  have : Mono P.inclusion.hom.hom := P.closed.mono_overHom
  change x ∈ ((torusCentralizer (a ≫ P.inclusion)).comap P.inclusion).carrier U
  rw [torusCentralizer_comp_comap_of_mono, ← torusCentralizer_comp_comap_of_mono a i,
    torusCentralizer_eq_centralizer_range]
  exact hx

variable [NumberField F] {L : QuasiSplitChart F} {q : Geom L.group}
  {M : StableModel L q} {R : TorusResolution M.i}

/-- A connected enlargement makes the toral centralizer commutative for every
maximal torus of the given derived cover, including tori different from `R.s`. -/
theorem Enlargement.toralCentralizer_commutes (P : Enlargement M R)
    {s : S.toGrp ⟶ R.CI} (hs : IsMaximalTorus s) :
    let Z := toralCentralizer M.i (s ≫ R.πI ≫ R.dI ≫ identityComponentι M.I)
    Z ≤ Z.centralizer := by
  obtain ⟨Y⟩ := LiftedConjugation.stableFactor P.flat P.surjective P.presentation M.closed
    P.closedJ P.closedI P.central P.contains P.restrict
  have hc := Y.derivedCover P.connected (e := identityComponentι M.I) inferInstance R.coverI
  intro Z U x hx V p y hy
  have hx' := Z.comp_mem p hx
  obtain ⟨v, hv⟩ := SubgroupFunctor.mem_range.mp hx'.1
  obtain ⟨w, hw⟩ := SubgroupFunctor.mem_range.mp hy.1
  have hv' := hx'.2
  have hw' := hy.2
  rw [← hv] at hv' ⊢
  rw [← hw] at hw' ⊢
  have hvY := mem_coverCentralizer Y M.closed hv'
  have hwY := mem_coverCentralizer Y M.closed hw'
  simp only [Category.assoc] at hvY hwY
  have he := commute_of_mem_coverTorusCentralizer hc hs hvY hwY
  have : Mono Y.inclusion.hom.hom := Y.closed.mono_overHom
  have hvw : Commute v w := by
    rw [commute_iff_eq, ← cancel_mono Y.inclusion.hom.hom, MonObj.mul_comp, MonObj.mul_comp]
    exact he.eq
  exact hvw.map (IsMonHom.monoidHom M.i.hom.hom V)

end Langlands.Stabilization.TwistedElliptic
