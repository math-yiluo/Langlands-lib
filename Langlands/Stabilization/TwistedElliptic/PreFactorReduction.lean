import Langlands.Stabilization.TwistedElliptic.StableCorootImage
import Langlands.Stabilization.TwistedElliptic.PreTorusProof
import Langlands.Stabilization.TwistedElliptic.EndoscopicRootsGeometry
import Langlands.GroupScheme.SimplyConnected.SimplyConnectedFieldExtensionProof
import Langlands.GroupScheme.SimplyConnected.SplitNecessity

/-! # From the stable coroot comparison to the pre-endoscopic factorization -/

open CategoryTheory AlgebraicGeometry Multiplicative
open scoped CategoryTheory.MonObj

universe u

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme GeometricRoot Adelic

set_option backward.isDefEq.respectTransparency false

variable {F : Type u} [Field F]
  {S U : CommGroupScheme (Spec (CommRingCat.of F))}

private noncomputable def pushX (g : S.toGrp ⟶ U.toGrp) : X S →+ X U where
  toFun x := x ≫ geomTorusMap g
  map_zero' := Limits.zero_comp
  map_add' _ _ := Preadditive.add_comp _ _ _ _ _ _

/-- A map into the ambient torus factors through the given lattice torus
as soon as all its geometric cocharacters land in the sublattice. -/
theorem LatticeTorus.factor [PerfectField F] {Y : Submodule ℤ (X U)}
    (P : LatticeTorus U Y) (hS : IsTorus S.toGrp)
    (g : S.toGrp ⟶ U.toGrp) (h : ∀ x : X S, x ≫ geomTorusMap g ∈ Y) :
    ∃ j : S.toGrp ⟶ P.A.toGrp, j ≫ P.i = g := by
  let l : X S →+ X P.A := P.latticeEquiv.symm.toAddMonoidHom.comp
    ((pushX g).codRestrict Y.toAddSubgroup h)
  have hl (x : X S) : (P.latticeEquiv (l x) : X U) = x ≫ geomTorusMap g :=
    congrArg Subtype.val (P.latticeEquiv.apply_symm_apply ⟨_, h x⟩)
  have he (σ : Gal F) (x : X S) :
      l (latticeAction S σ x) = latticeAction P.A σ (l x) := by
    apply P.latticeEquiv.injective
    apply Subtype.ext
    rw [hl, P.latticeEquiv_galois, hl]
    exact Endoscopy.Rigid.latticeMap_torusAction (K := AlgebraicClosure F) (Additive.ofMul g) σ x
  obtain ⟨j, hj⟩ := Endoscopy.Rigid.exists_hom_of_latticeMap (K := AlgebraicClosure F)
    hS P.torus l.toIntLinearMap he
  refine ⟨CommGroupScheme.groupHom j, ?_⟩
  have eq := hom_ext_geometric hS (f := j ≫ Additive.ofMul P.i) (g := Additive.ofMul g)
    (fun x => ?_)
  · exact congrArg Additive.toMul eq
  have hx : x ≫ geomTorusMap (CommGroupScheme.groupHom j) = l x := LinearMap.congr_fun hj x
  change x ≫ (CommGroupScheme.baseChange (algebraBaseMap F (AlgebraicClosure F))).map
    (j ≫ Additive.ofMul P.i) = x ≫ geomTorusMap g
  rw [Functor.map_comp, ← Category.assoc]
  exact (congrArg (fun y => y ≫ geomTorusMap P.i) hx).trans (hl x)

/-- Testing on the coroots suffices for a maximal torus of a simply connected group. -/
theorem LatticeTorus.factor_of_coroots [PerfectField F] {Y : Submodule ℤ (X U)}
    (P : LatticeTorus U Y) {C : GroupScheme (Spec (CommRingCat.of F))}
    (hC : IsSimplyConnected C) {s : S.toGrp ⟶ C} (hs : IsMaximalTorus s)
    (g : S.toGrp ⟶ U.toGrp)
    (h : ∀ p ∈ pairs hC.isSemisimple.isConnectedReductive s, p.2 ≫ geomTorusMap g ∈ Y) :
    ∃ j : S.toGrp ⟶ P.A.toGrp, j ≫ P.i = g := by
  have hR := hC.isSemisimple.isConnectedReductive
  have := hR.smooth
  have := hR.isAffineHom
  have hC' := isSimplyConnectedFieldExtension F (AlgebraicClosure F) C hC
  have hR' := hC'.isSemisimple.isConnectedReductive
  have hsplit := Stabilization.Elliptic.DualRealization.isSplitTorus_algebraicClosure S hs.1
  have hmax : IsMaximalTorus (T := geometric S)
      ((GroupScheme.baseChange (toAlgebraicClosure F)).map s) :=
    (maximalTorusBaseChange F (AlgebraicClosure F) C S s hs.1 hs.2.1).mp hs
  obtain ⟨J, hJ, Q, hQ, hred⟩ :=
    rootDatumExistence (AlgebraicClosure F) _ hR' (geometric S) hsplit _ hmax
  have hgen := splitSimplyConnectedCorootSpan (AlgebraicClosure F) _ hC'
    (geometric S) hsplit _ hmax J Q hQ hred
  have hle : Q.corootSpan ℤ ≤ Y.comap (pushX g).toIntLinearMap := by
    apply Submodule.span_le.mpr
    rintro _ ⟨a, rfl⟩
    exact h _ ⟨J, hJ, Q, hQ, a, rfl⟩
  apply P.factor hs.1 g
  intro x
  exact hle (show x ∈ Q.corootSpan ℤ by rw [hgen]; trivial)

private theorem sign_of_square {z : ℂˣ} (h : z * z = 1) : z = 1 ∨ z = -1 := by
  have he : (z : ℂ) * z = 1 := congrArg Units.val h
  exact (mul_self_eq_one_iff.mp he).imp Units.ext Units.ext

private theorem in_preLattice {L : QuasiSplitChart F} {T : EndoscopicTorus L}
    (κ : T.DualPoint) (x : X T.Usc) (hx : κ.val (ofAdd x) = 1) (b : T.OrbitRoot)
    (hb : x = b.normCoroot ∨ (b.toRoot.Short ∧ x = b.normCoroot + b.normCoroot)) :
    x ∈ T.preLattice κ := by
  rcases hb with rfl | ⟨hs, rfl⟩
  · exact Submodule.subset_span ⟨b, Or.inl ⟨hx, rfl⟩⟩
  change κ.val (ofAdd b.normCoroot * ofAdd b.normCoroot) = 1 at hx
  rw [map_mul] at hx
  rcases sign_of_square hx with h | h
  · have hm : b.normCoroot ∈ T.preLattice κ := Submodule.subset_span ⟨b, Or.inl ⟨h, rfl⟩⟩
    exact (T.preLattice κ).add_mem hm hm
  · exact Submodule.subset_span ⟨b, Or.inr ⟨h, Or.inl hs, rfl⟩⟩

/-- The first factorization of Labesse II.4.4 from the formula for the images of coroots. -/
theorem preFactor_of_stableCorootImage (hc : StableCorootImageStatement.{u}) :
    PreFactorStatement.{u} := by
  intro F _ _ L G hG θ D X hX T hT a g hg κ P hk
  apply P.factor_of_coroots X.R.coverI.isSimplyConnectedCover.isSimplyConnected X.R.maxSsc g
  intro p hp
  obtain ⟨b, hb⟩ := hc hG D X hX T hT a g hg p hp
  exact in_preLattice κ _ (hk p.2) b hb

end Langlands.Stabilization.TwistedElliptic
