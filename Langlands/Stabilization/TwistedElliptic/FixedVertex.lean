import Langlands.Stabilization.TwistedElliptic.AbsoluteClass

/-! # Fixed-torus restriction of the absolute Weil class -/

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField Multiplicative
open scoped CategoryTheory.MonObj NumberField

namespace Langlands.Stabilization.TwistedElliptic.TorusClass.AtLevel

open GroupScheme Elliptic Elliptic.GlobalTateNakayama Elliptic.AdelicLocalization
open Endoscopy Endoscopy.LocalDuality ClassFieldTheory.Global TorusDual WeilChain
open TwistedConjugacy
open _root_.Langlands.Global
open scoped Adelic

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 120000
set_option maxRecDepth 3500

attribute [local instance] relativeIdeleClassAction FiniteGaloisLayer.galoisTopology levelFintype

variable {F : Type} [Field F] [NumberField F] (E : Level F)
  {T : CommGroupScheme (Spec (CommRingCat.of F))}
  (ht : SplitsAt T E)
  (c : RelativeIdeleCocycle F E) (hc : c.cohomologyClass = arithmeticClasses F E)

private theorem of_witness (K : Type) [Field K] [NumberField K] [Algebra F K]
    [Algebra K (AlgebraicClosure F)] [IsScalarTower F K (AlgebraicClosure F)] [IsGalois F K]
    [Fintype Gal(K/F)]
    (hs : IsSplitTorus ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj T).toGrp)
    (y : cocharacterLattice ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj T))
    (a : RelativeIdeleCocycle F K) (b : Gal(K/F) × Gal(K/F) → Ideles K)
    (hn : (∑ g : Gal(K/F), cocharacterLattice.galoisRepresentation F K T g y) = 0)
    (ha : a.cohomologyClass = Adelic.fundamentalClasses F K)
    (hb : ∀ p, QuotientGroup.mk (b p) = a p)
    (z : Cocycle (Gal F) (Adelic.Classes T)) (hz : IsLocallyConstant z.val)
    (he : ∀ σ : Gal F, z.val σ = Adelic.tateCochain T K y b (σ.restrictNormal K)) :
    Adelic.TateImage T (cocharacterLattice.towerExtension F K (AlgebraicClosure F) T y)
      (lcClass z hz) :=
  ⟨K, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, hs, y, a, b, rfl, hn, ha, hb, z, hz, rfl, he⟩

private theorem eval_one (y : latRep F T E) (b : Gal(E/F) × Gal(E/F) → Ideles E)
    (hb : ∀ p, QuotientGroup.mk (b p) = c p) (σ : Gal F) :
    one E ht c.toCocycle₂ y σ = adelicTateCochain F T E y b (resE F E σ) :=
  congrArg Additive.toMul (evalTensor_normZeroCochain F T E ht c b hb y (resE F E σ))

private theorem ideleValue_eq (K : Type) [Field K] [NumberField K] [Algebra F K]
    [Algebra K (AlgebraicClosure F)] [IsScalarTower F K (AlgebraicClosure F)]
    (y : cocharacterLattice ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj T))
    (a : Ideles K) :
    adelicEvaluation F T K y a = Adelic.ideleValue T K y a := rfl

private theorem tate_eq (K : Type) [Field K] [NumberField K] [Algebra F K]
    [Algebra K (AlgebraicClosure F)] [IsScalarTower F K (AlgebraicClosure F)]
    [Fintype Gal(K/F)]
    (y : cocharacterLattice ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj T))
    (b : Gal(K/F) × Gal(K/F) → Ideles K) (g : Gal(K/F)) :
    adelicTateCochain F T K y b g = Adelic.tateCochain T K y b g := by
  let i : TorusAdeleQuotient F T →* Adelic.Classes T := MonoidHom.id _
  change i (adelicTateCochain F T K y b g) = _
  rw [adelicTateCochain, map_prod, Adelic.tateCochain]
  exact Finset.prod_congr rfl fun t _ => ideleValue_eq K
    (cocharacterLattice.galoisRepresentation F K T (g * t) y) (b (g,t))

include hc in
private theorem of_level (y : latRep F T E) (hy : norm E y = 0)
    (z : Cocycle (Gal F) (Adelic.Classes T)) (hz : IsLocallyConstant z.val)
    (he : z.val = one E ht c.toCocycle₂ y) :
    Adelic.TateImage T (extend (T := T) E y) (lcClass z hz) := by
  choose b hb using fun g => QuotientGroup.mk_surjective (c g)
  exact of_witness E ht y c b hy hc hb z hz fun σ =>
    (congrFun he σ).trans ((eval_one E ht c y b hb σ).trans (tate_eq E y b (resE F E σ)))

include hc in
theorem tateImage_one (x : Lattice T) (hx : norm E (finiteLattice E ht x).toAdd = 0) :
    ∃ (z : Cocycle (Gal F) (Adelic.Classes T)) (hz : IsLocallyConstant z.val),
      Adelic.TateImage T x.toAdd (lcClass z hz) ∧ z.val = one E ht c.toCocycle₂ (finiteLattice E ht x).toAdd := by
  let y := (finiteLattice E ht x).toAdd
  let z : Cocycle (Gal F) (Adelic.Classes T) := ⟨one E ht c.toCocycle₂ y, fun σ τ =>
    (tateAt_cocycle E ht c x hx σ τ).symm.trans (mul_comm _ _)⟩
  have hz : IsLocallyConstant z.val := one_lc E ht c.toCocycle₂ y
  refine ⟨z,hz,?_,rfl⟩
  have hy : extend (T := T) E y = x.toAdd :=
    (TorusShaLattice.latticeEquiv E.1 T ht).apply_symm_apply x.toAdd
  exact hy ▸ of_level E ht c hc y hx z hz rfl

variable {L : QuasiSplitChart F} (T₀ : EndoscopicTorus L) (h : T₀.Elliptic)
  (hu : SplitsAt T₀.Usc E) (hr : SplitsAt T₀.R.Tsc E) (hv : SplitsAt T₀.R.V E)
  {W : Type*} [Group W] (p : W →* Gal F) (q : W →* c.Extension)
  (hq : ∀ w, (q w).right = resE F E (p w))

local notation "f₀" => T₀.R.r ≫ T₀.R.v

omit [NumberField F] in
theorem push_fixed (x : Lattice T₀.Usc) : push f₀ (push T₀.j x) = 1 := by
  let B := CommGroupScheme.baseChange (algebraBaseMap F (AlgebraicClosure F))
  let a : T₀.Usc ⟶ T₀.R.Tsc := Additive.ofMul T₀.j
  let b : T₀.R.Tsc ⟶ T₀.R.V := Additive.ofMul f₀
  have hz : a ≫ b = 0 := by
    change T₀.j ≫ f₀ = 0
    apply Grp.hom_ext
    have he := T₀.fixed_zero _ (𝟙 T₀.Usc.toGrp.X)
    rw [Category.id_comp] at he
    exact he
  apply toAdd.injective
  change (x.toAdd ≫ B.map a) ≫ B.map b = 0
  rw [Category.assoc, ← Functor.map_comp, hz, Functor.map_zero, Limits.comp_zero]

/-- A cocharacter of the fixed torus gives a cycle with no Weil bars. -/
def fixedVertex (x : Lattice T₀.Usc) : ChainCycles p f₀ :=
  ⟨vertex (push T₀.j x), vertex_cycle p f₀ (push_fixed T₀ x)⟩

include h hr hv in
theorem norm_fixed (x : Lattice T₀.Usc) : norm E (finiteLattice E hu x).toAdd = 0 := by
  have hz := vertex_zero E (MonoidHom.id (Gal F)) T₀ h hr hv
    (fixedVertex T₀ (MonoidHom.id (Gal F)) x)
  change norm E (finiteLattice E hr (push T₀.j x)).toAdd = 0 at hz
  rw [finite_push T₀.j E hu hr, ← post_norm] at hz
  apply (TorusShaLattice.latticeEquiv E.1 T₀.Usc hu).injective
  apply T₀.j_comp_injective
  change cocharacterMap T₀.j (extend E _) = cocharacterMap T₀.j (extend E 0)
  rw [← extend_post, hz, map_zero, map_zero, map_zero]

include hc hu in
theorem transfer_fixedVertex (x : Lattice T₀.Usc) :
    ∃ y, Adelic.TateImage T₀.Usc x.toAdd y ∧
      transfer E c p q hq T₀ h hr hv (fixedVertex T₀ p x) = T₀.fromFixed y := by
  have hx := norm_fixed E T₀ h hu hr hv x
  obtain ⟨z,hz,he,hs⟩ := tateImage_one E hu c hc x hx
  refine ⟨_,he,?_⟩
  rw [EndoscopicTorus.fromFixed, CoeffComplex.fromH1_lcClass]
  apply congrArg T₀.R.tori.classes.classOf
  refine Subtype.ext (Prod.ext rfl (Prod.ext (funext fun σ => ?_) ?_))
  · change one E hr c.toCocycle₂ (finiteLattice E hr (push T₀.j x)).toAdd σ =
      coeffMap T₀.j (z.val σ)
    rw [hs, one_map T₀.j E hu hr, finite_push T₀.j E hu hr]
  · change WeilChain.evaluate (barAt E hv c q) 1 (vertex (push T₀.j x)) = 1
    rw [evaluate_vertex]
    rfl

variable {h₀ : FundamentalClass.Restriction arithmeticClasses}
  (S : WeilMapSystem arithmeticClasses F (AlgebraicClosure F) h₀)
  (D : EndoscopicPair L) (hd : D.Elliptic) (hu' : SplitsAt D.torus.Usc E)
  (hr' : SplitsAt D.torus.R.Tsc E) (hv' : SplitsAt D.torus.R.V E)
  {κ : D.torus.DualPoint} (hi : D.Induces κ)
  (π : S.WeilGroup →* Gal F) (hπ : π = S.toGalois.toMonoidHom)

include hi hu' in
/-- The vertex of every representative of the character class restricts to
exactly the geometric dual point induced by the endoscopic pair. -/
theorem characterClass_restrict (z : cycles π (D.torus.R.r ≫ D.torus.R.v))
    (hz : classOf π (D.torus.R.r ≫ D.torus.R.v) z =
      characterClass S E π hπ D.torus hd hr' hv' D.character) :
    pull D.torus.j z.val.2 = κ.val := by
  refine MonoidHom.ext fun x => ?_
  have hp := pairing_vertex π (D.torus.R.r ≫ D.torus.R.v) z (push_fixed D.torus x)
  rw [hz, pairing_characterClass] at hp
  obtain ⟨y,hy,he⟩ := transfer_fixedVertex E (ClassExtension.representative (arithmeticClasses F E))
    (ClassExtension.cohomologyClass_representative _) D.torus hd hu' hr' hv' π
    (S.toLevel E).toMonoidHom (fun w => by rw [hπ]; exact level_compatible E S w) x
  exact hp.symm.trans ((congrArg (fun t => Circle.toUnits (D.character t)) he).trans
    (hi x.toAdd y hy).symm)

end Langlands.Stabilization.TwistedElliptic.TorusClass.AtLevel
