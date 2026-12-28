import Langlands.Stabilization.TwistedElliptic.MatchedSubgroups
import Langlands.Stabilization.TwistedElliptic.RationalMatching
import Langlands.Stabilization.TwistedElliptic.GeomAdelicDescent
import Langlands.Stabilization.TwistedElliptic.CriterionTransporter

/-! # From test isomorphisms to matching enlarged points -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Adelic Global TorusResolution Centralizer GaloisH1

universe u

variable {F : Type u} [Field F] [NumberField F]
    {G I : GroupScheme (Spec (CommRingCat.of F))} [Smooth I.X.hom] [IsAffineHom I.X.hom]
    {i : I ⟶ G} {T : TorusResolution i} {Q : AdelicPair T}
    {θ : G ≅ G} {L : QuasiSplitChart F} {D : TwistedInnerForm θ L}
    {q : Geom L.group} {M : StableModel L q} {R : TorusResolution M.i} {P : Enlargement M R}
    {e : Geom G → Geom L.group} {A : T.Alignment R e}
    {w : Geom L.group}

namespace TestIso

variable {H : GroupScheme (Spec (CommRingCat.of F))} {f : TestIso G H}

omit [Smooth I.X.hom] [IsAffineHom I.X.hom] in
theorem Square.wide {J : GroupScheme (Spec (CommRingCat.of F))} {b : TestIso I J}
    {j : J ⟶ H} (h : b.Square f i j) (x : WidePoints I) :
    f.wide (wideMap i x) = wideMap j (b.wide x) := h (𝟙 _) x

omit [Smooth I.X.hom] [IsAffineHom I.X.hom] in
theorem Square.comp {J K N : GroupScheme (Spec (CommRingCat.of F))} {b : TestIso I J}
    {c : TestIso K N} {j : J ⟶ H} {m : K ⟶ I} {n : N ⟶ J}
    (h : b.Square f i j) (h' : c.Square b m n) : c.Square f (m ≫ i) (n ≫ j) := by
  intro U u k
  rw [Grp.comp_hom_hom, Grp.comp_hom_hom, ← Category.assoc, ← Category.assoc, h, h']

theorem Matches.gal {P : AdelicPair R} {g : TestIso G L.group} {x : WidePoints Q.H} {y : WidePoints P.H}
    (h : g.Matches Q P (𝟙 _) x y) (σ : Gal F) (d : WidePoints L.group)
    (hd : ∀ ⦃U : Over (Spec (CommRingCat.of F))⦄ (p : U ⟶ geomAdelicSpec F) (a : U ⟶ G.X),
      g.atTest p a = (p ≫ d) * g.atTest (p ≫ sigmaSpec σ) a * (p ≫ d)⁻¹) :
    g.Matches Q P (𝟙 _) (action Q.H σ x)
      (wideMap P.j d * action P.H σ y * (wideMap P.j d)⁻¹) := by
  intro U p a ha
  rw [Category.comp_id, hd, MonObj.comp_mul, MonObj.comp_mul, GrpObj.comp_inv]
  have hy := h (p ≫ sigmaSpec σ) a (by rw [Category.assoc]; exact ha)
  rw [Category.assoc, Category.comp_id] at hy
  have hj : P.HasPart (p ≫ wideMap P.j d) (p ≫ d) := by
    change P.HasPart (p ≫ d ≫ P.j.hom.hom) _
    rw [← Category.assoc]
    exact P.hasPart_j _
  exact (hj.mul hy).mul hj.inv

end TestIso

namespace TorusResolution.Alignment

/-- Description of an alignment before adjoining the two auxiliary central tori.
The Galois condition compares the evaluations on the same test with two
structure maps to the geometric adeles. -/
structure TestMaps (A : T.Alignment R e) (D : TwistedInnerForm θ L) (w : Geom L.group) where
  group : TestIso G L.group
  subgroup : group.Identifies i M.i
  torus : TestIso T.T.toGrp R.T.toGrp
  quotient : TestIso T.V.toGrp R.V.toGrp
  ambient : TestIso T.CG R.CG
  stable : TestIso T.CI R.CI
  squareT : torus.Square group T.t R.t
  squareV : torus.Square quotient T.v R.v
  squareG : ambient.Square group (T.πG ≫ T.dG) (R.πG ≫ R.dG)
  squareI : stable.Square ambient T.lift R.lift
  onS : ∀ s, stable.wide (wideMap T.s s) = wideMap R.s (atWide A.a.hom s)
  onT : ∀ t, ambient.wide (wideMap T.tsc t) = wideMap R.tsc (atWide A.b.hom t)
  onV : ∀ v, quotient.wide v = atWide A.c.hom v
  translate : ∀ ⦃U : Over (Spec (CommRingCat.of (AlgebraicClosure F)))⦄
    (u : U ⟶ Enlargement.wideTest F) (a : (Over.map (toAlgebraicClosure F)).obj U ⟶ G.X),
    let v := (Over.map (toAlgebraicClosure F)).map u ≫
      (Lie.affineBaseTestIso F (AlgebraicClosure F) (GeomAdeles F)).hom
    let h := v ≫ diagonal L.group (onPoints M.i A.k * w)
    group.atTest v a = h * Enlargement.psi D a * h⁻¹
  gal : ∀ σ : Gal F, ∀ ⦃U : Over (Spec (CommRingCat.of F))⦄
    (p : U ⟶ geomAdelicSpec F) (a : U ⟶ G.X),
    let d := p ≫ diagonal L.group (D.translatedCochain (onPoints M.i A.k * w) σ)
    group.atTest p a = d * group.atTest (p ≫ sigmaSpec σ) a * d⁻¹

namespace TestMaps

variable (N : A.TestMaps D w)

/-- Restrict the maps on tests to the geometric adelic points of the covers. -/
def covers : A.Covers where
  stable := N.stable.wide
  ambient := N.ambient.wide
  lift := N.squareI.wide
  onS := N.onS
  onT := N.onT

end TestMaps

end TorusResolution.Alignment

end Langlands.Stabilization.TwistedElliptic
