import Langlands.Stabilization.TwistedElliptic.EndoscopicRoots
import Langlands.Stabilization.TwistedElliptic.LeftExtension

/-! # The pre-endoscopic torus and the abelianized endoscopic complex -/

noncomputable section

open CategoryTheory AlgebraicGeometry Multiplicative
open scoped CategoryTheory.MonObj NumberField NumberField.AdeleRing

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Endoscopy Endoscopy.LocalDuality Endoscopy.TwistedConjugacy GeometricRoot Adelic

universe u

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {F : Type u} [Field F] {L : QuasiSplitChart F}

/-- A torus mapping to `U` by the prescribed inclusion of cocharacter lattices.
The inclusion need not be saturated. -/
structure LatticeTorus (U : CommGroupScheme (Spec (CommRingCat.of F)))
    (Y : Submodule ℤ (X U)) where
  A : CommGroupScheme (Spec (CommRingCat.of F))
  torus : IsTorus A.toGrp
  i : A.toGrp ⟶ U.toGrp
  injective : Function.Injective fun x : X A => x ≫ geomTorusMap i
  image : ∀ x : X U, x ∈ Y ↔ ∃ y : X A, y ≫ geomTorusMap i = x

/-- Galois descent for a sublattice in an anisotropic torus. -/
def PreTorusStatement : Prop :=
  ∀ {F : Type u} [Field F] [NumberField F] (U : CommGroupScheme (Spec (CommRingCat.of F)))
    (Y : Submodule ℤ (X U)), IsTorus U.toGrp → IsAnisotropic U.toGrp →
    (∀ σ : Gal F, ∀ x ∈ Y, latticeAction U σ x ∈ Y) →
    Nonempty (LatticeTorus U Y) ∧ (∀ P : LatticeTorus U Y, IsAnisotropic P.A.toGrp) ∧
    ∀ P Q : LatticeTorus U Y, ∃! e : P.A.toGrp ≅ Q.A.toGrp, e.hom ≫ Q.i = P.i

variable [NumberField F]

namespace EndoscopicTorus

variable (T : EndoscopicTorus L) (κ : T.DualPoint)

abbrev PreTorus := LatticeTorus T.Usc (T.preLattice κ)

theorem preTorus_properties (hr : EndoscopicRootsStatement.{u}) (hp : PreTorusStatement.{u})
    (hT : T.Elliptic) : Nonempty (T.PreTorus κ) ∧
    (∀ P : T.PreTorus κ, IsAnisotropic P.A.toGrp) ∧
    ∀ P Q : T.PreTorus κ, ∃! e : P.A.toGrp ≅ Q.A.toGrp, e.hom ≫ Q.i = P.i :=
  hp T.Usc (T.preLattice κ) T.torusUsc hT (fun σ _ =>
    T.preLattice_stable κ ((hr T).2 κ) σ)

theorem trivial_classes (x : T.R.tori.classes.A) : x = 1 := by
  change Classes T.R.Ssc at x
  induction x using QuotientGroup.induction_on with
  | _ y =>
    change proj T.R.Ssc y = 1
    rw [T.trivial _ y, map_one]

variable {T κ} (P : T.PreTorus κ)

/-- The complex `[Tκ → Tsc → V]` obtained by eliminating the fixed subgroup. -/
def preComplex : ThreeTori F where
  A := P.A
  B := T.R.Tsc
  C := T.R.V
  torusA := P.torus
  torusB := T.R.maxTsc.1
  torusC := T.R.torusV
  f := P.i ≫ T.j
  g := T.R.r ≫ T.R.v
  complex U x := by
    rw [Grp.comp_hom_hom, Category.assoc, ← Category.assoc]
    exact T.fixed_zero U (x ≫ P.i.hom.hom)

omit [NumberField F] in
theorem pre_value (x : X P.A) : κ.val (ofAdd (x ≫ geomTorusMap P.i)) = 1 :=
  T.preLattice_value κ ((P.image _).mpr ⟨x,rfl⟩)

theorem pre_classMap (x : Classes P.A) :
    classMap (P.i ≫ T.j) x = classMap T.j (classMap P.i x) := by
  induction x using QuotientGroup.induction_on with
  | _ y =>
    change proj T.R.Tsc (y ≫ P.i.hom.hom ≫ T.j.hom.hom) =
      proj T.R.Tsc ((y ≫ P.i.hom.hom) ≫ T.j.hom.hom)
    rw [Category.assoc]

theorem pre_zero (x : Classes P.A) : T.R.tori.classes.g (classMap (P.i ≫ T.j) x) = 1 := by
  rw [pre_classMap, T.classMap_zero]

/-- Coefficients in adelic classes, displayed as a left extension. -/
def preClasses : CoeffComplex (Gal F) :=
  T.R.tori.classes.prepend (classMap (P.i ≫ T.j)) (classMap_action (P.i ≫ T.j)) (pre_zero P)

set_option maxHeartbeats 800000

/-- The arrow from the original class group into the abelianized complex. -/
def toPre : T.R.ClassH0 →* (preClasses P).H0 :=
  (T.R.tori.classes.inclusion (classMap (P.i ≫ T.j)) (classMap_action (P.i ≫ T.j))
    (pre_zero P) T.trivial_classes).onH0

/-- Edge from the common degree zero torus. -/
def preEdge : Adelic.Points T.R.V 𝔸[F] →* (preClasses P).H0 :=
  (toPre P).comp T.R.tori.classEdge

theorem preEdge_eq (x : Adelic.Points T.R.V 𝔸[F]) :
    preEdge P x = (preClasses P).edge ((proj T.R.V).comp (extend T.R.V.toGrp))
      (fun σ y => congrArg (proj T.R.V) (action_extend T.R.V.toGrp σ y)) x := rfl

/-- The map from first cohomology induced by the inclusion of cocharacter lattices. -/
def preFirst : First P.A →* First T.Usc :=
  mapContinuousH1Hom (classMap P.i) (classMap_action P.i)

theorem pre_fromH1 (c : First P.A) :
    T.R.tori.classes.fromH1 (classMap (P.i ≫ T.j)) (classMap_action (P.i ≫ T.j))
      (pre_zero P) c = T.fromFixed (preFirst P c) := by
  obtain ⟨z,hz,e⟩ := c.property
  rw [← (Subtype.ext e : lcClass z hz = c)]
  change _ = T.R.tori.classes.fromH1 (classMap T.j) (classMap_action T.j) T.classMap_zero
    (lcClass (mapCocycle (classMap P.i) (classMap_action P.i) z) (hz.comp _))
  rw [CoeffComplex.fromH1_lcClass, CoeffComplex.fromH1_lcClass]
  exact congrArg _ (Subtype.ext (Prod.ext rfl (Prod.ext (funext fun σ =>
    pre_classMap P (z.val σ)) rfl)))

theorem toPre_exact (x : T.R.ClassH0) :
    toPre P x = 1 ↔ ∃ c, T.fromFixed (preFirst P c) = x := by
  refine (T.R.tori.classes.inclusion_exact (classMap (P.i ≫ T.j)) (classMap_action (P.i ≫ T.j))
    (pre_zero P) T.trivial_classes x).trans ?_
  exact exists_congr fun c => (congrArg (· = x) (pre_fromH1 P c)).to_iff

theorem toPre_surjective (hd : AdelicCoefficientStatement.{u})
    (h : CoeffComplex.VanishesTwo (Gal F) (Classes P.A)) : Function.Surjective (toPre P) :=
  T.R.tori.classes.inclusion_surjective (classMap (P.i ≫ T.j)) (classMap_action (P.i ≫ T.j))
    (pre_zero P) T.trivial_classes h ((hd (F := F)).1 (preComplex P)).2

end EndoscopicTorus

end Langlands.Stabilization.TwistedElliptic
