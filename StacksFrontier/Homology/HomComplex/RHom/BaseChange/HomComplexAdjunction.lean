module

public import Mathlib.Algebra.Homology.HomotopyCategory.HomComplex
public import Mathlib.CategoryTheory.Adjunction.Mates
public import Mathlib.CategoryTheory.Adjunction.Unique
public import Mathlib.CategoryTheory.Functor.Derived.PointwiseRightDerived
public import Mathlib.CategoryTheory.Monoidal.Closed.Basic
public import Mathlib.Tactic.CrossRefAttribute
public import StacksFrontier.Algebra.Category.ModuleCat.Monoidal.LargeUniverse
public import StacksFrontier.Algebra.Homology.DerivedCategory.DerivedLimits
public import StacksFrontier.Algebra.Homology.KFlat
public import StacksFrontier.Homology.ExtendScalars.Flat
public import StacksFrontier.Homology.HomComplex.Basic
public import StacksFrontier.Homology.HomComplex.DerivedAdjunction
public import StacksFrontier.Homology.HomComplex.DerivedInternalHom
public import StacksFrontier.Homology.KFlat.LargeUniverse
public import StacksFrontier.Homology.Tor.DerivedChangeOfRings
public import StacksFrontier.Homology.Tor.DerivedChangeOfRingsAdjunction
public import StacksFrontier.Homology.Tor.DerivedTensor
public import StacksFrontier.Homology.TorAmplitude.Comparison
public import StacksFrontier.Algebra.Homology.PseudoCoherent
public import StacksFrontier.Homology.HomComplex.Currying
public import StacksFrontier.Homology.HomComplex.DerivedTensorHom
public import StacksFrontier.Homology.KFlat.Flat
public import StacksFrontier.Homology.KFlat.Resolution
public import StacksFrontier.Homology.KFlat.ScalarBaseChange
public import StacksFrontier.Homology.Perfect.Defs
public import StacksFrontier.Homology.PseudoCoherent.Basic
public import StacksFrontier.Homology.TensorComplex.Monoidal
public import StacksFrontier.Homology.TorAmplitude.KFlatRepresentative
public import StacksFrontier.Homology.TensorComplex.TensorUnitIso
public import StacksFrontier.Homology.HomComplex.RHom.BaseChange.ProjectionFormula
import all StacksFrontier.Homology.HomComplex.RHom.BaseChange.BaseChangeMap
import all StacksFrontier.Homology.HomComplex.RHom.BaseChange.ProjectionFormula

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# Base change and tensor--Hom adjunction on Hom complexes

The base-change map on Hom complexes along `f : R → A` and its projection compatibility, the
naturality of the canonical Hom model, the chain-level tensor--Hom adjunction for Hom complexes,
and its scalar-extension form `Stacks.DerivedHom.BaseChangeIso.tensorExtendScalarsIso`.
-/

open StacksDraft.DerivedHom.Construction (KInjectiveObjects Q_map_surjective_of_isKInjective
    postcomp_bijective postcomp_quasiIso_of_homotopyEquivalence precomp_bijective
    precomp_quasiIso_of_homotopyEquivalence)

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open CochainComplex CochainComplex.HomComplex StacksDraft.DerivedHom

namespace Stacks.DerivedHom.BaseChangeIso

universe uR uA uM

attribute [local instance] HasDerivedCategory.standard
attribute [local instance] RingHomInvPair.of_ringEquiv RingHomInvPair.of_ringEquiv_symm

open scoped TensorProduct ChangeOfRings

open DiagonalModel

section HomComplexBaseChange

open CochainComplex CochainComplex.HomComplex
open scoped TensorProduct ChangeOfRings

set_option backward.isDefEq.respectTransparency false

variable {R : Type uR} {A : Type uA} [CommRing R] [CommRing A] (f : R →+* A)

/-- Extension of scalars along `f` is an additive functor. -/
local instance : (ModuleCat.extendScalars.{uR, uA, uM} f).Additive := by
  let := f.toAlgebra
  constructor
  intro X Y a b
  apply ModuleCat.ExtendScalars.hom_ext
  intro x
  change (1 : A) ⊗ₜ[R,f] (a x + b x) =
    (1 : A) ⊗ₜ[R,f] a x + (1 : A) ⊗ₜ[R,f] b x
  exact TensorProduct.tmul_add _ _ _

/-- Extending the coefficients of a homogeneous map is linear over the source ring. -/
private def extendCochainLinearMap
    (K L : CochainComplex (ModuleCat.{max uR uA uM} R) ℤ) (n : ℤ) :
    Cochain K L n →ₗ[R]
      (ModuleCat.restrictScalars.{max uR uA uM, uR, uA} f).obj
        (ModuleCat.of A (Cochain ((CochainComplex.extendScalarsLarge.{uM, uR, uA} f).obj K)
          ((CochainComplex.extendScalarsLarge.{uM, uR, uA} f).obj L) n)) where
  toFun z := z.map (ModuleCat.extendScalars.{uR, uA, max uR uA uM} f)
  map_add' z w := Cochain.map_add z w _
  map_smul' r z := by
    apply Cochain.ext
    intro p q hpq
    apply ModuleCat.ExtendScalars.hom_ext
    intro x
    change (1 : A) ⊗ₜ[R,f] (r • (z.v p q hpq) x) =
      f r • ((1 : A) ⊗ₜ[R,f] (z.v p q hpq) x)
    let := f.toAlgebra
    rw [TensorProduct.tmul_smul, ← algebraMap_smul A r]
    rfl

/-- The coefficient map from the Hom complex commutes with its differential. -/
private def homComplexExtendScalarsMap
    (K L : CochainComplex (ModuleCat.{max uR uA uM} R) ℤ) :
    HomComplexR R K L ⟶ (CochainComplex.restrictScalarsLarge.{uM, uR, uA} f).obj
      (HomComplexR A ((CochainComplex.extendScalarsLarge.{uM, uR, uA} f).obj K)
        ((CochainComplex.extendScalarsLarge.{uM, uR, uA} f).obj L)) where
  f n := ModuleCat.ofHom
    (Y := (ModuleCat.restrictScalars.{max uR uA uM, uR, uA} f).obj
      ((HomComplexR A ((CochainComplex.extendScalarsLarge.{uM, uR, uA} f).obj K)
        ((CochainComplex.extendScalarsLarge.{uM, uR, uA} f).obj L)).X n))
    (extendCochainLinearMap.{uR, uA, uM} f K L n)
  comm' n m _ := ModuleCat.hom_ext (LinearMap.ext fun z ↦
    δ_map n m z (ModuleCat.extendScalars.{uR, uA, max uR uA uM} f))

/-- Scalar extension of Hom complexes is the adjoint of extension of coefficients. -/
private def homComplexBaseChange
    (K L : CochainComplex (ModuleCat.{max uR uA uM} R) ℤ) :
    (CochainComplex.extendScalarsLarge.{uM, uR, uA} f).obj (HomComplexR R K L) ⟶
      HomComplexR A ((CochainComplex.extendScalarsLarge.{uM, uR, uA} f).obj K)
        ((CochainComplex.extendScalarsLarge.{uM, uR, uA} f).obj L) :=
  (((ModuleCat.extendRestrictScalarsAdj.{max uR uM, uR, uA} f).stacksMapHomologicalComplex
    (.up ℤ)).homEquiv _ _).symm (homComplexExtendScalarsMap.{uR, uA, uM} f K L)

/-- On a tensor with scalar one, base change extends each component of the cochain. -/
private lemma homComplexBaseChange_f_one_tmul
    (K L : CochainComplex (ModuleCat.{max uR uA uM} R) ℤ)
    (n : ℤ) (z : Cochain K L n) :
    (homComplexBaseChange.{uR, uA, uM} f K L).f n ((1 : A) ⊗ₜ[R,f] z) =
      z.map (ModuleCat.extendScalars.{uR, uA, max uR uA uM} f) :=
  congrArg (fun g => g.f n z)
    ((((ModuleCat.extendRestrictScalarsAdj.{max uR uM, uR, uA} f).stacksMapHomologicalComplex
      (.up ℤ)).homEquiv _ _).apply_symm_apply (homComplexExtendScalarsMap.{uR, uA, uM} f K L))

/-- The base-change map sends a pure tensor to the scalar multiple of the extended cochain. -/
private lemma homComplexBaseChange_f_tmul
    (K L : CochainComplex (ModuleCat.{max uR uA uM} R) ℤ)
    (n : ℤ) (a : A) (z : Cochain K L n) :
    (homComplexBaseChange.{uR, uA, uM} f K L).f n (a ⊗ₜ[R,f] z) =
      a • z.map (ModuleCat.extendScalars.{uR, uA, max uR uA uM} f) := by
  rw [show a ⊗ₜ[R,f] z = a • ((1 : A) ⊗ₜ[R,f] z :
      (ModuleCat.extendScalars f).obj (ModuleCat.of R (Cochain K L n))) from by
    change a ⊗ₜ[R,f] z = (a * 1) ⊗ₜ[R,f] z
    rw [mul_one]]
  exact ((homComplexBaseChange.{uR, uA, uM} f K L).f n).hom.map_smul a
    ((1 : A) ⊗ₜ[R,f] z) |>.trans (congrArg (a • ·)
      (homComplexBaseChange_f_one_tmul.{uR, uA, uM} f K L n z))

/-- On homogeneous tensors, base change is the usual scalar-extension evaluation. -/
private lemma homComplexBaseChange_f_tmul_v
    (K L : CochainComplex (ModuleCat.{max uR uA uM} R) ℤ)
    (n : ℤ) (a b : A) (z : Cochain K L n)
    (p q : ℤ) (hpq : p + n = q) (x : K.X p) :
    (((homComplexBaseChange.{uR, uA, uM} f K L).f n (a ⊗ₜ[R,f] z)).v p q hpq)
        (b ⊗ₜ[R,f] x) =
      (a * b) ⊗ₜ[R,f] (z.v p q hpq) x := by
  rw [homComplexBaseChange_f_tmul]
  change a • ((ModuleCat.extendScalars f).map (z.v p q hpq) (b ⊗ₜ[R,f] x)) = _
  rw [ModuleCat.ExtendScalars.map_tmul, ModuleCat.ExtendScalars.smul_tmul]

/-- The scalar-adjunction comparison sends the base-changed cochain to tensor evaluation. -/
private lemma homComplexChangeOfRingsMap_baseChange_f_tmul
    (K L I : CochainComplex (ModuleCat.{max uR uA uM} R) ℤ)
    (J : CochainComplex (ModuleCat.{max uR uA uM} A) ℤ)
    (j : (CochainComplex.extendScalarsLarge.{uM, uR, uA} f).obj L ⟶ J)
    (q : (CochainComplex.restrictScalarsLarge.{uM, uR, uA} f).obj J ⟶ I)
    (n : ℤ) (a : A) (z : Cochain K L n) (p r : ℤ) (hpr : p + n = r)
    (x : K.X p) :
    (((Stacks.DerivedHom.BaseChange.homComplexChangeOfRingsMap.{uR, uA, uM} f K J I q).f n
      ((Stacks.HomComplex.TensorHomMap.postcomp A _ _ J j).f n
        ((homComplexBaseChange.{uR, uA, uM} f K L).f n (a ⊗ₜ[R,f] z)))).v p r hpr) x =
      q.f r (j.f r (a ⊗ₜ[R,f] (z.v p r hpr) x)) := by
  rw [Stacks.DerivedHom.BaseChange.homComplexChangeOfRingsMap_f_apply]
  rw [ModuleCat.comp_apply, ModuleCat.extendRestrictScalarsAdj_homEquiv_apply]
  change q.f r (((((homComplexBaseChange.{uR, uA, uM} f K L).f n
    (a ⊗ₜ[R,f] z)).comp (Cochain.ofHom j) (add_zero n)).v p r hpr)
      ((1 : A) ⊗ₜ[R,f] x)) = _
  rw [Cochain.comp_zero_cochain_v, Cochain.ofHom_v, ModuleCat.comp_apply,
    homComplexBaseChange_f_tmul_v, mul_one]

end HomComplexBaseChange

section HomComplexProjection

universe u

open CategoryTheory.MonoidalCategory CochainComplex CochainComplex.HomComplex
open scoped TensorProduct ChangeOfRings

set_option backward.isDefEq.respectTransparency false

/-- The scalar-extension comparison of Hom complexes is the tensor--Hom diagonal
under the termwise projection formula. -/
private lemma homComplexBaseChange_projection
    {R A : Type u} [CommRing R] [CommRing A] (f : R →+* A)
    (K L I : CochainComplex (ModuleCat.{u} R) ℤ)
    (J : CochainComplex (ModuleCat.{u} A) ℤ)
    (j : (CochainComplex.extendScalarsLarge f).obj L ⟶ J)
    (q : (CochainComplex.restrictScalarsLarge f).obj J ⟶ I) :
    let B := (CochainComplex.singleFunctor (ModuleCat.{u} R) 0).obj
      ((ModuleCat.restrictScalars f).obj (ModuleCat.of A A))
    (CochainComplex.restrictScalarsLarge f).map
        (homComplexBaseChange f K L ≫
          Stacks.HomComplex.TensorHomMap.postcomp A _ _ J j) ≫
        Stacks.DerivedHom.BaseChange.homComplexChangeOfRingsMap f K J I q =
      (extensionRestrictionComplexIso f).hom.app (HomComplexR R K L) ≫
        Stacks.HomComplex.TensorHomComparison.theta B L K ≫
        Stacks.HomComplex.TensorHomMap.postcomp R K (B ⊗ L) I
          ((extensionRestrictionComplexIso f).inv.app L ≫
            (CochainComplex.restrictScalarsLarge f).map j ≫ q) := by
  let B := (CochainComplex.singleFunctor (ModuleCat.{u} R) 0).obj
    ((ModuleCat.restrictScalars f).obj (ModuleCat.of A A))
  ext n : 1
  apply ModuleCat.hom_ext
  apply TensorProduct.ext'
  intro a z
  change A at a
  change Cochain K L n at z
  apply Cochain.ext
  intro p r hpr
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change (((Stacks.DerivedHom.BaseChange.homComplexChangeOfRingsMap f K J I q).f n
      ((Stacks.HomComplex.TensorHomMap.postcomp A _ _ J j).f n
        ((homComplexBaseChange f K L).f n (a ⊗ₜ[R,f] z)))).v p r hpr) x = _
  rw [homComplexChangeOfRingsMap_baseChange_f_tmul]
  simp only [HomologicalComplex.comp_f, ModuleCat.hom_comp, LinearMap.comp_apply]
  rw [extensionRestrictionComplexIso_hom_app_f]
  change _ = (((Stacks.HomComplex.TensorHomMap.postcomp R K (B ⊗ L) I
    ((extensionRestrictionComplexIso f).inv.app L ≫
      (CochainComplex.restrictScalarsLarge f).map j ≫ q)).f n
      ((Stacks.HomComplex.TensorHomComparison.theta B L K).f n
        ((HomologicalComplex.ιTensorObj B (HomComplexR R K L) 0 n n (zero_add n))
          (TensorProduct.tmul R (show B.X 0 from a) z)))).v p r hpr) x
  change _ = ((((Stacks.HomComplex.TensorHomComparison.theta B L K).f n _).comp
    (Cochain.ofHom ((extensionRestrictionComplexIso f).inv.app L ≫
      (CochainComplex.restrictScalarsLarge f).map j ≫ q)) (add_zero n)).v p r hpr) x
  rw [Cochain.comp_zero_cochain_v, Cochain.ofHom_v, ModuleCat.comp_apply]
  change _ = ((extensionRestrictionComplexIso f).inv.app L ≫
    (CochainComplex.restrictScalarsLarge f).map j ≫ q).f r
      (((Stacks.HomComplex.TensorHomComparison.thetaDeg B L K n)
        ((HomologicalComplex.ιTensorObj B (HomComplexR R K L) 0 n n (zero_add n))
          (TensorProduct.tmul R (show B.X 0 from a) z))).v p r hpr x)
  rw [Stacks.HomComplex.TensorHomComparison.theta_apply]
  simp only [Stacks.HomComplex.TensorHomComparison.canonicalC_apply]
  have he := congrArg (fun g => g.f r (a ⊗ₜ[R,f] (z.v p r hpr) x))
    ((extensionRestrictionComplexIso f).app L).hom_inv_id
  rw [HomologicalComplex.comp_f, ModuleCat.comp_apply, Iso.app_hom,
    extensionRestrictionComplexIso_hom_app_f] at he
  change ((extensionRestrictionComplexIso f).inv.app L).f r
    ((HomologicalComplex.ιTensorObj B L 0 r r (zero_add r))
      (TensorProduct.tmul R (show B.X 0 from a) ((z.v p r hpr) x))) =
    a ⊗ₜ[R,f] (z.v p r hpr) x at he
  have he' (s : ℤ) (h0 : 0 + s = r) (hp : p + n = s) :
      ((extensionRestrictionComplexIso f).inv.app L).f r
        ((HomologicalComplex.ιTensorObj B L 0 s r h0)
          (TensorProduct.tmul R (show B.X 0 from a) ((z.v p s hp) x))) =
        a ⊗ₜ[R,f] (z.v p r hpr) x := by
    have hs : s = r := by simpa using h0
    cases hs
    exact he
  simp only [HomologicalComplex.comp_f, ModuleCat.comp_apply]
  apply congrArg (fun y => q.f r (j.f r y))
  exact (he' (r - 0) (by omega) (by omega)).symm

end HomComplexProjection

section HomModelComparison

universe u

end HomModelComparison

section ComplexAdjunction

universe u

open CochainComplex HomComplex CategoryTheory.MonoidalCategory
open scoped TensorProduct

set_option backward.isDefEq.respectTransparency false

/-- The degreewise scalar adjunction on Hom complexes. -/
private abbrev homComplexScalarAdjunction {R A : Type u} [CommRing R] [CommRing A]
    (f : R →+* A) (K : CochainComplex (ModuleCat.{u} R) ℤ)
    (J : CochainComplex (ModuleCat.{u} A) ℤ) :=
  Stacks.DerivedHom.BaseChange.homComplexChangeOfRingsMap.{u, u, u} f K J
    ((CochainComplex.restrictScalarsLarge f).obj J) (𝟙 _)

/-- The scalar-adjunction map on a homogeneous cochain is the termwise adjunction. -/
private lemma homComplexScalarAdjunction_f_apply
    {R A : Type u} [CommRing R] [CommRing A] (f : R →+* A)
    (K : CochainComplex (ModuleCat.{u} R) ℤ)
    (J : CochainComplex (ModuleCat.{u} A) ℤ) (n : ℤ)
    (z : Cochain ((CochainComplex.extendScalarsLarge f).obj K) J n)
    (p r : ℤ) (hpr : p + n = r) :
    (((homComplexScalarAdjunction f K J).f n) z).v p r hpr =
      (ModuleCat.extendRestrictScalarsAdj f).homEquiv (K.X p) (J.X r) (z.v p r hpr) := by
  rw [Stacks.DerivedHom.BaseChange.homComplexChangeOfRingsMap_f_apply]
  simp only [HomologicalComplex.id_f]
  erw [Category.comp_id]

end ComplexAdjunction

end Stacks.DerivedHom.BaseChangeIso

end
