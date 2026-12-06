module


public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.AlgebraicGeometry.Morphisms.Affine
public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.Data.ENat.BigOperators
public import Mathlib.LinearAlgebra.TensorProduct.Quotient
public import Mathlib.RingTheory.KrullDimension.Regular
public import Mathlib.RingTheory.Localization.Algebra
public import Mathlib.RingTheory.Nakayama
public import Mathlib.RingTheory.OrderOfVanishing.Basic
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.LocallyFreeRank
public import StacksFrontier.AlgebraicGeometry.Chow.MeromorphicOrder.Stalk
public import StacksFrontier.AlgebraicGeometry.Morphisms.Support.AffineOpen
public import StacksFrontier.AlgebraicGeometry.Chow.RationalEquivalence.FlatPullbackPrincipalDivisor
public import StacksFrontier.AlgebraicGeometry.Chow.FlatPullback.PrimeDivisorDimension
public import StacksFrontier.AlgebraicGeometry.Chow.RelativeDimension
public import StacksFrontier.AlgebraicGeometry.Chow.ZeroSchemePullback.LocalEquation
public import StacksFrontier.AlgebraicGeometry.CoherentPullback.Basic
import StacksFrontier.AlgebraicGeometry.DivisorFlatPullback.Basic
public import StacksFrontier.AlgebraicGeometry.Divisors.AssociatedPoints.PullbackStalk
public import StacksFrontier.AlgebraicGeometry.Divisors.AssociatedPoints.Support
public import StacksFrontier.AlgebraicGeometry.Divisors.CartierRegular.FrameSections
public import StacksFrontier.AlgebraicGeometry.Divisors.EffectiveCartier
public import StacksFrontier.AlgebraicGeometry.Divisors.EffectiveCartier.Codimension
public import StacksFrontier.AlgebraicGeometry.Divisors.EffectiveCartierAffineLocal
public import StacksFrontier.AlgebraicGeometry.Divisors.FittingIdeals.Basic
public import StacksFrontier.AlgebraicGeometry.Groupoids.IdealSheafComap
public import StacksFrontier.AlgebraicGeometry.KerDetected.RingColimit
public import StacksFrontier.AlgebraicGeometry.ModuleDescent.InvertibleInput
public import StacksFrontier.AlgebraicGeometry.Perfect.SupportPullback.Basic
public import StacksFrontier.RingTheory.CohenMacaulay.Dimension
public import StacksFrontier.RingTheory.Depth.Dimension
public import StacksFrontier.RingTheory.Ideal.AssociatedPrime.Support
public import StacksFrontier.RingTheory.Spectrum.Prime.IrreducibleComponents
public import StacksFrontier.RingTheory.Support.Finite
public import StacksFrontier.AlgebraicGeometry.Blowup.ReesAlgebra.ChartMembership
import StacksFrontier.AlgebraicGeometry.Divisors.EffectiveCartierStalk.Stalkwise

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# Gysin classes of cycles as sums of intersections

Local lengths, the reduced closure of a point, and the Gysin class of a cycle none of whose
components lies in `D` as the class of the sum of its intersections with `D`.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory

universe u

namespace Stacks.Chow

open TopologicalSpace

open scoped TensorProduct

-- The stalk of an ideal sheaf at a point is `AlgebraicGeometry.IdealSheafData.stalk`
-- (StacksFrontier/AlgebraicGeometry/Divisors/FittingIdeals/Basic.lean:63).

universe v w

open CategoryTheory.Limits Opposite

private lemma ker_subscheme_stalkMap_eq_map_ideal
    {X : Scheme.{u}} (D : X.IdealSheafData) (U : X.affineOpens)
    (y : D.subscheme) (hy : D.subschemeι y ∈ U.1) :
    RingHom.ker (D.subschemeι.stalkMap y).hom =
      (D.ideal U).map (X.presheaf.germ U.1 (D.subschemeι y) hy).hom := by
  let V : D.subscheme.affineOpens := ⟨D.subschemeι ⁻¹ᵁ U.1, U.2.preimage D.subschemeι⟩
  let p := U.2.primeIdealOf ⟨D.subschemeι y, hy⟩
  let q := V.2.primeIdealOf ⟨y, hy⟩
  let f := (D.subschemeι.app U.1).hom
  let : Algebra Γ(X, U.1) (X.presheaf.stalk (D.subschemeι y)) :=
    X.presheaf.algebra_section_stalk ⟨D.subschemeι y, hy⟩
  let : Algebra Γ(D.subscheme, V.1) (D.subscheme.presheaf.stalk y) :=
    D.subscheme.presheaf.algebra_section_stalk ⟨y, hy⟩
  let : IsLocalization.AtPrime (X.presheaf.stalk (D.subschemeι y)) p.asIdeal :=
    U.2.isLocalization_stalk ⟨D.subschemeι y, hy⟩
  let : IsLocalization.AtPrime (D.subscheme.presheaf.stalk y) q.asIdeal :=
    V.2.isLocalization_stalk ⟨y, hy⟩
  have hp : q.asIdeal.comap f = p.asIdeal := by
    have h := IsAffineOpen.comap_primeIdealOf_appLE U.1 U.2 V.1 V.2
      (show V.1 ≤ D.subschemeι ⁻¹ᵁ U.1 from le_rfl) (show y ∈ V.1 from hy)
    simpa [Scheme.Hom.appLE, f, p, q, V, Functor.map_id] using congrArg PrimeSpectrum.asIdeal h
  have hcomp : p.asIdeal.primeCompl.map f = q.asIdeal.primeCompl := by
    simpa only [hp] using
      Ideal.map_primeCompl_comap_of_surjective f (D.subschemeι_app_surjective U) q.asIdeal
  have heq := IsLocalization.map_unique (M := p.asIdeal.primeCompl)
    (Q := D.subscheme.presheaf.stalk y) (g := f)
    (hcomp.symm ▸ p.asIdeal.primeCompl.le_comap_map)
    (D.subschemeι.stalkMap y).hom (fun a => D.subschemeι.germ_stalkMap_apply U.1 y hy a)
  rw [← heq, IsLocalization.ker_map _ f hcomp]
  rw [D.ker_subschemeι_app U]
  rfl

/-- Every point of an open subset of `X` has an affine open neighbourhood contained in it on which
an invertible module is trivial, together with the resulting trivialization of its sections. -/
theorem exists_affine_frame_subset (X : Scheme.{u}) (L : X.Modules)
    [AlgebraicGeometry.SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property L]
    (x : X) (V : X.Opens) (hx : x ∈ V) :
    ∃ (U : X.affineOpens)
      (_ : L.over U.1 ≅ SheafOfModules.unit (X.ringCatSheaf.over U.1))
      (_ : Γ(L, U.1) ≃ₗ[Γ(X, U.1)] Γ(X, U.1)),
      x ∈ U.1 ∧ U.1 ≤ V := by
  classical
  have hfree :=
    (Stacks.ModuleDescent.isInvertible_iff_isFiniteLocallyFreeOfRank_one X L).mp inferInstance
  obtain ⟨q, hq, hrank⟩ := hfree.exists_isFiniteLocallyFreeOfRankData
  have hxcover : x ∈ ⨆ i, q.X i := by
    rw [(Opens.coversTop_iff X q.X).mp q.coversTop]
    simp
  rw [TopologicalSpace.Opens.mem_iSup] at hxcover
  obtain ⟨i, hxi⟩ := hxcover
  have hxmeet : x ∈ V ⊓ q.X i := ⟨hx, hxi⟩
  obtain ⟨_, ⟨W, hW, rfl⟩, hxW, hWmeet⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open hxmeet (V ⊓ q.X i).isOpen
  let U : X.affineOpens := ⟨W, hW⟩
  have hWsubset : (U : X.Opens) ≤ V ⊓ q.X i := by
    intro y hy
    exact hWmeet hy
  have hUV : (U : X.Opens) ≤ V := hWsubset.trans inf_le_left
  have hUqi : (U : X.Opens) ≤ q.X i := hWsubset.trans inf_le_right
  let : IsIso (q.generators i).π := hq.isIso i
  let e₁ := (hrank i).some
  let eIndex : (q.generators i).I ≃ PUnit.{u + 1} := e₁.trans (Equiv.equivPUnit _)
  let eFree := (SheafOfModules.freeFunctor
    (R := X.ringCatSheaf.over (q.X i))).mapIso eIndex.toIso
  let eUnit := Limits.coproductUniqueIso
    (fun _ : PUnit.{u + 1} => SheafOfModules.unit (X.ringCatSheaf.over (q.X i)))
  let eV : L.over (q.X i) ≅ SheafOfModules.unit
      (X.ringCatSheaf.over (q.X i)) :=
    (asIso (q.generators i).π).symm ≪≫ eFree ≪≫ eUnit
  let f : (U : X.Opens) ⟶ q.X i := homOfLE hUqi
  let F := SheafOfModules.overMap X.ringCatSheaf f
  let eU : L.over U.1 ≅ SheafOfModules.unit (X.ringCatSheaf.over U.1) :=
    ((SheafOfModules.overFunctorMap X.ringCatSheaf f).app L).symm ≪≫
      F.mapIso eV ≪≫ SheafOfModules.overMapUnitIso f
  let z := Opposite.op (Over.mk (𝟙 (U : X.Opens)))
  let eΓ : Γ(L, U) ≃ₗ[Γ(X, U)] Γ(X, U) :=
    ((_root_.SheafOfModules.evaluation (X.ringCatSheaf.over U.1) z).mapIso eU).toLinearEquiv
  exact ⟨U, eU, eΓ, hxW, hUV⟩

/-- At a point of the zero scheme of a global section `s` of an invertible module, the germ of the
frame coordinate of `s` on a trivializing affine open lies in the maximal ideal of the local
ring. -/
lemma frame_coordinate_mem_maximalIdeal
    (X : Scheme.{u}) (L : X.Modules)
    [AlgebraicGeometry.SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property L]
    (s : L.sections) (U : X.affineOpens)
    (eU : L.over U.1 ≅ SheafOfModules.unit (X.ringCatSheaf.over U.1))
    (x : X) (hxU : x ∈ U.1)
    (hxD : x ∈ (Stacks.Divisors.zeroScheme X L (s.eval (.op ⊤))).support) :
    (X.presheaf.germ U.1 x hxU).hom
      (Stacks.Divisors.frameSections X L eU
        (L.presheaf.map (homOfLE le_top).op (s.eval (.op ⊤)))) ∈
      IsLocalRing.maximalIdeal (X.presheaf.stalk x) := by
  let D := Stacks.Divisors.zeroScheme X L (s.eval (.op ⊤))
  let e := Stacks.Divisors.frameSections X L eU
  let a := e (L.presheaf.map (homOfLE le_top).op (s.eval (.op ⊤)))
  have hgen : D.ideal U = Ideal.span ({a} : Set Γ(X, U.1)) :=
    Stacks.Divisors.zeroScheme_ideal_of_trivialization X L (s.eval (.op ⊤)) U e a rfl
  have hxZero : x ∈ X.zeroLocus (U := U.1) (D.ideal U : Set Γ(X, U.1)) :=
    (D.mem_support_iff_of_mem hxU).mp hxD
  rw [Scheme.mem_zeroLocus_iff] at hxZero
  have haI : a ∈ D.ideal U := by
    rw [hgen]
    exact Ideal.subset_span (by simp [a])
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
  exact fun ha => hxZero a haI ((X.mem_basicOpen a x hxU).mpr ha)

/-- On a trivializing affine open, the kernel of the stalk map of the zero scheme of a global
section `s` of an invertible module is generated by the germ of the frame coordinate of `s`. -/
lemma ker_zeroScheme_stalkMap_of_frame
    (X : Scheme.{u}) (L : X.Modules)
    [AlgebraicGeometry.SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property L]
    (s : L.sections) (U : X.affineOpens)
    (eU : L.over U.1 ≅ SheafOfModules.unit (X.ringCatSheaf.over U.1))
    (y : (Stacks.Divisors.zeroScheme X L (s.eval (.op ⊤))).subscheme)
    (hy : (Stacks.Divisors.zeroScheme X L (s.eval (.op ⊤))).subschemeι y ∈ U.1) :
    RingHom.ker ((Stacks.Divisors.zeroScheme X L (s.eval (.op ⊤))).subschemeι.stalkMap y).hom =
      Ideal.span {(X.presheaf.germ U.1 _ hy).hom
                    (Stacks.Divisors.frameSections X L eU
                      (L.presheaf.map (homOfLE le_top).op (s.eval (.op ⊤))))} := by
  rw [ker_subscheme_stalkMap_eq_map_ideal _ U y hy,
    Stacks.Divisors.zeroScheme_ideal_of_trivialization X L (s.eval (.op ⊤)) U
      (Stacks.Divisors.frameSections X L eU) _ rfl,
    Ideal.map_span, Set.image_singleton]

open CategoryTheory.Limits Opposite

attribute [local instance] Classical.propDecidable

end Stacks.Chow
