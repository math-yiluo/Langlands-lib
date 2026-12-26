import Langlands.Stabilization.TwistedElliptic.EndoscopicRootsGeometry
import Langlands.Stabilization.TwistedElliptic.Prenorm
import Langlands.GroupScheme.Absolute.RegularCocharacterBorelProof
import Langlands.GroupScheme.Absolute.BorelFieldExtensionFields
import Langlands.GroupScheme.Reductive.StarActionQuasiSplitRoots
import Langlands.GroupScheme.Rational.CrossTorusLieTransport
import Langlands.GroupScheme.InnerAutomorphismHom

/-! # A regular cocharacter whose signs on the roots are preserved by the twist -/

noncomputable section

open CategoryTheory AlgebraicGeometry CategoryTheory.MonoidalCategory
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic.EndoscopicTorus

open GroupScheme GeometricRoot

universe u

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

/-- A homomorphism whose points lie in the points of a monomorphism factors through it. -/
theorem exists_lift_of_range_le {S : Scheme.{u}} {P Q R : GroupScheme S} (j : P ⟶ Q)
    [Mono j.hom.hom] (g : R ⟶ Q) (h : SubgroupFunctor.range g ≤ SubgroupFunctor.range j) :
    ∃ f : R ⟶ P, f ≫ j = g := by
  obtain ⟨y, hy⟩ := SubgroupFunctor.mem_range.mp ((SubgroupFunctor.le_def.mp h) R.X
    (SubgroupFunctor.mem_range.mpr ⟨𝟙 _, Category.id_comp _⟩))
  have : IsMonHom y :=
    { one_hom := by
        apply (cancel_mono j.hom.hom).mp
        rw [Category.assoc, hy, IsMonHom.one_hom, IsMonHom.one_hom]
      mul_hom := by
        apply (cancel_mono j.hom.hom).mp
        rw [Category.assoc, hy, IsMonHom.mul_hom, Category.assoc, IsMonHom.mul_hom,
          tensorHom_comp_tensorHom_assoc, hy] }
  exact ⟨Grp.homMk y, Grp.hom_ext _ _ hy⟩

theorem range_comp_le {S : Scheme.{u}} {P Q R : GroupScheme S} (f : R ⟶ P) (j : P ⟶ Q) :
    SubgroupFunctor.range (f ≫ j) ≤ SubgroupFunctor.range j := by
  intro U x hx
  obtain ⟨y, rfl⟩ := SubgroupFunctor.mem_range.mp hx
  exact SubgroupFunctor.mem_range.mpr ⟨y ≫ f.hom.hom, by simp⟩

variable {F : Type u} [Field F] {L : QuasiSplitChart F} (T : EndoscopicTorus L)

theorem lft_overClosure : LocallyOfFiniteType (overClosure L.group).X.hom := by
  have := L.quasiSplit.isConnectedReductive.smooth
  change LocallyOfFiniteType (Limits.pullback.snd L.group.X.hom (toAlgebraicClosure F))
  infer_instance

/-- A regular cocharacter of the geometric torus whose sign on each root is that on its image
under the twist. -/
theorem exists_regular_twist :
    letI := isAffineHom_overClosure (L := L)
    ∃ ν : Adelic.X T.R.T,
      IsRegularCocharacter (T := geometric T.R.T)
        ((GroupScheme.baseChange (toAlgebraicClosure F)).map T.R.t) ν ∧
      ∀ α ∈ roots (T := geometric T.R.T) ((GroupScheme.baseChange (toAlgebraicClosure F)).map T.R.t),
        (0 < latticePairing (geometric T.R.T) (geomTorusMap T.twistT.inv ≫ α) ν ↔
          0 < latticePairing (geometric T.R.T) α ν) := by
  let := isAffineHom_overClosure (L := L)
  let := lft_overClosure (L := L)
  obtain ⟨-, PP, hr⟩ := T.admissible
  obtain ⟨hB, -, f, hf⟩ := PP.pair
  have : IsClosedImmersion PP.b.hom.hom.left := hB.isClosedSubgroup
  have : Mono PP.b.hom.hom := Over.mono_of_mono_left _
  have : IsAffineHom PP.borel.X.hom := BorelFieldExtension.isAffineHom_source hB.isClosedSubgroup
  let tb := (GroupScheme.baseChange (toAlgebraicClosure F)).map T.R.t
  obtain ⟨f0, hf0⟩ := exists_lift_of_range_le PP.b tb (by
    change SubgroupFunctor.range tb ≤ _
    rw [show SubgroupFunctor.range tb = SubgroupFunctor.range PP.t from hr, ← hf]
    exact range_comp_le f PP.b)
  obtain ⟨ν, hreg, hrep⟩ := (regularCocharacterBorel (AlgebraicClosure F) _
    (QuasiSplitChart.reductiveClosure L) (geometric T.R.T) tb T.geom_split T.geom_maximal).2.2
    PP.borel PP.b f0 hB hf0
  -- the twist restricted to the Borel subgroup
  let τ := L.actionAt 1
  have hτ : τ.hom = ((GroupScheme.baseChange (toAlgebraicClosure F)).mapIso L.twist).hom := by
    change (L.twistClosure ≪≫ (overClosure L.group).innerIso ((geomEquiv L.group).symm 1)).hom = _
    rw [Iso.trans_hom, map_one, innerIso_one_hom, Category.comp_id]
  have h1 : SubgroupFunctor.range (PP.b ≫ τ.hom) ≤ SubgroupFunctor.range PP.b :=
    PP.preservesBorel.le
  have h2 : SubgroupFunctor.range (PP.b ≫ τ.inv) ≤ SubgroupFunctor.range PP.b := by
    intro U x hx
    obtain ⟨y, rfl⟩ := SubgroupFunctor.mem_range.mp hx
    have hy : y ≫ PP.b.hom.hom ∈ (SubgroupFunctor.range (PP.b ≫ τ.hom)).carrier U := by
      rw [PP.preservesBorel]
      exact SubgroupFunctor.mem_range.mpr ⟨y, rfl⟩
    obtain ⟨z, hz⟩ := SubgroupFunctor.mem_range.mp hy
    refine SubgroupFunctor.mem_range.mpr ⟨z, ?_⟩
    rw [Grp.comp_hom_hom, ← Category.assoc, ← hz, Grp.comp_hom_hom, Category.assoc,
      Category.assoc, ← Grp.comp_hom_hom τ.hom τ.inv, Iso.hom_inv_id, Grp.id_hom_hom,
      Category.comp_id]
  obtain ⟨g1, hg1⟩ := exists_lift_of_range_le PP.b _ h1
  obtain ⟨g2, hg2⟩ := exists_lift_of_range_le PP.b _ h2
  have hcancel : ∀ {Z : GroupScheme _} (a b : Z ⟶ PP.borel), a ≫ PP.b = b ≫ PP.b → a = b :=
    fun a b h => Grp.hom_ext _ _ ((cancel_mono PP.b.hom.hom).mp
      (by rw [← Grp.comp_hom_hom, ← Grp.comp_hom_hom, h]))
  let fB : PP.borel ≅ PP.borel :=
    { hom := g1
      inv := g2
      hom_inv_id := hcancel _ _ (by
        rw [Category.assoc, hg2, ← Category.assoc, hg1, Category.assoc, Iso.hom_inv_id,
          Category.comp_id, Category.id_comp])
      inv_hom_id := hcancel _ _ (by
        rw [Category.assoc, hg1, ← Category.assoc, hg2, Category.assoc, Iso.inv_hom_id,
          Category.comp_id, Category.id_comp]) }
  have hcomp : f0 ≫ fB.hom = CommGroupScheme.groupHom T.twistGeom.hom ≫ f0 := by
    apply hcancel
    change f0 ≫ g1 ≫ PP.b = _
    rw [hg1, ← Category.assoc, hf0, hτ, T.tbar_twist, Category.assoc, hf0]
  refine ⟨ν, hreg, fun α hα => ?_⟩
  have hθ := (roots_mem_of_transport_iff T.twistGeom
    ((GroupScheme.baseChange (toAlgebraicClosure F)).mapIso L.twist) T.tbar_twist α).mpr hα
  have hB1 := StarActionQuasiSplit.mem_roots_iff_of_isRepresentedBy_parabolic_of_comp
    T.geom_split PP.b f0 tb hf0 ν hrep hreg α
  have hB2 := StarActionQuasiSplit.mem_roots_iff_of_isRepresentedBy_parabolic_of_comp
    T.geom_split PP.b f0 tb hf0 ν hrep hreg (characterLattice.congr T.twistGeom α)
  have hB3 := roots_mem_of_transport_iff T.twistGeom fB hcomp α
  change 0 < latticePairing (geometric T.R.T) (characterLattice.congr T.twistGeom α) ν ↔ _
  constructor
  · intro h
    exact (hB1.mp (hB3.mp (hB2.mpr ⟨hθ, h⟩))).2
  · intro h
    exact (hB2.mp (hB3.mpr (hB1.mpr ⟨hα, h⟩))).2

end Langlands.Stabilization.TwistedElliptic.EndoscopicTorus
