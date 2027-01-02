import Langlands.Stabilization.TwistedElliptic.CentralZSquare
import Langlands.Stabilization.TwistedElliptic.CentralCocenterIndices
import Langlands.Stabilization.TwistedElliptic.InducedCentralLiftingProof

/-! # Comparing indices across a square of z-extensions -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic.CentralSequence

open GroupScheme Global AdelicGroupPoints

universe u

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 150000
set_option maxRecDepth 4000

variable {F : Type u} [Field F] [NumberField F]
    {B H A C : GroupScheme (Spec (CommRingCat.of F))}
    {K Z : CommGroupScheme (Spec (CommRingCat.of F))}
    {k : K.toGrp ⟶ B} {π : B ⟶ H} {q : A ⟶ B} {p : A ⟶ C} {r : C ⟶ H}
    {j : K.toGrp ⟶ A} {a : Z.toGrp ⟶ A} {b : Z.toGrp ⟶ C}

omit [NumberField F] in
/-- The two restriction indices have the same change factor, the index of
the sum of the two character kernels in the upper left corner. -/
theorem characterIndex_square (hp : CentralSequence j p) (hq : IsZExtension a q)
    (hC : IsConnectedReductive C) (hj : j ≫ q = k) (ha : a ≫ p = b) :
    characterIndex k * characterIndex a = characterIndex b * characterIndex j := by
  have := hq.source_reductive.isAffineHom
  have := hq.target_reductive.isAffineHom
  have := hC.isAffineHom
  have : IsAffine A.X.left := isAffine_of_isAffineHom A.X.hom
  have : IsAffine B.X.left := isAffine_of_isAffineHom B.X.hom
  have : IsAffine C.X.left := isAffine_of_isAffineHom C.X.hom
  have : QuasiCompact q.hom.hom.left := inferInstance
  have : QuasiCompact p.hom.hom.left := inferInstance
  rw [← hj, ← ha]
  unfold characterIndex
  rw [characterRestrict_comp, characterRestrict_comp, AddMonoidHom.range_comp,
    AddMonoidHom.range_comp, (of_z hq).character_exact, hp.character_exact,
    AddSubgroup.index_map, AddSubgroup.index_map, sup_comm]
  ac_rfl

/-- An induced extension on either side preserves the adelic index if its
kernel on the right lifts through the horizontal arrow. -/
theorem adelicIndex_square (hq : IsZExtension a q) (hr : IsZExtension b r)
    (ha : a ≫ p = b) (e : q ≫ π = p ≫ r) : adelicIndex p = adelicIndex π := by
  have sq := (inducedCentralLifting a q hq.induced (of_z hq)
    hq.source_reductive hq.target_reductive).1
  have sr := inducedCentralLifting b r hr.induced (of_z hr)
    hr.source_reductive hr.target_reductive
  let P := (AdelicGroupPoints.map F A C p).toMonoidHom
  let R := (AdelicGroupPoints.map F C H r).toMonoidHom
  let Q := (AdelicGroupPoints.map F A B q).toMonoidHom
  let G := (AdelicGroupPoints.map F B H π).toMonoidHom
  have ker : R.ker ≤ rationalSubgroup F C ⊔ P.range := by
    intro x hx
    obtain ⟨z,hz⟩ := (CocenterIntegration.kernel_iff hr.quotient x).mpr hx
    apply Subgroup.mem_sup_right
    refine ⟨AdelicGroupPoints.map F Z.toGrp A a z, ?_⟩
    exact (map_comp_apply_of_hom (p := p) a z).symm.trans (by rw [ha]; exact hz)
  have comm : R.comp P = G.comp Q := by
    apply MonoidHom.ext
    intro x
    exact (map_comp_apply_of_hom (p := r) p x).symm.trans
      (by rw [← e, map_comp_apply_of_hom]; rfl)
  change (rationalSubgroup F C ⊔ P.range).index = (rationalSubgroup F H ⊔ G.range).index
  have rat : (rationalSubgroup F C).map R = rationalSubgroup F H := sr.2.1
  have top : Q.range = ⊤ := MonoidHom.range_eq_top.mpr sq
  rw [← Subgroup.index_map_eq _ sr.1 ker, Subgroup.map_sup, rat, MonoidHom.map_range,
    comm, MonoidHom.range_comp, top, Subgroup.map_top]

end Langlands.Stabilization.TwistedElliptic.CentralSequence
