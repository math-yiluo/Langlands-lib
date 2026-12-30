import Langlands.Stabilization.TwistedElliptic.GeometricCoroot
import Langlands.GroupScheme.Quaternionic.ScalarEvenReductive
import Langlands.GroupScheme.OrthogonalMatrix.CorootLattice
import Langlands.GroupScheme.OrthogonalMatrix.Semisimple
import Langlands.GroupScheme.OddOrthogonalMatrix.CorootLattice
import Langlands.GroupScheme.OddOrthogonalMatrix.Reductive
import Langlands.GroupScheme.OddOrthogonalMatrix.CharZeroReductive
import Langlands.GroupScheme.Derived.SemisimplePerfectProof

/-! # The localization order for geometric orthogonal models -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Quaternionic AlgebraicFundamentalGroup Elliptic Coefficient

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 150000
set_option maxRecDepth 4000

variable {F : Type} [Field F]

section Kernel

variable {O B : GroupScheme (Spec (CommRingCat.of F))}
  [Smooth O.X.hom] [IsAffineHom O.X.hom] [IsCommMonObj B.X] [IsSeparated B.X.hom]
  (χ : O ⟶ B) [ConnectedSpace (kernel χ).X.left]

/-- A connected kernel of a character is the identity component when that
component is semisimple. -/
def semisimpleComponentKernelIso (h : IsSemisimple (identityComponent O)) :
    kernel χ ≅ identityComponent O := by
  let j := identityComponentι O
  have he : SubgroupFunctor.range (kernelι χ) = SubgroupFunctor.range j := by
    apply le_antisymm
    · intro T x hx
      obtain ⟨y, rfl⟩ := SubgroupFunctor.mem_range.mp hx
      refine SubgroupFunctor.mem_range.mpr ⟨y ≫ (IdentityComponent.factor O (kernelι χ)).hom.hom, ?_⟩
      rw [Category.assoc, ← Grp.comp_hom_hom, IdentityComponent.factor_identityComponentι]
    · have ht := derivedSubgroup_le_range_kernelι (j ≫ χ)
      rw [semisimplePerfect F _ h] at ht
      intro T x hx
      obtain ⟨y, rfl⟩ := SubgroupFunctor.mem_range.mp hx
      have hy := (mem_range_kernelι_iff (j ≫ χ) y).mp (ht T (by trivial))
      apply (mem_range_kernelι_iff χ _).mpr
      rw [Category.assoc]
      exact hy
  exact SubgroupFunctor.IsRepresentedBy.isoOfIsRepresentedBy
    (F := SubgroupFunctor.range j) (i := kernelι χ) (i₂ := j)
    ⟨kernelι_mono _, he⟩ ⟨(IdentityComponent.isClosedSubgroup_identityComponentι O).mono_overHom, rfl⟩

end Kernel

variable [CharZero F] {G : GroupScheme (Spec (CommRingCat.of F))}
  (hG : IsConnectedReductive G) {l : Type} [Fintype l] [DecidableEq l]

local notation "K" => AlgebraicClosure F

open OrthogonalMatrix in
theorem trivial_of_evenOrthogonal (hl : 3 ≤ Fintype.card l)
    (φ : overClosure G ≅ identityComponent (groupScheme l (CommRingCat.of K))) :
    (fundamentalGroupGalois F G K hG).ker = ⊤ := by
  have : Nontrivial l := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have hH := isConnectedReductive_identityComponent l K
  have hT := SymplecticMatrix.isSplitTorus_diagonalTorus l K
  have hi := isMaximalTorus_identityTorus l K
  obtain ⟨_, _, P, hP, -⟩ := rootDatumExistence K _ hH _ hT _ hi
  exact trivial_of_geometricCoroot hG hH P φ.symm hT hi hP (corootQuotientEquiv hP hl)

open OddOrthogonalMatrix in
theorem trivial_of_oddOrthogonal [Nontrivial l] (φ : overClosure G ≅ groupScheme l K) :
    (fundamentalGroupGalois F G K hG).ker = ⊤ := by
  have hH := identityReductive l K
  have hT := (isSplitSubtorus_diagonalTorus l K).1
  have hi := isMaximalTorus_identityTorus l K
  obtain ⟨_, _, P, hP, -⟩ := rootDatumExistence K _ hH _ hT _ hi
  have := connectedSpace_charZero l K
  exact trivial_of_geometricCoroot hG hH P (IdentityComponent.connectedIso _ ≪≫ φ.symm)
    hT hi hP (corootQuotientEquiv hP)

section Scalar

open FirstKindInvolution

variable {m : ℕ} [NeZero (2 * m)] {q : (scalar F).QuadraticForms (Fin (2 * m))}

/-- The scalar determinant-one model in split orthogonal coordinates. -/
def evenOrthogonalIso (hm : 2 ≤ m) (hq : (scalar F).IsNondegenerateQuadratic q) :
    overClosure ((scalar F).normOneIsometryGroup q) ≅
      identityComponent (OrthogonalMatrix.groupScheme (Fin m) (CommRingCat.of K)) := by
  have : Nontrivial (Fin m) := Fintype.one_lt_card_iff_nontrivial.mp (by
    rw [Fintype.card_fin]
    exact hm)
  let O := (scalar F).isometryGroup q
  have hft : LocallyOfFiniteType O.X.hom := by
    have : IsClosedImmersion ((scalar F).isometryGroupι q).hom.hom.left :=
      (scalar F).isClosedSubgroup_isometryGroupι q
    unfold O
    rw [← ((scalar F).isometryGroupι q).hom.hom.w]
    infer_instance
  have : Smooth O.X.hom := affineCartierSmooth F _ inferInstance hft
  have hs : Nonempty (overClosure O ≅ OrthogonalMatrix.groupScheme (Fin m) (CommRingCat.of K)) := by
    unfold O
    obtain ⟨Q, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    rw [isNondegenerateQuadratic_scalar_mk_iff] at hq
    exact OrthogonalMatrix.nonempty_splittingIso (L := K) (Fintype.card_fin _) Q hq
  let e := IdentityComponent.baseChangeIso O (algebraMap F K) ≪≫ IdentityComponent.mapIso hs.some
  have hsem : IsSemisimple (identityComponent O) := IsSemisimple.of_fieldExtension («K» := K)
    (IsSemisimple.of_iso e (OrthogonalMatrix.isSemisimple_identityComponent (Fin m) K))
  have : IsSeparated (Gm (Spec (CommRingCat.of F))).X.hom := by
    have : IsSeparated Gm.overSpecZ.{0}.hom := by
      change IsSeparated (Spec.map _)
      infer_instance
    change IsSeparated (Limits.pullback.snd _ (Gm.toSpecZ _))
    infer_instance
  let χ := (scalar F).isometryGroupι q ≫ CentralSimpleUnits.reducedNormHom F (Matrix (Fin (2 * m)) (Fin (2 * m)) F)
  have : ConnectedSpace (kernel χ).X.left := (reductive_scalarEven_normOne q hq).connectedSpace
  exact (GroupScheme.baseChange (toAlgebraicClosure F)).mapIso
    (semisimpleComponentKernelIso χ hsem) ≪≫ e

omit [CharZero F] in
theorem shaOrder_of_evenSpecialOrthogonal [NumberField F]
    (hm : 3 ≤ m) (hq : (scalar F).IsNondegenerateQuadratic q)
    (e : G ≅ (scalar F).normOneIsometryGroup q) : HasShaOrder hG := by
  let φ := (GroupScheme.baseChange (toAlgebraicClosure F)).mapIso e ≪≫
    evenOrthogonalIso (by omega) hq
  exact (shaOrder_iff_hasse_of_trivial hG
    (trivial_of_evenOrthogonal hG (by simpa using hm) φ)).mpr (hasse_of_specialOrthogonal hq e)

end Scalar

end Langlands.Stabilization.TwistedElliptic
