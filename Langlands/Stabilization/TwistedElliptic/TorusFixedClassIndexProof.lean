import Langlands.Stabilization.TwistedElliptic.TorusFixedBoundary
import Langlands.Stabilization.TwistedElliptic.CentralRationalIndicesProof
import Langlands.Stabilization.TwistedElliptic.SplitClassQuotient

/-! # Comparing the adelic index with the index on invariant classes -/

open CategoryTheory AlgebraicGeometry

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Adelic KernelLevel CentralSequence Global

universe u

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 100000
set_option maxRecDepth 3000

namespace FixedBoundary

private theorem index_identity {A B C : Type*} [CommGroup A] [CommGroup B] [CommGroup C]
    (I : Subgroup A) (J : Subgroup B) (k : A →* B) (p : B →* C)
    (hk : I ≤ J.comap k) (hp : p.ker = k.range) :
    (J.map p).index * I.index = I.relIndex (J.comap k) * J.index * p.range.index := by
  rw [Subgroup.index_map, hp, ← Subgroup.relIndex_mul_index hk,
    ← Subgroup.relIndex_mul_index (show J ≤ J ⊔ k.range from le_sup_left), Subgroup.relIndex_sup_left,
    Subgroup.index_comap]
  ac_rfl

variable {F : Type u} [Field F] [NumberField F]
    {K B H : CommGroupScheme (Spec (CommRingCat.of F))}
    {k : K.toGrp ⟶ B.toGrp} {π : B.toGrp ⟶ H.toGrp}

/-- The invariant class functor preserves exactness at the middle torus. -/
theorem exact (hK : IsTorus K.toGrp) (hB : IsTorus B.toGrp) (hH : IsTorus H.toGrp)
    (h : CentralSequence k π) : (fixedClassMap π).ker = (fixedClassMap k).range := by
  obtain ⟨hi, he, _⟩ := TorusResolution.TorusQuotient.classes_exact hK hB hH h.1 h.2.2
  ext m
  rw [MonoidHom.mem_ker, ← Subtype.val_inj]
  change classMap π m.val = 1 ↔ _
  rw [he]
  constructor
  · rintro ⟨a, ha⟩
    refine ⟨⟨a, ?_⟩, Subtype.ext ha⟩
    intro σ
    apply hi
    rw [classMap_action, ha, m.property σ]
  · rintro ⟨a, ha⟩
    exact ⟨a.val, congrArg Subtype.val ha⟩

theorem index_image (hH : IsTorus H.toGrp) (π : B.toGrp ⟶ H.toGrp) :
    ((toFixed B).range.map (fixedClassMap π)).index = adelicIndex π * Nat.card (ShaOne H.toGrp) := by
  let p := (AdelicGroupPoints.map F B.toGrp H.toGrp π).toMonoidHom
  have he : (fixedClassMap π).comp (toFixed B) = (toFixed H).comp p :=
    MonoidHom.ext (natural π)
  rw [MonoidHom.map_range, he, ← MonoidHom.map_range, Subgroup.index_map, ker_toFixed hH,
    index hH, sup_comm]
  rfl

end FixedBoundary

open FixedBoundary

theorem torusFixedClassIndex : TorusFixedClassIndexStatement.{u} := by
  intro F _ _ K B H k π hK hB hH h
  have hk : (toFixed K).range ≤ (toFixed B).range.comap (fixedClassMap k) := by
    rintro _ ⟨x, rfl⟩
    exact ⟨_, (natural k x).symm⟩
  have he := FixedBoundary.index_identity (toFixed K).range (toFixed B).range
    (fixedClassMap k) (fixedClassMap π) hk (FixedBoundary.exact hK hB hH h)
  rw [index_image hH, FixedBoundary.index hK, FixedBoundary.index hB, relative_index hK hB,
    ← liftingIndex_eq_card h hB.isConnectedReductive_of_fieldSplitting
      hH.isConnectedReductive_of_fieldSplitting] at he
  exact (mul_right_comm _ _ _).trans he

end Langlands.Stabilization.TwistedElliptic
