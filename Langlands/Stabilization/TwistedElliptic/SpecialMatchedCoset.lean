import Langlands.Stabilization.TwistedElliptic.SpecialTestMaps

/-! # Matched points represent the related special coset -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic.SpecialComparison

open GroupScheme Adelic Global TorusResolution GaloisH1 TestIso InnerFormTransport SpecialPrenormInner

universe u

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {F : Type u} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} {θ : G ≅ G} {L : QuasiSplitChart F}
  {D : TwistedInnerForm θ L} {q r y : Geom L.group} {M : StableModel L q} {N : StableModel L r}
  {T : TorusResolution M.i} {R : TorusResolution N.i}
  {Q : Enlargement M T} {P : Enlargement N R} {x : WidePoints Q.H} {z : WidePoints P.H}
  {a : Q.Space D} {b : P.Space D}

private theorem part_section {U : Over (Spec (CommRingCat.of F))} {u : U ⟶ geomAdelicSpec F}
    {g : U ⟶ L.group.X} (h : Q.toAdelicPair.HasPart (u ≫ x) g) : Q.Section x u g := by
  have hh : (u ≫ x) * (g ≫ Q.j.hom.hom)⁻¹ ∈ (SubgroupFunctor.range Q.i).carrier U :=
    Q.contains U h
  unfold Enlargement.Section
  simpa only [mul_inv_rev, inv_inv] using inv_mem hh

/-- A matched target point followed by the adjusted conjugator is in the
required coset. The stable adjustment drops out on the left quotient. -/
theorem matched_coset (hab : Enlargement.Related D Q P y a b)
    (hx : Quotient.mk _ x = a.val) (l : Geom N.I)
    (h : (ofClosure (transport (identityForm L) (onPoints N.i l * y⁻¹))).Matches
      Q.toAdelicPair P.toAdelicPair (𝟙 _) x z) :
    Quotient.mk _ (z * P.constantPoint (onPoints N.i l * y⁻¹)) = b.val := by
  obtain ⟨z₀, hz₀⟩ := Quotient.exists_rep b.val
  rw [← hz₀]
  apply Eq.symm
  apply Quotient.sound
  apply QuotientGroup.rightRel_apply.mpr
  let f := onPoints N.i l * y⁻¹
  let Z := z * P.constantPoint f
  have : Mono P.i.hom.hom := P.closedI.mono_overHom
  obtain ⟨U, u, hf, hs, hl, g, hg⟩ := Q.toAdelicPair.local_part x
  change Z * z₀⁻¹ ∈ (SubgroupFunctor.range P.i).carrier (geomAdelicSpec F)
  apply SubgroupFunctor.isFppfLocal_range P.i _ _ u hf hs hl
  have ht := h u g hg
  rw [Category.comp_id, test_conj] at ht
  have hp : P.toAdelicPair.HasPart (u ≫ P.constantPoint f) (u ≫ diagonal L.group f) := by
    change P.toAdelicPair.HasPart (u ≫ diagonal L.group f ≫ P.j.hom.hom) _
    rw [← Category.assoc]
    exact P.toAdelicPair.hasPart_j _
  have hZ : P.toAdelicPair.HasPart (u ≫ Z) ((u ≫ diagonal L.group f) * g) := by
    rw [show u ≫ Z = (u ≫ z) * (u ≫ P.constantPoint f) from MonObj.comp_mul _ _ _]
    have hh := ht.mul hp
    rw [inv_mul_cancel_right] at hh
    exact hh
  have hg₀ : P.Section z₀ u ((u ≫ diagonal L.group y⁻¹) * g) := by
    apply (hab x z₀ hx hz₀ U u _).mpr
    rw [map_inv, GrpObj.comp_inv, mul_inv_cancel_left]
    exact part_section hg
  have hk : (u ≫ diagonal L.group (onPoints N.i l)) ≫ P.j.hom.hom ∈
      (SubgroupFunctor.range P.i).carrier U := by
    apply (P.toAdelicPair.hasPart_j _).stable_iff.mpr
    exact ⟨u ≫ diagonal N.I l, (Category.assoc _ _ _).trans
      (congrArg (u ≫ ·) (wideMap_diagonal N.i l))⟩
  unfold Enlargement.Section at hg₀
  have h₁ := mul_mem hk hg₀
  have h₂ : P.Section Z u ((u ≫ diagonal L.group (onPoints N.i l)) *
      ((u ≫ diagonal L.group y⁻¹) * g)) := by
    rw [← mul_assoc, ← MonObj.comp_mul, ← map_mul]
    exact part_section hZ
  unfold Enlargement.Section at h₂
  rw [MonObj.mul_comp] at h₂
  rw [← mul_assoc] at h₁
  have hh := mul_mem (inv_mem h₂) h₁
  rw [mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel_left] at hh
  rw [MonObj.comp_mul, GrpObj.comp_inv]
  exact hh

end Langlands.Stabilization.TwistedElliptic.SpecialComparison
