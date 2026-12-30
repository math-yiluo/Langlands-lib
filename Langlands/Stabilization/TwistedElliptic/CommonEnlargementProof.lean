import Langlands.Stabilization.TwistedElliptic.EnlargementIndependenceReduction
import Langlands.Stabilization.TwistedElliptic.CommonEnlargementProjection
import Langlands.Stabilization.TwistedElliptic.AdelicFactors
/-! # A common central torus enlargement -/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open CategoryTheory.CartesianMonoidalCategory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Centralizer

universe u

namespace CommonEnlargement

variable {F : Type u} [Field F]
  {I G H B D : GroupScheme (Spec (CommRingCat.of F))}

/-- A surjective homomorphism of connected reductive groups is fppf. -/
private theorem fppf (hB : IsConnectedReductive B) (hH : IsConnectedReductive H)
    (π : B ⟶ H) (hπ : Surjective π.hom.hom.left) :
    Flat π.hom.hom.left ∧ LocallyOfFinitePresentation π.hom.hom.left := by
  have := hB.smooth
  have := hB.isAffineHom
  have := hH.smooth
  have : IsLocallyNoetherian H.X.left := LocallyOfFiniteType.isLocallyNoetherian H.X.hom
  have : LocallyOfFiniteType (π.hom.hom.left ≫ H.X.hom) := by
    rw [Over.w π.hom.hom]
    infer_instance
  have : LocallyOfFiniteType π.hom.hom.left := locallyOfFiniteType_of_comp _ H.X.hom
  exact ⟨GroupScheme.flat_of_surjective π, inferInstance⟩

private theorem factor (a : D ⟶ H) (ha : IsClosedSubgroup a) (b : B ⟶ H)
    (hb : SubgroupFunctor.range b ≤ SubgroupFunctor.range a) : ∃ f : B ⟶ D, f ≫ a = b := by
  have h : (SubgroupFunctor.range a).IsRepresentedBy a := ⟨ha.mono_overHom, rfl⟩
  exact ⟨h.factorHom b hb, h.factorHom_comp b hb⟩

/-- Restrict a central quotient to a subgroup and its full inverse image. -/
private theorem restrictSequence {K : CommGroupScheme (Spec (CommRingCat.of F))}
    {A : GroupScheme (Spec (CommRingCat.of F))}
    (k : K.toGrp ⟶ B) (π : B ⟶ H) (hπ : CentralSequence k π)
    (a : A ⟶ B) (b : D ⟶ H) (ha : IsClosedSubgroup a) (hb : IsClosedSubgroup b)
    (hA : IsConnectedReductive A) (hD : IsConnectedReductive D)
    (he : (SubgroupFunctor.range b).comap π = SubgroupFunctor.range a) :
    ∃ (l : K.toGrp ⟶ A) (α : A ⟶ D), CentralSequence l α ∧ l ≫ a = k ∧ a ≫ π = α ≫ b := by
  have : Mono a.hom.hom := ha.mono_overHom
  have : Mono b.hom.hom := hb.mono_overHom
  have hker := hπ.2.2.2.2.2
  obtain ⟨l, hl⟩ := factor a ha k (by
    rw [← he, ← hker]
    intro U x hx
    rw [SubgroupFunctor.mem_comap, (mem_range_kernelι_iff π x).mp hx]
    exact one_mem _)
  obtain ⟨α, hα⟩ := factor b hb (a ≫ π) (by
    intro U x hx
    obtain ⟨y, rfl⟩ := SubgroupFunctor.mem_range.mp hx
    rw [Grp.comp_hom_hom, ← Category.assoc, ← SubgroupFunctor.mem_comap, he]
    exact SubgroupFunctor.mem_range.mpr ⟨y, rfl⟩)
  have square : a.hom.hom ≫ π.hom.hom = α.hom.hom ≫ b.hom.hom :=
    congrArg (fun f => f.hom.hom) hα.symm
  have hla : l.hom.hom ≫ a.hom.hom = k.hom.hom := congrArg (fun f => f.hom.hom) hl
  have hs : Surjective α.hom.hom.left := by
    have : Surjective π.hom.hom.left := hπ.2.2.2.1
    let V := Over.mk (pullback.fst b.hom.hom.left π.hom.hom.left ≫ D.X.hom)
    let p : V ⟶ D.X := Over.homMk (pullback.fst b.hom.hom.left π.hom.hom.left) rfl
    let q : V ⟶ B.X := Over.homMk (pullback.snd b.hom.hom.left π.hom.hom.left) (by
      rw [← Over.w π.hom.hom, ← Category.assoc, ← pullback.condition,
        Category.assoc, Over.w b.hom.hom]
      rfl)
    have eq : p ≫ b.hom.hom = q ≫ π.hom.hom := Over.OverMorphism.ext pullback.condition
    have hq : q ∈ (SubgroupFunctor.range a).carrier V := by
      rw [← he, SubgroupFunctor.mem_comap]
      exact SubgroupFunctor.mem_range.mpr ⟨p, eq⟩
    obtain ⟨y, hy⟩ := SubgroupFunctor.mem_range.mp hq
    have hp : y ≫ α.hom.hom = p := by
      apply (cancel_mono b.hom.hom).mp
      rw [Category.assoc, ← square, ← Category.assoc, hy, eq]
    have : Surjective (y.left ≫ α.hom.hom.left) := by
      rw [← Over.comp_left, hp]
      change Surjective (pullback.fst b.hom.hom.left π.hom.hom.left)
      infer_instance
    exact Surjective.of_comp y.left α.hom.hom.left
  have hf := fppf hA hD α hs
  refine ⟨l, α, ⟨IsClosedSubgroup.of_comp ha (by rw [hl]; exact hπ.1),
    (isCentral_iff_range_le_center l).mp (IsCentral.of_comp ha.mono_overHom ?_),
    hf.1, hs, hf.2, ?_⟩, hl, hα.symm⟩
  · rw [hl]
    exact (isCentral_iff_range_le_center k).mpr hπ.2.1
  · ext U x
    rw [mem_range_kernelι_iff, ← cancel_mono b.hom.hom, MonObj.one_comp,
      Category.assoc, ← square, ← Category.assoc, ← mem_range_kernelι_iff, hker,
      SubgroupFunctor.mem_range, SubgroupFunctor.mem_range]
    simp only [← hla, ← Category.assoc, cancel_mono]

variable [Smooth I.X.hom] [IsAffineHom I.X.hom] {i : I ⟶ G}
  {R S : TorusResolution i}

section Compare

variable {I' : GroupScheme (Spec (CommRingCat.of F))} [Smooth I'.X.hom] [IsAffineHom I'.X.hom]
  {i' : I' ⟶ G} {T : TorusResolution i'}
variable (Q : AdelicPair T) (P : AdelicPair R) (d : Projection Q.H Q.Z.toGrp Q.j Q.z P)

private theorem surjective : Surjective d.π.hom.hom.left := by
  have hj : Q.j.hom.hom ≫ d.π.hom.hom = P.j.hom.hom := congrArg (fun f => f.hom.hom) d.original
  have hz : (d.s ≫ Q.z).hom.hom ≫ d.π.hom.hom = P.z.hom.hom := by
    rw [← Grp.comp_hom_hom, Category.assoc, d.torusMap, ← Category.assoc, d.sec, Category.id_comp]
  let r := subgroupMultiplication (d.s ≫ Q.z) Q.j
  have eq : r ≫ d.π.hom.hom = subgroupMultiplication P.z P.j := by
    simp only [r, subgroupMultiplication, MonObj.mul_comp, Category.assoc, hj, hz]
  have : Surjective (r.left ≫ d.π.hom.hom.left) := by
    rw [← Over.comp_left, eq]
    exact P.surjective
  exact Surjective.of_comp r.left d.π.hom.hom.left

/-- A subgroup containing the auxiliary torus is determined by its restriction to `G`.
    We apply this both to the torus and to the connected enlargement of the stabilizer. -/
private theorem preimage {C E : GroupScheme (Spec (CommRingCat.of F))}
    (a : C ⟶ Q.H) (b : E ⟶ P.H) (ha : IsClosedSubgroup a) (hb : IsClosedSubgroup b)
    (hza : SubgroupFunctor.range Q.z ≤ SubgroupFunctor.range a)
    (hzb : SubgroupFunctor.range P.z ≤ SubgroupFunctor.range b)
    (he : (SubgroupFunctor.range b).comap P.j = (SubgroupFunctor.range a).comap Q.j) :
    (SubgroupFunctor.range b).comap d.π = SubgroupFunctor.range a := by
  have : Mono a.hom.hom := ha.mono_overHom
  have : Mono b.hom.hom := hb.mono_overHom
  have hj : Q.j.hom.hom ≫ d.π.hom.hom = P.j.hom.hom := congrArg (fun f => f.hom.hom) d.original
  have hz : Q.z.hom.hom ≫ d.π.hom.hom = d.f.hom.hom ≫ P.z.hom.hom :=
    congrArg (fun f => f.hom.hom) d.torusMap
  ext U x
  rw [SubgroupFunctor.mem_comap]
  obtain ⟨V, p, hf, hs, hl, w, g, hw, hlocal⟩ := Q.local_product U x
  have hw' : w ≫ d.π.hom.hom ∈ (SubgroupFunctor.range b).carrier V := by
    obtain ⟨t, ht⟩ := SubgroupFunctor.mem_range.mp hw
    apply hzb V
    exact SubgroupFunctor.mem_range.mpr ⟨t ≫ d.f.hom.hom, by
      rw [← ht, Category.assoc, Category.assoc, hz]⟩
  have hiff : p ≫ x ≫ d.π.hom.hom ∈ (SubgroupFunctor.range b).carrier V ↔
      p ≫ x ∈ (SubgroupFunctor.range a).carrier V := by
    rw [← Category.assoc, hlocal, MonObj.mul_comp, Category.assoc, hj,
      mul_mem_cancel_left hw', mul_mem_cancel_left (hza V hw)]
    change g ∈ ((SubgroupFunctor.range b).comap P.j).carrier V ↔
      g ∈ ((SubgroupFunctor.range a).comap Q.j).carrier V
    rw [he]
  exact ⟨fun h => SubgroupFunctor.mem_range_of_comp_mem_range a p
    (hiff.mp ((SubgroupFunctor.range b).comp_mem p h)),
    fun h => SubgroupFunctor.mem_range_of_comp_mem_range b p
    (hiff.mpr ((SubgroupFunctor.range a).comp_mem p h))⟩

/-- A projection with matching overlap is a central extension by its torus kernel. -/
theorem ambient (hover : (SubgroupFunctor.range P.z).comap P.j =
    (SubgroupFunctor.range Q.z).comap Q.j) : CentralSequence (K := d.K) (d.c ≫ Q.z) d.π := by
  have hs := surjective Q P d
  have hf := fppf Q.reductive P.reductive d.π hs
  refine ⟨d.closed.comp Q.closedZ, ?_, hf.1, hs, hf.2, ?_⟩
  · intro U x hx
    obtain ⟨y, rfl⟩ := SubgroupFunctor.mem_range.mp hx
    apply Q.central U
    exact SubgroupFunctor.mem_range.mpr ⟨y ≫ d.c.hom.hom, by rw [Category.assoc]; rfl⟩
  · have he := preimage Q P d Q.z P.z Q.closedZ P.closedZ le_rfl le_rfl
      hover
    have : Mono P.z.hom.hom := P.closedZ.mono_overHom
    have hz : Q.z.hom.hom ≫ d.π.hom.hom = d.f.hom.hom ≫ P.z.hom.hom :=
      congrArg (fun f => f.hom.hom) d.torusMap
    have h (U : Over (Spec (CommRingCat.of F))) (t : U ⟶ Q.Z.X) :
        (t ≫ Q.z.hom.hom) ≫ d.π.hom.hom = 1 ↔ ∃ y : U ⟶ d.K.X, y ≫ d.c.hom.hom = t := by
      rw [Category.assoc, hz, ← Category.assoc, ← d.ker, ← cancel_mono P.z.hom.hom,
        MonObj.one_comp]
    ext U x
    rw [mem_range_kernelι_iff, SubgroupFunctor.mem_range]
    constructor
    · intro hx
      have hm : x ∈ (SubgroupFunctor.range Q.z).carrier U := by
        rw [← he, SubgroupFunctor.mem_comap, hx]
        exact one_mem _
      obtain ⟨t, rfl⟩ := SubgroupFunctor.mem_range.mp hm
      obtain ⟨y, rfl⟩ := (h U t).mp hx
      exact ⟨y, by rw [Category.assoc]; rfl⟩
    · rintro ⟨y, rfl⟩
      rw [Grp.comp_hom_hom, ← Category.assoc]
      exact (h U _).mpr ⟨y, rfl⟩

end Compare

variable (Q : AdelicPair S) (P : AdelicPair R) (d : Projection Q.H Q.Z.toGrp Q.j Q.z P)

include d in
private theorem refinement : Nonempty (Q.Refinement P) := by
  have hπ := ambient Q P d (P.overlap.trans Q.overlap.symm)
  have he := preimage Q P d Q.a P.a Q.closedA P.closedA Q.contains P.contains
    (P.restrict.trans Q.restrict.symm)
  obtain ⟨l, α, hα, hl, hsq⟩ := restrictSequence _ _ hπ Q.a P.a Q.closedA P.closedA
    Q.connected P.connected he
  exact ⟨⟨d.K, d.torus, _, l, d.π, α, hπ, hα, hl, hsq, d.original, he⟩⟩

end CommonEnlargement

open CommonEnlargement

/-- Enlarge along the product of the two tori and restrict the projections to
    the full inverse images of the connected stabilizer subgroups. -/
theorem commonEnlargement : CommonEnlargementStatement.{u} := by
  intro F _ _ G hG θ p _ R P R' P'
  have hover := center_inf_stable hG θ p
  obtain ⟨X, ⟨d⟩, ⟨d'⟩⟩ := exists_projections hG θ P P'
    (P.overlap.trans hover) (P'.overlap.trans hover)
  let Q := pair X R hover.symm (by
    intro K c hc hI hZ
    exact range_stableι_le hG θ p c hc hZ ((range_identityComponent_full_le hG θ p).trans hI))
  exact ⟨R, Q, refinement Q P d, refinement Q P' d'⟩

end Langlands.Stabilization.TwistedElliptic
