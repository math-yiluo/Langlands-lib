import Langlands.Stabilization.TwistedElliptic.LiftedConjugationDescent
import Langlands.GroupScheme.Derived.OpenCentralFactor
import Langlands.GroupScheme.Reductive.CentralDerivedProductProof
import Langlands.GroupScheme.SimplyConnected.CoverPreimageCentralProduct
import Langlands.GroupScheme.Absolute.BorelCentralizerCenterReduction

/-! # Lifted conjugation for connected subgroups and central enlargements -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme

universe u

namespace LiftedConjugation

variable {F : Type u} [Field F] {A H D C Z : GroupScheme (Spec (CommRingCat.of F))}
  {a : A ⟶ H} {d : D ⟶ A} {π : C ⟶ D} {z : Z ⟶ H}

/-- A point of a connected reductive group lifts fppf locally through the
simply connected derived cover modulo the center. -/
theorem connectedLift (hc : IsSimplyConnectedDerivedCover d π)
    {U : Over (Spec (CommRingCat.of F))} (x : U ⟶ A.X) :
    ∃ (V : Over (Spec (CommRingCat.of F))) (p : V ⟶ U),
      Flat p.left ∧ Surjective p.left ∧ LocallyOfFinitePresentation p.left ∧
      ∃ (w : V ⟶ A.X) (k : V ⟶ C.X), w ∈ (center A).carrier V ∧
        p ≫ x = w * (k ≫ π.hom.hom ≫ d.hom.hom) := by
  obtain ⟨T, D', i, d', _, _, hT, hi, hiz, hd', hepi⟩ :=
    reductiveCentralDerivedProduct F A hc.isConnectedReductive
  have hq := CoverPreimage.isCentralFppfCover_centralProduct
    hc.isConnectedReductive hd' hT hiz hi
  obtain ⟨V, p, r, hf, hs, hl, he⟩ := pullCover
    (CoverPreimage.centralProduct i d' hiz).hom.hom x hq.flat hq.surjective
      hq.locallyOfFinitePresentation
  rw [CoverPreimage.comp_centralProduct] at he
  have hm : r ≫ snd T.X D'.X ≫ d'.hom.hom ∈ (SubgroupFunctor.range d).carrier V := by
    rw [hc.isDerivedSubgroup.2, ← hd'.2, ← Category.assoc]
    exact ⟨_, rfl⟩
  obtain ⟨y, hy⟩ := SubgroupFunctor.mem_range.mp hm
  have hπ := hc.isSimplyConnectedCover.isCentralIsogeny
  obtain ⟨W, q, k, hf', hs', hl', hk⟩ := pullCover π.hom.hom y
    hπ.flat hπ.surjective hπ.locallyOfFinitePresentation
  let w := r ≫ fst T.X D'.X ≫ i.hom.hom
  have hw : w ∈ (center A).carrier V := by
    simpa only [w, Category.assoc] using hiz V (r ≫ fst T.X D'.X)
  refine ⟨W, q ≫ p, ?_, ?_, ?_, q ≫ w, k, (center A).comp_mem q hw, ?_⟩
  · change Flat (q.left ≫ p.left)
    infer_instance
  · change Surjective (q.left ≫ p.left)
    infer_instance
  · change LocallyOfFinitePresentation (q.left ≫ p.left)
    infer_instance
  · rw [Category.assoc, he, ← hy, MonObj.comp_mul, ← Category.assoc q y, hk, Category.assoc]

private theorem descentOfCover (ha : IsClosedSubgroup a) (hc : IsSimplyConnectedDerivedCover d π)
    {L : SubgroupFunctor H} (hL : L ≤ (SubgroupFunctor.range a).centralizer) :
    Descent (π ≫ d ≫ a) L := by
  refine ⟨hc.isSimplyConnectedCover.isSimplyConnected.isSemisimple, ?_, ?_⟩
  · intro U x hx
    apply hc.isSimplyConnectedCover.isCentralIsogeny.mem_center_of_comp_eq_one
    have : Mono (d ≫ a).hom.hom := (hc.isDerivedSubgroup.1.comp ha).mono_overHom
    rw [← cancel_mono (d ≫ a).hom.hom, MonObj.one_comp, Category.assoc]
    exact hx
  · intro U w hw x
    have hm : x ≫ (π ≫ d ≫ a).hom.hom ∈ (SubgroupFunctor.range a).carrier U := by
      simp only [Grp.comp_hom_hom, ← Category.assoc]
      exact ⟨_, rfl⟩
    simpa only [Category.id_comp] using hL U hw U (𝟙 U) _ hm

theorem connectedAction [NumberField F] (ha : IsClosedSubgroup a)
    (hc : IsSimplyConnectedDerivedCover d π) :
    IsAction (π ≫ d ≫ a) (SubgroupFunctor.range a).centralizer (wideMap a).range := by
  apply (descentOfCover ha hc le_rfl).isAction
  rintro _ ⟨x, rfl⟩
  obtain ⟨V, p, hf, hs, hl, w, k, hw, he⟩ := connectedLift hc x
  refine ⟨V, p, hf, hs, hl, w ≫ a.hom.hom, k ≫ (π ≫ d ≫ a).hom.hom,
    center_map_mem_centralizer_range a hw, ⟨k, rfl⟩, ?_⟩
  change p ≫ x ≫ a.hom.hom = _
  rw [← Category.assoc, he, MonObj.mul_comp]
  simp only [Grp.comp_hom_hom, Category.assoc]

variable (hf : Flat (subgroupMultiplication z a).left)
  (hs : Surjective (subgroupMultiplication z a).left)
  (hl : LocallyOfFinitePresentation (subgroupMultiplication z a).left)

include hf hs hl

private theorem localProduct {U : Over (Spec (CommRingCat.of F))} (x : U ⟶ H.X) :
    ∃ (V : Over (Spec (CommRingCat.of F))) (p : V ⟶ U),
      Flat p.left ∧ Surjective p.left ∧ LocallyOfFinitePresentation p.left ∧
      ∃ (w : V ⟶ H.X) (g : V ⟶ A.X), w ∈ (SubgroupFunctor.range z).carrier V ∧
        p ≫ x = w * (g ≫ a.hom.hom) := by
  obtain ⟨V, p, r, hf', hs', hl', he⟩ := pullCover (subgroupMultiplication z a) x hf hs hl
  refine ⟨V, p, hf', hs', hl', (r ≫ fst Z.X A.X) ≫ z.hom.hom, r ≫ snd Z.X A.X, ⟨_, rfl⟩, ?_⟩
  rw [he]
  simp only [subgroupMultiplication, MonObj.comp_mul, Category.assoc]

/-- In a central enlargement the centralizer of the original group is central.
This argument does not require affineness of the enlarged group. -/
private theorem centralizer_le (hz : SubgroupFunctor.range z ≤ center H) :
    (SubgroupFunctor.range a).centralizer ≤ center H := by
  intro U w hw V p x
  obtain ⟨W, q, hf', hs', hl', v, g, hv, he⟩ := localProduct hf hs hl x
  have : Epi q := Over.epi_of_epi_left _
  apply (commute_iff_eq _ _).mpr
  apply (cancel_epi q).mp
  rw [MonObj.comp_mul, MonObj.comp_mul, he, ← Category.assoc q p]
  exact ((commute_of_mem_center (hz W hv) _).symm.mul_right
    (hw W (q ≫ p) _ ⟨g, rfl⟩)).eq

theorem ambientAction [NumberField F] (ha : IsClosedSubgroup a)
    (hc : IsSimplyConnectedDerivedCover d π) (hz : SubgroupFunctor.range z ≤ center H) :
    IsAction (π ≫ d ≫ a) (center H) ⊤ := by
  apply (descentOfCover ha hc (L := center H) (fun _ _ hw V p y _ => hw V p y)).isAction
  intro x _
  obtain ⟨V, p, hf', hs', hl', v, g, hv, he⟩ := localProduct hf hs hl x
  obtain ⟨W, q, hf'', hs'', hl'', w, k, hw, he'⟩ := connectedLift hc g
  have hw' := centralizer_le hf hs hl hz W (center_map_mem_centralizer_range a hw)
  refine ⟨W, q ≫ p, ?_, ?_, ?_, (q ≫ v) * (w ≫ a.hom.hom), k ≫ (π ≫ d ≫ a).hom.hom,
    ((center H).carrier W).mul_mem ((center H).comp_mem q (hz V hv)) hw', ⟨k, rfl⟩, ?_⟩
  · change Flat (q.left ≫ p.left)
    infer_instance
  · change Surjective (q.left ≫ p.left)
    infer_instance
  · change LocallyOfFinitePresentation (q.left ≫ p.left)
    infer_instance
  · rw [Category.assoc, he, MonObj.comp_mul, ← Category.assoc q g, he', MonObj.mul_comp]
    simp only [Grp.comp_hom_hom, Category.assoc, mul_assoc]

theorem stableFactor {I B : GroupScheme (Spec (CommRingCat.of F))} {i : I ⟶ A} {b : B ⟶ H}
    (hi : IsClosedSubgroup i) (ha : IsClosedSubgroup a) (hb : IsClosedSubgroup b)
    (hz : SubgroupFunctor.range z ≤ center H)
    (hzb : SubgroupFunctor.range z ≤ SubgroupFunctor.range b)
    (hres : (SubgroupFunctor.range b).comap a = SubgroupFunctor.range i) :
    Nonempty (CentralFactor b (i ≫ a)) := by
  refine ⟨CentralFactor.ofLocalProduct hb (hi.comp ha) ?_ ?_⟩
  · rintro U _ ⟨g, rfl⟩
    change U ⟶ I.X at g
    have hm : g ≫ i.hom.hom ∈ ((SubgroupFunctor.range b).comap a).carrier U := by
      rw [hres]
      exact ⟨g, rfl⟩
    change g ≫ i.hom.hom ≫ a.hom.hom ∈ _
    rw [← Category.assoc]
    exact hm
  · intro U x hx
    obtain ⟨V, p, hf', hs', hl', w, g, hw, he⟩ := localProduct hf hs hl x
    have hg : g ∈ ((SubgroupFunctor.range b).comap a).carrier V := by
      have hm := (SubgroupFunctor.range b).comp_mem p hx
      rw [he] at hm
      exact (mul_mem_cancel_left (hzb V hw)).mp hm
    rw [hres] at hg
    obtain ⟨g', hg'⟩ := SubgroupFunctor.mem_range.mp hg
    refine ⟨V, p, hf', hs', hl', w, g', hz V hw, ?_⟩
    rw [he, ← hg', Category.assoc]
    rfl

end LiftedConjugation

open LiftedConjugation

/-- Lifted conjugation exists and satisfies the action laws on the geometric adeles
for a connected subgroup, a central enlargement, and its stable subgroup. -/
theorem liftedConjugation : LiftedConjugationStatement.{u} := by
  refine ⟨?_, ?_, ?_⟩
  · intro F _ _ A H D C a d π ha hc
    exact connectedAction ha hc
  · intro F _ _ G H Z D C j z d π hc hj hz hf hs hl
    exact ambientAction hf hs hl hj hc hz
  · intro F _ _ I G H A Z DI CI DG CG _ _ i j z a dI πI dG πG ℓ hc hℓ hi hj _ hz
      hf hs hl hA ha hza hres
    obtain ⟨P⟩ := stableFactor hf hs hl hi hj ha hz hza hres
    have hcov := P.derivedCover hA (e := identityComponentι I) inferInstance hc
    have he : ℓ ≫ πG ≫ dG ≫ j = πI ≫ (dI ≫ identityComponentι I ≫ P.inclusion) ≫ a := by
      simpa only [Category.assoc, P.comp] using congrArg (fun f => f ≫ j) hℓ
    rw [he]
    exact connectedAction ha hcov

end Langlands.Stabilization.TwistedElliptic
