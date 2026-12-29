import Langlands.TraceFormula.Local.ConstantTerm.ArchDescent
import Langlands.Endoscopy.SimultaneousTransfer.LeviSeparation
import Langlands.Endoscopy.SimultaneousTransfer.LeviCentralizer

/-! # Central perturbation into the common regular locus -/

noncomputable section
open CategoryTheory AlgebraicGeometry MeasureTheory Filter
open scoped CategoryTheory.MonObj
namespace Langlands.TraceFormula.Local.ConstantTerm.ArchLevi
open Langlands.GroupScheme Langlands.Endoscopy Langlands.Endoscopy.SimultaneousTransfer
open Langlands.Endoscopy.Transfer.Archimedean LeviPerturbation LeviCentralizerProof
open scoped PointInstances Langlands.Endoscopy.Transfer.Archimedean
open private genericFixed extendPair translate from Langlands.Endoscopy.SimultaneousTransfer.LeviSeparation

universe u

variable {F : Type u} [RCLike F] {G M : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left] [IsAffine M.X.left] [LocallyOfFiniteType G.X.hom]
  [LocallyOfFiniteType M.X.hom] {α : G ≅ G} {β : M ≅ M} (L : ArchLevi α β)
  (D : SourceData α) (R : SourceData β)
local notation "𝕊" => Spec (CommRingCat.of F)
set_option quotPrecheck false in
local notation "𝕋" => (Gm 𝕊).toGrp
local notation "bF" => toAlgebraicClosure F
local notation "Ω" => AlgebraicClosure F
local notation "BC" => GroupScheme.baseChange bF

include D R in
open CommGroupScheme in
/-- Sum one full orbit of a presenting central cocharacter in a split component. -/
theorem invariantCocharacter :
    ∃ ψ : 𝕋 ⟶ M, IsCentral ψ ∧ ψ ≫ β.hom = ψ ∧
      (Dynamic.parabolic (ψ ≫ L.levi ≫ L.incl)).IsRepresentedBy L.incl := by
  classical
  have : IsAffineHom M.X.hom := L.rational.isConnectedReductive.isAffineHom
  have : IsIso (subgroupMultiplication L.levi L.radical) := L.decomposition
  have hm := L.parabolic.isClosedSubgroup.mono_overHom
  obtain ⟨χ, hχ⟩ := (parabolicDynamic F G D.reductive L.P L.incl
    L.parabolic.isClosedSubgroup).mp L.parabolic
  obtain ⟨ψ, hψ, hp⟩ := L.rational.exists_centralCocharacter_of_dynamicParabolic
    D.reductive χ ⟨hm, hχ⟩
  obtain ⟨A, a, ha⟩ := (splitComponentStatement F M L.rational.isConnectedReductive).1
  let f : ℕ → (𝕋 ⟶ M) := fun n => (fun u => u ≫ β.hom)^[n] ψ
  have fs (n : ℕ) : f (n+1) = f n ≫ β.hom := Function.iterate_succ_apply' _ _ _
  have hc (n : ℕ) : IsCentral (f n) := by
    induction n with
    | zero => exact hψ
    | succ n ih => rw [fs]; exact ih.comp_iso β
  have hf (n : ℕ) : ∃ v : cocharacterLattice A, groupHom v ≫ a = f n := by
    obtain ⟨v, hv⟩ := ha.exists_factor isSplitTorus_gm (hc n)
    exact ⟨Additive.ofMul v, hv⟩
  choose ν hν using hf
  have step (n : ℕ) : groupHom (ν n) ≫ a ≫ β.hom = groupHom (ν (n+1)) ≫ a := by
    rw [← Category.assoc, hν, hν, fs]
  obtain ⟨k, hk, hper⟩ := periodic β R.finiteOrder ψ hψ
  have he : ν k = ν 0 := by
    have : Mono a.hom.hom := ha.1.1.2.mono_overHom
    have hv : groupHom (ν k) ≫ a = groupHom (ν 0) ≫ a := by rw [hν, hν]; exact hper
    apply CommGroupScheme.hom_ext_points
    intro T x
    rw [← cancel_mono a.hom.hom, Category.assoc, Category.assoc, ← Grp.comp_hom_hom,
      ← Grp.comp_hom_hom, hv]
  have hsum : (∑ n ∈ Finset.range k, ν (n+1)) = ∑ n ∈ Finset.range k, ν n := by
    apply add_right_cancel (b := ν 0)
    rw [← Finset.sum_range_succ' ν, Finset.sum_range_succ, he]
  refine ⟨groupHom (∑ n ∈ Finset.range k, ν n) ≫ a, ha.1.2.comp _, ?_, hm, ?_⟩
  · rw [Category.assoc, sum_shift a β ν step k, hsum]
  · have hs := L.square 1
    rw [map_one, one_mul] at hs
    have hp' (n : ℕ) : SubgroupFunctor.range L.incl = Dynamic.parabolic (f n ≫ L.levi ≫ L.incl) := by
      induction n with
      | zero => exact hp.2
      | succ n ih =>
        rw [fs, Category.assoc, L.twist, ← Category.assoc]
        exact sameParabolic L.levi L.radical L.incl L.twist hs _ ih
    rw [Category.assoc]
    apply sum_parabolic (a ≫ L.levi ≫ L.incl) D.reductive ha.1.1.1 ν _ _ k hk
    intro n
    rw [← Category.assoc, hν]
    exact hp' n

private theorem leviSquare (y : rationalPoints M) :
    (adjointAt β y).hom ≫ L.levi ≫ L.incl =
      (L.levi ≫ L.incl) ≫ (adjointAt α (L.j y)).hom := by
  rw [ArchLevi.j, ArchLevi.i, adjointAt, adjointAt, Iso.trans_hom, Iso.trans_hom,
    Category.assoc, innerIso_hom_comp, ← Category.assoc, L.twist, innerIso_mul_hom]
  simp only [adjointAt, Iso.trans_hom, Category.assoc]
  rfl

private theorem leviClosed : IsClosedSubgroup (L.levi ≫ L.incl) :=
  L.rational.isClosedSubgroup.comp L.parabolic.isClosedSubgroup

include D in
private theorem leviRepresents (χ : 𝕋 ⟶ M)
    (hp : (Dynamic.parabolic (χ ≫ L.levi ≫ L.incl)).IsRepresentedBy L.incl) :
    (Dynamic.centralizer (χ ≫ L.levi ≫ L.incl)).IsRepresentedBy (L.levi ≫ L.incl) :=
  ⟨(leviClosed L).mono_overHom,
    (L.rational.centralizer_eq_of_dynamicParabolic D.reductive χ hp).symm⟩

include D R in
private theorem ambientSemisimple (y : rationalPoints M) (hy : TwistedSemisimple β y) :
    TwistedSemisimple α (L.j y) := by
  obtain ⟨ψ, -, -, hp⟩ := invariantCocharacter L D R
  let χ := ψ ≫ L.levi ≫ L.incl
  let j := (BC).map (L.levi ≫ L.incl)
  let r := (BC).map (L.radical ≫ L.incl)
  let κ := Dynamic.baseChangeCocharacter bF χ
  have hj : (Dynamic.centralizer κ).IsRepresentedBy j :=
    Dynamic.isRepresentedBy_centralizer_baseChange bF χ (leviRepresents L D ψ hp)
  have hr : SubgroupFunctor.range r = Dynamic.unipotent κ := by
    unfold r
    rw [SubgroupFunctor.range_baseChangeHom,
      Dynamic.range_comp_radical_eq_unipotent_of_reductive D.reductive χ L.incl hp
        L.radical L.unipotent.1]
    exact (Dynamic.unipotent_baseChange bF χ).symm
  let τ := (BC).mapIso (adjointAt α (L.j y))
  let tauM := (BC).mapIso (adjointAt β y)
  have hs : tauM.hom ≫ j = j ≫ τ.hom := by
    simpa only [j, τ, tauM, Functor.mapIso_hom, Functor.map_comp] using congrArg (BC).map (leviSquare L y)
  have hu : ((BC).mapIso (L.action y)).hom ≫ r = r ≫ τ.hom := by
    simpa only [ArchLevi.j, ArchLevi.i, r, τ, Functor.mapIso_hom, Functor.map_comp] using congrArg (BC).map (L.square y)
  obtain ⟨B, T, b, t, hb, e, d, he, hd⟩ := hy
  change b ≫ tauM.hom = e.hom ≫ b at he
  change t ≫ tauM.hom = d.hom ≫ t at hd
  have hs' : e.hom ≫ b ≫ j = (b ≫ j) ≫ τ.hom := by
    rw [← Category.assoc, ← he, Category.assoc, hs, Category.assoc]
  obtain ⟨C, c, q, hq, hc⟩ := extendPair (connectedReductiveFieldExtensionStatement F Ω G D.reductive)
    (connectedReductiveFieldExtensionStatement F Ω M L.rational.isConnectedReductive)
    κ j hj ((leviClosed L).baseChange bF) r hr b t hb hs' hu
  refine ⟨C, T, c, t ≫ j, hq, q, d, hc, ?_⟩
  change (t ≫ j) ≫ τ.hom = d.hom ≫ t ≫ j
  rw [Category.assoc, ← hs, ← Category.assoc, hd, Category.assoc]

include D R in
private theorem ambientRegular (p : Regular β)
    (h : endomorphismFixedSubgroup (adjointAt α (L.j p.val)).hom ≤
      SubgroupFunctor.range (L.levi ≫ L.incl)) : Nonempty (RegularModel α (L.j p.val)) := by
  obtain ⟨m⟩ := p.property
  let j := L.levi ≫ L.incl
  have : Mono j.hom.hom := (leviClosed L).mono_overHom
  have : Mono m.i.hom.hom := m.represents.1
  let τ := adjointAt α (L.j p.val)
  let tauM := adjointAt β p.val
  have he : tauM.hom ≫ j = j ≫ τ.hom := leviSquare L p.val
  have hj : (endomorphismFixedSubgroup τ.hom).IsRepresentedBy (m.i ≫ j) := by
    refine ⟨by rw [Grp.comp_hom_hom]; infer_instance, le_antisymm ?_ ?_⟩
    · apply (range_le_endomorphismFixedSubgroup_iff _ _).mpr
      have hm : m.i ≫ tauM.hom = m.i :=
        (range_le_endomorphismFixedSubgroup_iff _ _).mp m.represents.2.le
      rw [Category.assoc, ← he, ← Category.assoc, hm]
    · intro V x hx
      obtain ⟨y, rfl⟩ := SubgroupFunctor.mem_range.mp (h V hx)
      have hy : y ∈ (SubgroupFunctor.range m.i).carrier V := by
        rw [m.represents.2, mem_endomorphismFixedSubgroup]
        apply (cancel_mono j.hom.hom).mp
        change (y ≫ tauM.hom.hom.hom) ≫ j.hom.hom = _
        rw [Category.assoc, ← Grp.comp_hom_hom, he, Grp.comp_hom_hom, ← Category.assoc]
        exact hx
      obtain ⟨z, rfl⟩ := SubgroupFunctor.mem_range.mp hy
      exact SubgroupFunctor.mem_range.mpr ⟨z, by rw [Grp.comp_hom_hom, Category.assoc]⟩
  exact ⟨{ semisimple := ambientSemisimple L D R p.val m.semisimple
           Z := m.Z, i := m.i ≫ j, represents := hj
           commutative := m.commutative, torus := m.torus }⟩

include D R in
/-- Central translates of a strongly regular Levi point are ambient-regular outside a finite
set of parameters for a suitable central cocharacter. -/
theorem generic (p : Regular β) : ∃ ψ : 𝕋 ⟶ M, IsCentral ψ ∧
    ∀ᶠ t : rationalPoints 𝕋 in cofinite,
      Nonempty (RegularModel α (L.j (rationalPoints.map ψ t * p.val))) := by
  obtain ⟨ψ, hc, he, hp⟩ := invariantCocharacter L D R
  let j := L.levi ≫ L.incl
  have : IsAffineHom G.X.hom := D.reductive.isAffineHom
  have hs : (ψ ≫ j) ≫ (adjointAt α (L.j p.val)).hom = ψ ≫ j := by
    have hs' : ψ ≫ (adjointAt β p.val).hom = ψ := by
      rw [adjointAt, Iso.trans_hom, ← Category.assoc, he, hc.comp_innerIso_hom]
    unfold j
    rw [Category.assoc, ← leviSquare L p.val, ← Category.assoc, hs']
  refine ⟨ψ, hc, ?_⟩
  filter_upwards [genericFixed α D.finiteOrder (L.j p.val) (ψ ≫ j) hs j
    (leviClosed L) (leviRepresents L D ψ hp)] with t ht
  apply ambientRegular L D R (translate p ψ hc t)
  have hj : L.j (translate p ψ hc t).val = rationalPoints.map (ψ ≫ j) t * L.j p.val := by
    change L.j (rationalPoints.map ψ t * p.val) = _
    rw [ArchLevi.j, map_mul, ArchLevi.j, mul_assoc, ArchLevi.i]
    change ((t ≫ ψ.hom.hom) ≫ j.hom.hom) * _ = (t ≫ (ψ ≫ j).hom.hom) * _
    rw [Category.assoc, Grp.comp_hom_hom ψ j]
  rwa [hj]

end Langlands.TraceFormula.Local.ConstantTerm.ArchLevi
