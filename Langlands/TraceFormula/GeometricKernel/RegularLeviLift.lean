import Langlands.TraceFormula.GeometricKernel.FlagExpansion

/-! # Rational Levi representatives of incident regular flags -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj

namespace Langlands.TraceFormula.GeometricKernel.Adelic

open GroupScheme Global AdelicGroupPoints TwistedParabolic Endoscopy.SimultaneousTransfer

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [IsAffine G.X.left]
  [LocallyOfFiniteType G.X.hom] (hG : IsConnectedReductive G)
  {T : CommGroupScheme (Spec (CommRingCat.of F))} {i : T.toGrp ⟶ G}
  [Mono i.hom.hom.left] (hi : IsMaximalSplitTorus i) {ν : cocharacterLattice T}
  (hν : IsGenericCocharacter i ν) {θ : G ≅ G} (b : BasedAction i ν θ)
  (hb : b.Transports) (I : Index b.perm)
local notation "A" => AdelicGroupPoints F G
local notation "J" => roots b.perm I
local notation "P" => parabolic i ν J
local notation "M" => standardLeviPoints i ν J
local notation "N" => standardUnipotentPoints i ν J
local notation "Γ" => AdelicGroupPoints.rationalSubgroup F G
local notation "τ" => adelicPointsIso F θ
local notation "π₀" => principal F G
local notation "L" => levi i ν J

include hG hi hν hb in
set_option maxHeartbeats 1000000 in
/-- Over a regular class there is exactly one rational radical conjugation
that removes the radical coordinate of a parabolic element. -/
theorem existsUnique_regularLeviConjugator (hθ : FixesPair i ν θ) (s : Regular θ)
    {e : A} (he : e ∈ P) (hs : e ∈ (regularClass s).val) :
    ∃! u : N, π₀ u.val * e * ((τ) (π₀ u.val))⁻¹ ∈ L := by
  obtain ⟨a,ha⟩ := exists_parabolicRows hG hi hν b hb I
  obtain ⟨⟨m,n⟩,hmn⟩ := a.surjective ⟨e,he⟩
  have hval : π₀ (n.val * m.val) = e := (ha m n).symm.trans (congrArg Subtype.val hmn)
  have hm := (mem_class_radical_mul hG hi hν b hb I hθ (regularClass s) m n).mp (hval.symm ▸ hs)
  obtain ⟨r,hr,hC⟩ := exists_part_regularClass hG hi hν b I s m hm
  have hbij := bijective_radicalAction b I hG hi hν m.property hr hC
  let act := fun (l : M) (u : N) => radicalAction b I hG hi hν l.property u 1
  have hact (l : M) (u : N) : (a (l,act l u)).val = (π₀ u.val)⁻¹ * π₀ l.val * (τ) (π₀ u.val) := by
    rw [ha,show (act l u).val * l.val = _ from radicalAction_mul b I hG hi hν l.property u 1]
    rw [Subgroup.coe_one,one_mul,adelicPointsIso_principal,map_mul,map_mul,map_inv]
  obtain ⟨u,hu⟩ := hbij.surjective n
  change act m u = n at hu
  refine ⟨u,?_,?_⟩
  · have h : e = (π₀ u.val)⁻¹ * π₀ m.val * (τ) (π₀ u.val) := by
      rw [← hact,hu,hmn]
    change π₀ u.val * e * ((τ) (π₀ u.val))⁻¹ ∈ L
    rw [h,← mul_assoc (π₀ u.val) _ ((τ) (π₀ u.val)),mul_inv_cancel_left,mul_inv_cancel_right]
    exact (leviEquiv i ν J m).property
  · intro v hv
    obtain ⟨l,hl⟩ := (leviEquiv i ν J).surjective ⟨_,hv⟩
    have hl' : π₀ l.val = π₀ v.val * e * ((τ) (π₀ v.val))⁻¹ := congrArg Subtype.val hl
    have hpair : (l,act l v) = (m,n) := by
      apply a.injective
      apply Subtype.ext
      rw [hact,hl',hmn]
      change _ = e
      group
    obtain ⟨rfl,h⟩ := Prod.mk.inj hpair
    exact hbij.injective (h.trans hu.symm)

/-- The parabolic cosets for which the twisted rational element lies in
the conjugated parabolic. -/
def incidentFlags (s : Regular θ) : Set (Cosets b.perm I) :=
  {q | q.out.val * (regularPoint s).val * ((τ) q.out.val)⁻¹ ∈ P}

variable (hθ : FixesPair i ν θ) (s : Regular θ)

include hG hi hν hb hθ in
private theorem exists_flagLift (q : incidentFlags b I s) :
    ∃ t : Γ, LeftCosetSpace.mk ((P).subgroupOf Γ) t = q.val ∧
      t.val * (regularPoint s).val * ((τ) t.val)⁻¹ ∈ L := by
  let x := q.val.out
  let e := x.val * (regularPoint s).val * ((τ) x.val)⁻¹
  have hs : e ∈ (regularClass s).val := by
    rw [regularClass_eq_twistedClass hG]
    refine ⟨x.val⁻¹,inv_mem x.property,?_⟩
    rw [inv_inv,map_inv]
    rfl
  obtain ⟨u,hu,-⟩ := existsUnique_regularLeviConjugator hG hi hν b hb I hθ s q.property hs
  have hP : π₀ u.val ∈ P := lattice_mem_parabolic i ν J (latticeEquiv i ν J u)
  let n : Γ := ⟨_,parabolic_le_rational i ν J hP⟩
  refine ⟨n * x,?_,?_⟩
  · refine Eq.trans ?_ (show LeftCosetSpace.mk ((P).subgroupOf Γ) x = q.val from Quotient.out_eq q.val)
    rw [LeftCosetSpace.mk_eq_mk_iff,mul_inv_rev,mul_inv_cancel_left]
    exact inv_mem hP
  · change π₀ u.val * x.val * (regularPoint s).val * ((τ) (π₀ u.val * x.val))⁻¹ ∈ L
    simp only [map_mul,mul_inv_rev,mul_assoc]
    simpa only [x,mul_assoc] using hu

/-- An incident flag represented by a rational element carrying the
regular point into the standard Levi. -/
def flagLift (q : incidentFlags b I s) : Γ :=
  (exists_flagLift hG hi hν b hb I hθ s q).choose

theorem flagLift_spec (q : incidentFlags b I s) :
    let t := flagLift hG hi hν b hb I hθ s q
    LeftCosetSpace.mk ((P).subgroupOf Γ) t = q.val ∧
    t.val * (regularPoint s).val * ((τ) t.val)⁻¹ ∈ L :=
  (exists_flagLift hG hi hν b hb I hθ s q).choose_spec

open GroupScheme.RealTorusSpace ArthurParabolicSpaces ArthurTruncation

variable (D : RelativeRootReflectionData i) {K : Subgroup (AdelicGroupPoints F G)}
  (hK : IsIwasawaCompact (Standard.parabolicHom i ν ∅) K)
  (hρ : Function.Bijective (restrictToTorus F i ν ∅))

local notation "cut" => fun I p y => (tauHat hG hi D b.perm I (height hi hK hρ y - p) : ℂ)

/-- The signed weight with the incidence condition absorbed in the index
and each cutoff evaluated at a Levi representative. -/
theorem flagWeight_eq_levi_sum (p : V T) (x : A) :
    flagWeight hG hi D b hK hρ p (regularPoint s).val x =
    letI := indices hG hi b.perm
    ∑ I : Index b.perm, (-1 : ℂ) ^ exponent b.perm I *
      ∑' q : incidentFlags b I s, cut I p ((flagLift hG hi hν b hb I hθ s q).val * x) := by
  let := indices hG hi b.perm
  unfold flagWeight
  refine Finset.sum_congr rfl fun I _ => congrArg (_ * ·) ?_
  let f := fun q : Cosets b.perm I => cut I p (q.out.val * x)
  refine Eq.trans ?_ ((tsum_subtype (incidentFlags b I s) f).symm.trans ?_)
  · refine tsum_congr fun q => ?_
    by_cases h : q ∈ incidentFlags b I s
    · rw [Set.indicator_of_mem h,flagEntry,ite_eq_left,mul_one]
      exact h
    · rw [Set.indicator_of_notMem h,flagEntry,ite_eq_right,mul_zero]
      exact h
  refine tsum_congr fun q => ?_
  let t := flagLift hG hi hν b hb I hθ s q
  have he : LeftCosetSpace.mk ((parabolic i ν (roots b.perm I)).subgroupOf Γ) q.val.out =
      LeftCosetSpace.mk ((parabolic i ν (roots b.perm I)).subgroupOf Γ) t :=
    (Quotient.out_eq q.val).trans (flagLift_spec hG hi hν b hb I hθ s q).1.symm
  have ht : t.val * q.val.out.val⁻¹ ∈ parabolic i ν (roots b.perm I) :=
    (LeftCosetSpace.mk_eq_mk_iff _ q.val.out t).mp he
  have h := ExpansionProof.twistedTauHat_mul_left hG hi hν D hK hρ b.perm I ht p (q.val.out.val * x)
  rw [mul_assoc t.val,inv_mul_cancel_left] at h
  exact congrArg (fun z : ℤ => (z : ℂ)) h.symm

end Langlands.TraceFormula.GeometricKernel.Adelic
