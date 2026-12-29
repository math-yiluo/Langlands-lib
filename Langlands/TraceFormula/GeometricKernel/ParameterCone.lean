import Langlands.TraceFormula.GeometricKernel.ParameterBound

/-! # Locally finite affine cones on the relative centralizer space -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical

namespace Langlands.TraceFormula.Ordinary.Truncation.Data

open GroupScheme GroupScheme.RealTorusSpace Global AdelicGroupPoints ArthurTruncation
  TwistedParabolic TwistedParabolic.OrbitCones GeometricKernel GeometricKernel.Adelic
  RestrictionSplitCentre Endoscopy.SimultaneousTransfer QuotientIntegration BaseChange
  ArthurParabolicSpaces

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  (D : Data F G) {θ : G ≅ G} (b : BasedAction D.i D.ν θ)
  (hθ : FixesPair D.i D.ν θ) (hb : b.Transports) (s : Regular θ)
  (m : RegularModel θ s.val) (S : TorusSection (identityComponent m.Z))

attribute [local instance] Data.mono

local notation "A" => AdelicGroupPoints F G
local notation "H" => normOneSubgroup F G
local notation "E" => centralizerParameter s m
local notation "σ" => centralizerSection s m S
local notation "j₀" => regularCentralizerInclusion s
local notation "L₀" => project D.reductive D.maximal D.reflections b.perm
local notation "ht" => height D.maximal D.iwasawa D.restriction
local notation "t₀" => fun I q => Subtype.val (flagLift D.reductive D.maximal D.generic b hb I hθ s q)

variable (I : Index b.perm) (q : incidentFlags b I s)

local notation "Γ" => AdelicGroupPoints.rationalSubgroup F G
local notation "λ₁" => flagLinear D b hθ hb s m S
local notation "t₁" => fun I q (x : H) p => L₀ I (ht (t₀ I q * Subtype.val x) - p)

/-- The open region cut out by the translated strict cone of an incident flag. -/
def parameterCone (p : V D.torus) (x : H) : Set (E) :=
  {v | ∀ o, 0 < (λ₁ I q v + t₁ I q x p) o}

local notation "U₁" => parameterCone D b hθ hb s m S

variable (p : V D.torus) (x : normOneSubgroup F G)

theorem parameterCone_independent (S' : TorusSection (identityComponent m.Z)) :
    U₁ I q p x = D.parameterCone b hθ hb s m S' I q p x := by
  unfold parameterCone
  rw [D.flagLinear_independent b hθ hb s m S I q S']

theorem parameterCone_eq_iInter :
    U₁ I q p x = ⋂ o, {v | -(t₁ I q x p o) < λ₁ I q v o} := by
  ext v
  simp only [parameterCone, Set.mem_ofPred_eq, Set.mem_iInter, Pi.add_apply]
  have h (a b : ℝ) : 0 < a + b ↔ -b < a := by constructor <;> intro h <;> linarith
  exact forall_congr' fun o => h _ _

theorem isOpen_parameterCone : IsOpen (U₁ I q p x) := by
  let : Finite (simpleRelativeRoots D.i D.ν) := D.chamber.finite
  rw [parameterCone_eq_iInter]
  apply isOpen_iInter_of_finite
  intro o
  exact isOpen_lt continuous_const ((continuous_apply o).comp (λ₁ I q).continuous)

theorem convex_parameterCone : Convex ℝ (U₁ I q p x) := by
  rw [parameterCone_eq_iInter]
  apply convex_iInter
  intro o
  exact convex_halfSpace_gt (((LinearMap.proj o).comp (λ₁ I q).toLinearMap).isLinear) _

local notation "cut" => fun I y => tauHat D.reductive D.maximal D.reflections b.perm I (ht y - p)

set_option maxHeartbeats 1000000 in
/-- Express the affine inequalities at the representative used in rational cutoff bounds. -/
theorem parameterCone_cutoff (v : E) :
    (if v ∈ U₁ I q p x then (1 : ℂ) else 0) =
    (cut I (q.val.out.val * (((σ) v).val.val * x.val)) : ℂ) := by
  let t := flagLift D.reductive D.maximal D.generic b hb I hθ s q
  have he : LeftCosetSpace.mk ((parabolic D.i D.ν (roots b.perm I)).subgroupOf Γ) q.val.out =
      LeftCosetSpace.mk ((parabolic D.i D.ν (roots b.perm I)).subgroupOf Γ) t :=
    (Quotient.out_eq q.val).trans (flagLift_spec D.reductive D.maximal D.generic b hb I hθ s q).1.symm
  have ht' : t.val * q.val.out.val⁻¹ ∈ parabolic D.i D.ν (roots b.perm I) :=
    (LeftCosetSpace.mk_eq_mk_iff _ q.val.out t).mp he
  have h := ExpansionProof.twistedTauHat_mul_left D.reductive D.maximal D.generic D.reflections
    D.iwasawa D.restriction b.perm I ht' p (q.val.out.val * (((σ) v).val.val * x.val))
  rw [mul_assoc t.val,inv_mul_cancel_left] at h
  refine Eq.trans ?_ (congrArg (fun z : ℤ => (z : ℂ)) h)
  change _ = (tauHat D.reductive D.maximal D.reflections b.perm I
    (ht ((flagLift D.reductive D.maximal D.generic b hb I hθ s q).val *
      ((j₀ ((σ) v)).val * x.val)) - p) : ℂ)
  rw [tauHat,flagHeight_translate D.reductive D.maximal D.generic D.reflections b D.iwasawa
    D.restriction hb hθ s I q,← flagLinear_apply]
  rw [strict]
  split_ifs with hv hw hw'
  · exact Int.cast_one.symm
  · exact (hw hv).elim
  · exact (hv hw').elim
  · exact Int.cast_zero.symm

set_option maxHeartbeats 1000000 in
/-- Only finitely many flags of a given type have a cone meeting a compact set
for some outer point in a second compact set. -/
theorem finite_parameterCone {X : Set (H)} (hX : IsCompact X) {K : Set (E)} (hK : IsCompact K) :
    {q : incidentFlags b I s | ∃ x ∈ X, ∃ v ∈ K, v ∈ U₁ I q p x}.Finite := by
  have hc : Continuous (fun v : E => ((σ) v).val.val) :=
    continuous_subtype_val.comp (continuous_subtype_val.comp (continuous_centralizerSection s m S))
  have hY := (hK.image hc).mul (hX.image continuous_subtype_val)
  have h := CutoffBoundsProof.finite_active D.reductive D.maximal D.generic D.reflections
    D.iwasawa D.restriction b.perm I p _ hY
  refine (h.preimage (Subtype.val_injective (p := fun q => q ∈ incidentFlags b I s)).injOn).subset ?_
  rintro q ⟨y,hy,v,hv,hq⟩
  refine ⟨((σ) v).val.val * y.val,⟨_,⟨v,hv,rfl⟩,_,⟨y,hy,rfl⟩,rfl⟩,?_⟩
  change (cut I (q.val.out.val * (((σ) v).val.val * y.val)) : ℂ) ≠ 0
  rw [← D.parameterCone_cutoff b hθ hb s m S I q p y v, ite_eq_left hq]
  exact one_ne_zero

set_option maxHeartbeats 1000000 in
/-- Pointwise expansion with any finite lists containing every contributing flag. -/
theorem parameterDensity_finite (ω : A →* Circle) (v : E)
    (J : ∀ I : Index b.perm, Finset (incidentFlags b I s))
    (hJ : ∀ I q, v ∈ U₁ I q p x → q ∈ J I) :
    parameterDensity D b s m S ω p x v =
    letI := indices D.reductive D.maximal b.perm
    ∑ I : Index b.perm, (-1 : ℂ) ^ exponent b.perm I *
      ∑ q ∈ J I, (U₁ I q p x).indicator (fun w => (ω ((σ) w).val.val : ℂ)) v := by
  let := indices D.reductive D.maximal b.perm
  rw [D.parameterDensity_affine b hθ hb,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hz (r : incidentFlags b i s) (hr : r ∉ J i) :
      (strict b.perm i (λ₁ i r v + t₁ i r x p) : ℂ) = 0 := by
    have hn : v ∉ U₁ i r p x := fun h => hr (hJ i r h)
    rw [strict]
    split
    · rename_i h
      exact (hn h).elim
    · exact Int.cast_zero
  rw [tsum_eq_sum hz,mul_left_comm,Finset.mul_sum]
  refine congrArg (_ * ·) (Finset.sum_congr rfl fun r _ => ?_)
  rw [strict]
  split
  · rename_i h
    have h' : v ∈ U₁ i r p x := h
    rw [Set.indicator_of_mem h',Int.cast_one,mul_one]
  · rename_i h
    have h' : v ∉ U₁ i r p x := h
    rw [Set.indicator_of_notMem h',Int.cast_zero,mul_zero]

end Langlands.TraceFormula.Ordinary.Truncation.Data
