import Langlands.TraceFormula.GeometricKernel.ParameterCone

/-! # Integrals over bounded parts of the affine flag regions -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory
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

attribute [local instance] Data.mono centralizerTorusAffine componentAdelicTopology

local notation "A" => AdelicGroupPoints F G
local notation "H" => normOneSubgroup F G
local notation "E" => centralizerParameter s m
local notation "σ" => centralizerSection s m S
local notation "U₁" => parameterCone D b hθ hb s m S
local notation "C" => twistedCentralizer (normOneTwist θ) (normOnePoint (regularPoint s))

variable (p : V D.torus) (x : normOneSubgroup F G)
  {K : Set (centralizerParameter s m)} (J : ∀ I : Index b.perm, Finset (incidentFlags b I s))

/-- The same lists work for every section on a compact range of arguments. -/
theorem exists_coneLists {X : Set (H)} (hX : IsCompact X) (hK : IsCompact K) :
    ∃ J : ∀ I : Index b.perm, Finset (incidentFlags b I s),
      ∀ S : TorusSection (identityComponent m.Z), ∀ x ∈ X, ∀ v ∈ K, ∀ I q,
        v ∈ D.parameterCone b hθ hb s m S I q p x → q ∈ J I := by
  obtain ⟨S₀⟩ := (torusSection_exists (identityComponent m.Z) m.torus).2
  refine ⟨fun I => (D.finite_parameterCone b hθ hb s m S₀ I p hX hK).toFinset,?_⟩
  intro S y hy v hv I q hq
  rw [Set.Finite.mem_toFinset]
  exact ⟨y,hy,v,hv,by rw [D.parameterCone_independent b hθ hb s m S₀ I q p y S]; exact hq⟩

variable [MeasurableSpace (centralizerParameter s m)] [BorelSpace (centralizerParameter s m)]

/-- Signed sum over the intersections with a common set `K`. -/
def coneIntegral (K : Set (E)) (μE : Measure (E)) (f : (E) → ℂ) : ℂ :=
  letI := indices D.reductive D.maximal b.perm
  ∑ I : Index b.perm, (-1 : ℂ) ^ exponent b.perm I *
    ∑ q ∈ J I, ∫ v in K ∩ U₁ I q p x, f v ∂μE

local notation "T₁" => coneIntegral D b hθ hb s m S p x J K

omit [BorelSpace (centralizerParameter s m)] in
theorem coneIntegral_one (μE : Measure (E)) :
    T₁ μE (fun _ => 1) =
    letI := indices D.reductive D.maximal b.perm
    ∑ I : Index b.perm, (-1 : ℂ) ^ exponent b.perm I *
      ∑ q ∈ J I, (μE.real (K ∩ U₁ I q p x) : ℂ) := by
  simp only [coneIntegral,setIntegral_const,Complex.real_smul,mul_one]

variable {ω : AdelicGroupPoints F G →* Circle}

set_option maxHeartbeats 1300000 in
/-- Integrate the signed density by first restricting to a compact set
containing its support, then splitting the resulting finite sums. -/
theorem integral_parameterDensity_eq_coneIntegral (μE : Measure (E)) [IsFiniteMeasureOnCompacts μE]
    (hω : Continuous ω) (hK : IsCompact K)
    (hs : Function.support (parameterDensity D b s m S ω p x) ⊆ K)
    (hJ : ∀ v ∈ K, ∀ I q, v ∈ U₁ I q p x → q ∈ J I) :
    (∫ v, parameterDensity D b s m S ω p x v ∂μE) =
    T₁ μE (fun w => (ω ((σ) w).val.val : ℂ)) := by
  let := indices D.reductive D.maximal b.perm
  let f : (E) → ℂ := fun w => (ω ((σ) w).val.val : ℂ)
  let g := fun I (q : incidentFlags b I s) => (U₁ I q p x).indicator f
  have hC : Continuous f := continuous_subtype_val.comp (hω.comp
    (continuous_subtype_val.comp (continuous_subtype_val.comp (continuous_centralizerSection s m S))))
  have hf : Integrable f (μE.restrict K) := hC.continuousOn.integrableOn_compact hK
  have hu (I : Index b.perm) (q : incidentFlags b I s) : MeasurableSet (U₁ I q p x) :=
    (D.isOpen_parameterCone b hθ hb s m S I q p x).measurableSet
  have hg (I : Index b.perm) (q : incidentFlags b I s) : Integrable (g I q) (μE.restrict K) :=
    hf.indicator (hu I q)
  have hi (I : Index b.perm) : Integrable
      (fun v => (-1 : ℂ) ^ exponent b.perm I * ∑ q ∈ J I, g I q v) (μE.restrict K) :=
    (integrable_finsetSum (J I) fun q _ => hg I q).const_mul _
  have hz (v : E) (hv : v ∉ K) : parameterDensity D b s m S ω p x v = 0 :=
    Classical.byContradiction fun h => hv (hs h)
  have he : Set.EqOn (parameterDensity D b s m S ω p x)
      (fun v => ∑ I, (-1 : ℂ) ^ exponent b.perm I * ∑ q ∈ J I, g I q v) K :=
    fun v hv => D.parameterDensity_finite b hθ hb s m S p x ω v J (hJ v hv)
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hz,setIntegral_congr_fun hK.measurableSet he,
    integral_finsetSum _ (fun I _ => hi I)]
  unfold coneIntegral
  refine Finset.sum_congr rfl fun I _ => ?_
  rw [integral_const_mul,integral_finsetSum _ fun q _ => hg I q]
  exact congrArg (_ * ·) (Finset.sum_congr rfl fun q _ => setIntegral_indicator (hu I q))

section Weight

variable {D b hθ hb s} {M : OrbitalMeasures θ (regularPoint s)} (L : D.FlagMeasures b hθ hb s M)

set_option maxHeartbeats 1100000 in
/-- Height weight for a continuous character, including the vanishing case. -/
theorem FlagMeasures.heightWeight_eq_coneIntegral (hω : Continuous ω) (hK : IsCompact K)
    (hs : Function.support (parameterDensity D b s m S ω p x) ⊆ K)
    (hJ : ∀ v ∈ K, ∀ I q, v ∈ U₁ I q p x → q ∈ J I) :
    L.heightWeight ω p x = if ∀ a ∈ D.flagHeightKernel b hθ hb s, ω a.val.val = 1 then
      T₁ (L.parameterMeasure m S) (fun w => (ω ((σ) w).val.val : ℂ)) else 0 := by
  split
  · rename_i hN
    have := L.parameterMeasure_haar m S
    rw [L.heightWeight_eq_integral m S hN]
    exact D.integral_parameterDensity_eq_coneIntegral b hθ hb s m S p x J _ hω hK hs hJ
  · rename_i hn
    rw [heightWeight,ite_eq_right hn]

set_option maxHeartbeats 1100000 in
/-- For a character trivial on the norm-one centralizer the terms are volumes. -/
theorem FlagMeasures.heightWeight_eq_coneVolumes (hω : Continuous ω)
    (htriv : ∀ a : C, ω a.val.val = 1) (hK : IsCompact K)
    (hs : Function.support (parameterDensity D b s m S ω p x) ⊆ K)
    (hJ : ∀ v ∈ K, ∀ I q, v ∈ U₁ I q p x → q ∈ J I) :
    L.heightWeight ω p x =
    letI := indices D.reductive D.maximal b.perm
    ∑ I : Index b.perm, (-1 : ℂ) ^ exponent b.perm I *
      ∑ q ∈ J I, ((L.parameterMeasure m S).real (K ∩ U₁ I q p x) : ℂ) := by
  have hN : ∀ a ∈ D.flagHeightKernel b hθ hb s, ω a.val.val = 1 := fun a _ => htriv a
  have he : (fun w : E => (ω ((σ) w).val.val : ℂ)) = fun _ => 1 := by
    funext w
    rw [htriv,Circle.coe_one]
  rw [L.heightWeight_eq_coneIntegral m S p x J hω hK hs hJ,ite_eq_left hN,he]
  exact D.coneIntegral_one b hθ hb s m S p x J _

end Weight

end Langlands.TraceFormula.Ordinary.Truncation.Data
