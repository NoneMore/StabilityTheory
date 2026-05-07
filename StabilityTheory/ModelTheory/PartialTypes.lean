import Mathlib.Data.Finset.Preimage
import Mathlib.ModelTheory.Satisfiability
import StabilityTheory.ModelTheory.LanguageMap
import StabilityTheory.ModelTheory.Semantics

open Set

namespace FirstOrder

namespace Language

namespace Theory

variable {L : Language.{u, v}} (T : L.Theory) (α : Type w)

/-- The theory obtained from `T` by adjoining a set of formulas in variables `α`, viewed as
sentences in the language with constants for `α`. -/
def withSet {α} (S : Set (L.Formula α)) : L[[α]].Theory :=
  ((L.lhomWithConstants α).onTheory T ∪ Formula.equivSentence '' S)

/-- A partial type over `T` in variables `α` is a set of formulas consistent with `T`. -/
structure PartialType where
  /-- The underlying set of formulas. -/
  toSet : Set (L.Formula α)
  /-- Consistency with `T`, packaged as satisfiability in the language with constants for `α`. -/
  isSatisfiable' :
    (T.withSet toSet).IsSatisfiable

variable {T α}

/-- Partial types over a parameter set `A` in a structure `M`, implemented as partial types over
the complete `L[[A]]`-theory of `M`. -/
abbrev PartialTypeOver {M : Type u'} [L.Structure M] (A : Set M) (α : Type w) :=
  (L[[A]].completeTheory M).PartialType α

namespace PartialType

attribute [coe] PartialType.toSet

/-- Construct a partial type from a set of formulas via consistency. -/
def ofSet (S : Set (L.Formula α)) (hS : (T.withSet S).IsSatisfiable) :
    T.PartialType α :=
  ⟨S, hS⟩

@[simp]
theorem toSet_ofSet (S : Set (L.Formula α)) (hS : (T.withSet S).IsSatisfiable) :
    (ofSet S hS).toSet = S :=
  rfl

instance : SetLike (T.PartialType α) (L.Formula α) :=
  ⟨fun p => p.toSet, fun p q h => by
    cases p
    cases q
    congr⟩

@[simp]
theorem coe_ofSet (S : Set (L.Formula α))
    (hS : (T.withSet S).IsSatisfiable) :
    ((ofSet S hS : T.PartialType α) : Set (L.Formula α)) = S :=
  rfl

instance : PartialOrder (T.PartialType α) :=
  .ofSetLike (T.PartialType α) (L.Formula α)

theorem lt_iff_ssubset {p : T.PartialType α} {q : T.PartialType α} :
    (p < q) ↔ (p.toSet ⊂ q.toSet) := by
  constructor <;> intro h
  · exact Set.ssubset_of_ssubset_of_subset h fun a b => b
  · exact gt_iff_lt.mp h

/-- The theory associated to a partial type. -/
def toTheory (p : T.PartialType α) : L[[α]].Theory :=
  T.withSet p.toSet

@[simp]
theorem mem_toTheory (φ : L[[α]].Sentence) (p : T.PartialType α) :
    φ ∈ p.toTheory ↔ φ ∈ T.withSet p.toSet := by
  simp [toTheory]

theorem isSatisfiable (p : T.PartialType α) : p.toTheory.IsSatisfiable := by
  simpa [toTheory] using p.isSatisfiable'

theorem subset_toTheory (p : T.PartialType α) :
    (L.lhomWithConstants α).onTheory T ⊆ p.toTheory := by
  intro φ hφ
  exact Or.inl hφ

theorem toTheory_mono {p : T.PartialType α} {q : T.PartialType α} (h : p ≤ q) :
    p.toTheory ⊆ q.toTheory := by
  simp only [toTheory, withSet, union_subset_iff, subset_union_left, image_subset_iff,
    preimage_union, Equiv.preimage_image, true_and]
  exact subset_union_of_subset_right h _

theorem mem_toTheory_of_mem (p : T.PartialType α) {φ : L.Formula α} (h : φ ∈ p) :
    Formula.equivSentence φ ∈ p.toTheory := by
  exact Or.inr ⟨φ, h, rfl⟩

theorem not_mem_and_mem_not (p : T.PartialType α) :
    ∀ (φ : L.Formula α), ¬(φ ∈ p ∧ φ.not ∈ p) := by
  rintro φ ⟨hφ, hφnot⟩
  obtain ⟨M⟩ := p.isSatisfiable
  letI : (L.lhomWithConstants α).IsExpansionOn M := LHom.isExpansionOn_reduct _ _
  have hM : φ.Realize fun a ↦ (L.con a : M) := by
    exact (Formula.realize_equivSentence M φ).1 <|
      M.is_model.realize_of_mem _ (p.mem_toTheory_of_mem hφ)
  have hnM : φ.not.Realize fun a ↦ (L.con a : M) := by
    exact (Formula.realize_equivSentence M φ.not).1 <|
      M.is_model.realize_of_mem _ (p.mem_toTheory_of_mem hφnot)
  exact (Formula.realize_not).1 hnM hM

theorem isMax_iff_forall_mem_or_not_mem (p : T.PartialType α) :
    IsMax p ↔ ∀ (φ : L.Formula α), φ ∈ p ∨ φ.not ∈ p := by
  rw [isMax_iff_forall_not_lt]
  constructor
  · intro h
    contrapose! h
    obtain ⟨φ, hφ, hφn⟩ := h
    obtain ⟨M⟩ := p.isSatisfiable
    haveI : (L.lhomWithConstants α).IsExpansionOn M :=
      LHom.isExpansionOn_reduct _ _
    let v : α → M := fun a => L.con a
    have h_ext : ∀ {ψ : L.Formula α}, ψ.Realize v → ψ ∉ p → ∃ q : T.PartialType α, p < q := by
      intro ψ hψ hψn
      let q : T.PartialType α := by
        refine ofSet (p.toSet ∪ {ψ}) ?_
        haveI : M ⊨ (T.withSet (p.toSet ∪ {ψ})) := by
          simp only [union_singleton, model_iff]
          intro χ hχ
          rcases hχ with hχ | hχ
          · exact M.is_model.realize_of_mem χ (p.subset_toTheory hχ)
          · rcases hχ with ⟨χ', hχ'eq | hχ'im, hχ''⟩
            · simp only [← hχ'', hχ'eq, Formula.realize_equivSentence]
              exact hψ
            · simp only [← hχ'']
              exact M.is_model.realize_of_mem
                (Formula.equivSentence χ') (mem_toTheory_of_mem p hχ'im)
        exact Model.isSatisfiable M
      exact ⟨q, by simpa [PartialType.lt_iff_ssubset, q] using ssubset_insert hψn⟩
    have h_realize : φ.Realize v ∨ φ.not.Realize v := Formula.realize_sup.mp fun a ↦ a
    exact h_realize.elim (fun hφr => h_ext hφr hφ) fun hφnr => h_ext hφnr hφn
  · intro h
    contrapose! h
    obtain ⟨q, hq⟩ := h
    rw [PartialType.lt_iff_ssubset] at hq
    obtain ⟨φ, hφq, hφp⟩ := Set.exists_of_ssubset hq
    refine ⟨φ, hφp, ?_⟩
    intro hφn
    exact (q.not_mem_and_mem_not φ) ⟨hφq, hq.1 hφn⟩

/-- A tuple realizes a partial type if it realizes every formula in it. -/
def RealizedBy {M : Type w'} [L.Structure M] (p : T.PartialType α) (v : α → M) : Prop :=
  ∀ φ ∈ p, φ.Realize v

/-- A partial type is realized in a structure if some tuple realizes it. -/
@[nolint unusedArguments]
def IsRealizedIn (p : T.PartialType α) (M : Type w') [L.Structure M] [M ⊨ T] [Nonempty M] :
    Prop :=
  ∃ v : α → M, p.RealizedBy v

/-- The reduct to `L` of a model of `p.toTheory`, viewed as a model of `T`. -/
def reductModelType (p : T.PartialType α) (M : p.toTheory.ModelType) : T.ModelType :=
  (M.subtheoryModel p.subset_toTheory).reduct (L.lhomWithConstants α)

@[simp]
theorem coe_reductModelType (p : T.PartialType α) (M : p.toTheory.ModelType) :
    (p.reductModelType M : Type _) = M :=
  rfl

/-- Every model of `p.toTheory` canonically realizes `p` after forgetting the added constants. -/
theorem isRealizedIn_reductModelType (p : T.PartialType α) (M : p.toTheory.ModelType) :
    p.IsRealizedIn (p.reductModelType M) := by
  refine ⟨fun a ↦ (L.con a : M), ?_⟩
  intro φ hφ
  have hφ' : M ⊨ Formula.equivSentence φ :=
    M.is_model.realize_of_mem _ (p.mem_toTheory_of_mem hφ)
  letI : (L.lhomWithConstants α).IsExpansionOn M := LHom.isExpansionOn_reduct _ _
  exact (Formula.realize_equivSentence M φ).1 hφ'

theorem exists_modelType_isRealizedIn (p : T.PartialType α) :
    ∃ M : Theory.ModelType.{u, v, max u v w} T, p.IsRealizedIn M := by
  obtain ⟨M⟩ := p.isSatisfiable
  exact ⟨p.reductModelType M, p.isRealizedIn_reductModelType M⟩

/-- Compactness for partial types: a set of formulas extends to a partial type over `T` if and
only if every finite subset is realized in some model of `T`. -/
theorem partialType_iff_finitelyRealizable
    (S : Set (L.Formula α)) :
    ((T.withSet S).IsSatisfiable) ↔
      ∀ s : Finset (L.Formula α), (↑s : Set (L.Formula α)) ⊆ S →
        ∃ M : Theory.ModelType.{u, v, max u v w} T,
          ∃ v : α → M, ∀ φ ∈ s, φ.Realize v := by
  constructor <;> intro h
  · let p := PartialType.ofSet S h
    obtain ⟨M⟩ := h
    intro s hs
    exists (p.reductModelType M)
    obtain ⟨v, hv⟩ := p.isRealizedIn_reductModelType M
    aesop
  · rw [isSatisfiable_iff_isFinitelySatisfiable]
    intro T0 hT0
    classical
    let s : Finset (L.Formula α) :=
      (T0.map (Formula.equivSentence).symm.toEmbedding).filter fun φ => φ ∈ S
    have hs : (↑s : Set (L.Formula α)) ⊆ S := by
      intro φ hφ
      simp only [Finset.coe_filter, Finset.mem_map_equiv, _root_.Equiv.symm_symm, mem_setOf_eq,
        s] at hφ
      exact hφ.2
    obtain ⟨M, v, hv⟩ := h s hs
    letI : (constantsOn α).Structure M := constantsOn.structure v
    have hM : M ⊨ (L.lhomWithConstants α).onTheory T := by
      simp only [LHom.onTheory_model]
      infer_instance
    haveI : M ⊨ (T0 : L[[α]].Theory) := by
      simp only [model_iff, SetLike.mem_coe]
      intro φ hφ
      rcases hT0 hφ with hφT | hφS
      · exact hM.realize_of_mem _ hφT
      · obtain ⟨ψ, hψS, rfl⟩ := hφS
        have hψ : ψ ∈ s := by
          simpa [s, hψS] using hφ
        exact
          (Formula.realize_equivSentence_symm M (Formula.equivSentence ψ) v).1
            (by simpa using hv ψ hψ)
    exact ⟨ModelType.of (T0 : L[[α]].Theory) M⟩

variable {M : Type u'} [L.Structure M] [Nonempty M]

theorem partialType_completeTheory_iff_finitelyRealizable
    (S : Set (L.Formula α)) :
    (((L.completeTheory M).withSet S).IsSatisfiable) ↔
      ∀ s : Finset (L.Formula α), (↑s : Set (L.Formula α)) ⊆ S →
        ∃ v : α → M, ∀ φ ∈ s, φ.Realize v := by
  classical
  constructor
  · intro h s hs
    obtain ⟨N, v, hv⟩ := (partialType_iff_finitelyRealizable S).1 h s hs
    let ψ : L.Formula α := Formula.iInf fun φ : s => (φ : L.Formula α)
    have hψN : ψ.Realize v := by
      simp only [Formula.realize_iInf, Subtype.forall, ψ]
      aesop
    have hψexN : ψ.exClosure.Realize N := by
      letI : (constantsOn α).Structure N := constantsOn.structure v
      exact Formula.realize_exClosure_of_realize_equivSentence
        ((Formula.realize_equivSentence N ψ).2 hψN)
    have hψexM : ψ.exClosure.Realize M :=
      ((L.realize_iff_of_model_completeTheory M N ψ.exClosure).1 hψexN)
    obtain ⟨vM, hvM⟩ :=
      Formula.exists_realize_equivSentence_of_realize_exClosure hψexM
    have hψM : ψ.Realize vM := by
      letI : (constantsOn α).Structure M := constantsOn.structure vM
      simpa using (Formula.realize_equivSentence M ψ).1 hvM
    exists vM
    aesop
  · intro h
    rw [partialType_iff_finitelyRealizable S]
    intro s hs
    obtain ⟨v, hv⟩ := h s hs
    letI : (constantsOn α).Structure M := constantsOn.structure v
    have hModel :
        M ⊨ (L.lhomWithConstants α).onTheory (L.completeTheory M) ∪
          Formula.equivSentence '' (↑s : Set (L.Formula α)) := by
      simp only [Theory.model_iff]
      intro φ hφ
      rcases hφ with hφT | hφS
      · exact (((LHom.onTheory_model _ _).2 inferInstance).realize_of_mem _ hφT)
      · rcases hφS with ⟨ψ, hψ, rfl⟩
        exact (Formula.realize_equivSentence M ψ).2 (hv ψ hψ)
    haveI :
        M ⊨ (L.lhomWithConstants α).onTheory (L.completeTheory M) ∪
          Formula.equivSentence '' (↑s : Set (L.Formula α)) :=
      hModel
    have hSat :
        (((L.lhomWithConstants α).onTheory (L.completeTheory M) ∪
            Formula.equivSentence '' (↑s : Set (L.Formula α))).IsSatisfiable) :=
      Theory.Model.isSatisfiable M
    exact
      (partialType_iff_finitelyRealizable (↑s : Set (L.Formula α))).1 hSat s fun _ hφ => hφ

theorem partialType_completeTheory_mapExpansion
    {L₁ L₂ : Language.{u, v}} [L₁.Structure M] [L₂.Structure M]
    {φ : L₁ →ᴸ L₂} (hφ : φ.Injective) [φ.IsExpansionOn M]
    {S : Set (L₁.Formula α)}
    (hS : (((L₁.completeTheory M).withSet S).IsSatisfiable)) :
    (((L₂.completeTheory M).withSet (φ.onFormulaSet S)).IsSatisfiable) := by
  rw [partialType_completeTheory_iff_finitelyRealizable] at hS ⊢
  intro s hs
  classical
  let t : Finset (L₁.Formula α) := s.preimage (φ.onFormulaEmbedding hφ)
    (φ.onFormulaEmbedding hφ).injective.injOn
  have ht : (↑t : Set (L₁.Formula α)) ⊆ S := by
    intro ψ hψ
    rcases (LHom.mem_onFormulaSet.mp <| hs (by aesop)) with ⟨ψ', hψ'S, hψ'eq⟩
    exact (LHom.onFormula_injective hφ hψ'eq) ▸ hψ'S
  obtain ⟨v, hv⟩ := hS t ht
  refine ⟨v, ?_⟩
  intro θ hθ
  rcases (LHom.mem_onFormulaSet.mp (hs hθ)) with ⟨ψ, hψS, hψeq⟩
  simpa [← hψeq] using hv ψ <| (by simpa [t, LHom.onFormulaEmbedding, hψeq] using hθ)

variable {A : Set M}

/-- Over the complete theory of a structure `M`, a set of formulas with parameters from `A`
defines a partial type if and only if every finite subset is realized in `M` itself. -/
theorem partialTypeOver_iff_finitelyRealizable
    (S : Set (L[[A]].Formula α)) :
    (((L[[A]].completeTheory M).withSet S).IsSatisfiable) ↔
      ∀ s : Finset (L[[A]].Formula α), (↑s : Set (L[[A]].Formula α)) ⊆ S →
        ∃ v : α → M,
          ∀ φ ∈ s, φ.Realize v := by
  simpa using
    (partialType_completeTheory_iff_finitelyRealizable S)

variable {B : Set M}

/-- Reinterpret a set of formulas with parameters from `A` as a set of formulas with parameters
from `B` along the inclusion. -/
def liftSet (hAB : A ⊆ B) (S : Set (L[[A]].Formula α)) : Set (L[[B]].Formula α) :=
  (L.lhomWithConstantsMap (Set.inclusion hAB)).onFormulaSet S

omit [L.Structure M] [Nonempty M] in
@[simp]
theorem mem_liftSet (hAB : A ⊆ B) {S : Set (L[[A]].Formula α)}
    {φ : L[[B]].Formula α} :
    φ ∈ liftSet hAB S ↔
      ∃ ψ ∈ S, (L.lhomWithConstantsMap (Set.inclusion hAB)).onFormula ψ = φ :=
  LHom.mem_onFormulaSet

/-- Restrict a set of formulas over `B` to the formulas over `A` whose lifts belong to the
original set. This is a preimage operation: formulas using parameters from `B` outside `A` are
not represented in the resulting set. -/
def restrictSet (hAB : A ⊆ B) (S : Set (L[[B]].Formula α)) : Set (L[[A]].Formula α) :=
  {φ | (L.lhomWithConstantsMap (Set.inclusion hAB)).onFormula φ ∈ S}

omit [L.Structure M] [Nonempty M] in
@[simp]
theorem mem_restrictSet (hAB : A ⊆ B) {S : Set (L[[B]].Formula α)}
    {φ : L[[A]].Formula α} :
    φ ∈ restrictSet hAB S ↔
      (L.lhomWithConstantsMap (Set.inclusion hAB)).onFormula φ ∈ S :=
  Iff.rfl

omit [L.Structure M] [Nonempty M] in
@[simp]
theorem restrictSet_liftSet (hAB : A ⊆ B) (S : Set (L[[A]].Formula α)) :
    restrictSet hAB (liftSet hAB S) = S := by
  ext φ
  constructor
  · intro hφ
    rcases (mem_liftSet hAB).mp hφ with ⟨ψ, hψ, hψφ⟩
    have hψ_eq : ψ = φ :=
      LHom.onFormula_injective
        (LHom.lhomWithConstantsMap_injective (L := L) (Set.inclusion_injective hAB)) hψφ
    simpa [hψ_eq] using hψ
  · intro hφ
    exact ⟨φ, hφ, rfl⟩

omit [L.Structure M] [Nonempty M] in
theorem liftSet_restrictSet_subset (hAB : A ⊆ B) (S : Set (L[[B]].Formula α)) :
    liftSet hAB (restrictSet hAB S) ⊆ S := by
  intro φ hφ
  rcases (mem_liftSet hAB).mp hφ with ⟨ψ, hψ, rfl⟩
  exact hψ

/-- Restricting a consistent set of formulas over `B` gives a consistent set of formulas over
`A`. -/
theorem partialTypeOver_restrictSet (hAB : A ⊆ B) {S : Set (L[[B]].Formula α)}
    (hS : (((L[[B]].completeTheory M).withSet S).IsSatisfiable)) :
    (((L[[A]].completeTheory M).withSet (restrictSet hAB S)).IsSatisfiable) := by
  rw [partialTypeOver_iff_finitelyRealizable] at hS ⊢
  intro s hs
  let f : L[[A]].Formula α ↪ L[[B]].Formula α :=
    (L.lhomWithConstantsMap (Set.inclusion hAB)).onFormulaEmbedding
      (LHom.lhomWithConstantsMap_injective <| Set.inclusion_injective hAB)
  obtain ⟨v, hv⟩ := hS (s.map f) (by
    intro φ hφ
    rcases Finset.mem_map.mp hφ with ⟨ψ, hψ, rfl⟩
    simpa [f, LHom.onFormulaEmbedding] using hs hψ)
  refine ⟨v, fun φ hφ => ?_⟩
  simpa [f, LHom.onFormulaEmbedding] using
    hv (f φ) (Finset.mem_map.mpr ⟨φ, hφ, rfl⟩)

/-- Restrict a partial type over `B` to the smaller parameter set `A`. -/
def restrictParams (hAB : A ⊆ B) (p : PartialTypeOver (L := L) B α) :
   PartialTypeOver (L := L) A α :=
  ofSet
    (restrictSet hAB (p : Set (L[[B]].Formula α)))
    (partialTypeOver_restrictSet (S := (p : Set (L[[B]].Formula α))) hAB p.isSatisfiable')

@[simp]
theorem coe_restrictParams (hAB : A ⊆ B) (p : PartialTypeOver (L := L) B α) :
    ((restrictParams hAB p : (L[[A]].completeTheory M).PartialType α) :
      Set (L[[A]].Formula α)) =
      restrictSet hAB (p : Set (L[[B]].Formula α)) := by
  rw [restrictParams, coe_ofSet]

/-- Restriction of parameters preserves maximality of partial types. -/
theorem isMax_restrictParams (hAB : A ⊆ B)
    {p : PartialTypeOver (L := L) B α} (hp : IsMax p) :
    IsMax (p.restrictParams hAB) := by
  rw [isMax_iff_forall_mem_or_not_mem] at ⊢ hp
  intro φ
  rcases hp <|
    (L.lhomWithConstantsMap (Set.inclusion hAB)).onFormula φ with hφT | hφF
  · left
    simpa [restrictParams, restrictSet]
  · right
    simpa [restrictParams, restrictSet]

/-- A partial type over `A` stays a partial type over any larger parameter set `B`. -/
theorem partialTypeOver_mono (hAB : A ⊆ B) {S : Set (L[[A]].Formula α)}
    (hS : (((L[[A]].completeTheory M).withSet S).IsSatisfiable)) :
    (((L[[B]].completeTheory M).withSet (liftSet hAB S)).IsSatisfiable) := by
  simpa [liftSet] using
    (partialType_completeTheory_mapExpansion
      (LHom.lhomWithConstantsMap_injective (L := L) (Set.inclusion_injective hAB)) hS)

/-- Lift a partial type over `A` to a partial type over the larger parameter set `B`. -/
def liftParams (hAB : A ⊆ B) (p : PartialTypeOver (L := L) A α) :
   PartialTypeOver (L := L) B α :=
  ofSet
    (liftSet hAB (p : Set (L[[A]].Formula α)))
    (partialTypeOver_mono (S := (p : Set (L[[A]].Formula α))) hAB p.isSatisfiable')

@[simp]
theorem coe_liftParams (hAB : A ⊆ B) (p : PartialTypeOver (L := L) A α) :
    ((liftParams hAB p : (L[[B]].completeTheory M).PartialType α) :
      Set (L[[B]].Formula α)) =
      liftSet hAB (p : Set (L[[A]].Formula α)) := by
  rw [liftParams, coe_ofSet]

/-- A set of formulas with parameters from `A` is a partial type over `M` exactly when, after
reinterpreting those parameters as constants from `M`, it is realized in a model of the elementary
diagram of `M`. -/
theorem partialTypeOver_iff_realizedIn_elementaryExtension
    (S : Set (L[[A]].Formula α)) :
    (((L[[A]].completeTheory M).withSet S).IsSatisfiable) ↔
      ∃ N : Theory.ModelType.{max u u', v, max (max (max u u') v) w} (L.elementaryDiagram M),
        ∃ v : α → N,
          ∀ φ ∈ S,
            ((L.lhomWithConstantsMap ((↑) : A → M)).onFormula φ).Realize v := by
  classical
  constructor
  · intro hS
    let S' : Set (L[[M]].Formula α) :=
      (L.lhomWithConstantsMap ((↑) : A → M)).onFormulaSet S
    haveI : (LHom.constantsOnMap ((↑) : A → M)).IsExpansionOn M :=
      constantsOnMap_isExpansionOn rfl
    haveI : (L.lhomWithConstantsMap ((↑) : A → M)).IsExpansionOn M :=
      LHom.sumMap_isExpansionOn _ _ _
    have hS' : (((L.elementaryDiagram M).withSet S').IsSatisfiable) := by
      simpa [S', elementaryDiagram] using
        (partialType_completeTheory_mapExpansion
          (LHom.lhomWithConstantsMap_injective (L := L) (fun _ _ h => Subtype.ext h)) hS)
    let p : (L.elementaryDiagram M).PartialType α := ofSet S' hS'
    obtain ⟨N, v, hv⟩ := exists_modelType_isRealizedIn p
    refine ⟨N, v, ?_⟩
    intro φ hφ
    exact hv _ (by
      change (L.lhomWithConstantsMap ((↑) : A → M)).onFormula φ ∈ S'
      exact ⟨φ, hφ, rfl⟩)
  · rintro ⟨N, v, h⟩
    rw [partialTypeOver_iff_finitelyRealizable]
    intro s hs
    let ψ : L[[A]].Formula α := Formula.iInf fun φ : s => (φ : L[[A]].Formula α)
    let ψ' : L[[M]].Formula α := (L.lhomWithConstantsMap ((↑) : A → M)).onFormula ψ
    letI : L[[↑A]].Structure ↑N :=
      (L.lhomWithConstantsMap ((↑) : A → M)).reduct ↑N
    haveI : (L.lhomWithConstantsMap ((↑) : A → M)).IsExpansionOn ↑N :=
      LHom.isExpansionOn_reduct (L.lhomWithConstantsMap ((↑) : A → M)) N
    have : ψ'.Realize v := by
      simp only [LHom.realize_onFormula, Formula.realize_iInf, Subtype.forall, ψ', ψ]
      intro φ hφ
      specialize h φ (mem_of_subset_of_mem hs hφ)
      simpa [ψ', ψ] using h
    let ψ'' : L[[M]].Sentence := ψ'.exClosure
    have hψ'' : ψ''.Realize N := by
      simp only [Formula.realize_exClosure, ψ'']
      exists v ∘ (↑)
      exact (BoundedFormula.realize_restrictFreeVar'
        (s := (ψ'.freeVarFinset : Set α)) Set.Subset.rfl (v := v)).2 this
    haveI : (L.lhomWithConstants M).IsExpansionOn ↑N :=
      LHom.isExpansionOn_reduct (L.lhomWithConstants M) N
    rw [realize_iff_of_model_completeTheory M N] at hψ''
    rw [Formula.realize_exClosure] at hψ''
    obtain ⟨w, hw⟩ := hψ''
    let vM : α → M := fun a =>
      if hmem : a ∈ ψ'.freeVarFinset then w ⟨a, hmem⟩ else Classical.choice inferInstance
    have hwEq : vM ∘ (↑) = w := by aesop
    haveI : (LHom.constantsOnMap ((↑) : A → M)).IsExpansionOn M :=
      constantsOnMap_isExpansionOn rfl
    haveI : (L.lhomWithConstantsMap ((↑) : A → M)).IsExpansionOn M :=
      LHom.sumMap_isExpansionOn _ _ _
    exists vM
    suffices hψ' : ψ'.Realize vM by
      simpa [ψ', ψ] using hψ'
    exact (BoundedFormula.realize_restrictFreeVar vM (congrFun (id (Eq.symm hwEq)))).mp hw

/-- A set of formulas with parameters from `A` is a partial type over `M` exactly when it is
realized in a model of the elementary diagram of `M` together with an explicit elementary
embedding `M ↪ₑ[L] N`. -/
theorem partialTypeOver_iff_realizedIn_elementaryExtension_with_embedding
    (S : Set (L[[A]].Formula α)) :
    (((L[[A]].completeTheory M).withSet S).IsSatisfiable) ↔
      ∃ N : Theory.ModelType.{max u u', v, max (max (max u u') v) w} (L.elementaryDiagram M),
        ∃ _ : M ↪ₑ[L] N,
          ∃ v : α → N,
            ∀ φ ∈ S,
              ((L.lhomWithConstantsMap ((↑) : A → M)).onFormula φ).Realize v := by
  constructor
  · intro hS
    obtain ⟨N, v, hv⟩ :=
      (partialTypeOver_iff_realizedIn_elementaryExtension
        (L := L) (M := M) (A := A) (α := α) S).1 hS
    haveI : (L.lhomWithConstants M).IsExpansionOn N := LHom.isExpansionOn_reduct _ _
    let f : M ↪ₑ[L] N := ElementaryEmbedding.ofModelsElementaryDiagram (L := L) (M := M) N
    exact ⟨N, f, v, hv⟩
  · rintro ⟨N, _, v, hv⟩
    exact
      (partialTypeOver_iff_realizedIn_elementaryExtension
        (L := L) (M := M) (A := A) (α := α) S).2 ⟨N, v, hv⟩

end PartialType

end Theory

end Language

end FirstOrder
