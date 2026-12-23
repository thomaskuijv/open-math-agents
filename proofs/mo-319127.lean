import OMAStatements.S_mo_319127
-- Problem: Does Counter-Reflection add strength to Reflective Set Theory?
-- Upstream: formal-conjectures statements/mo-319127.lean:0 (declaration OMA.S_mo_319127.main)
-- Credit: @thomaskuijv

/-
Proof idea. The Reflection scheme is the Tarski-Vaught condition for the members of V.
By induction on an `L0`-formula psi we show that, in every model of the scheme and for all
values of the bound variables that lie in V, the relativization psi^V holds exactly when psi
holds. The only nontrivial case is the universal quantifier: if psi^V = forall y in V, chi^V
holds but chi fails at some y, then Reflection applied to the formula not chi gives such a
y inside V, which contradicts the induction hypothesis. For a sentence phi this gives
phi^V -> phi, which is the Counter-Reflection instance.
-/

open FirstOrder FirstOrder.Language OMA.S_mo_319127

namespace OMA.P_mo_319127

variable {M : Type*} [LV.Structure M]

/-- Semantic membership in `V`. -/
def InV (a : M) : Prop :=
  Structure.RelMap (L := LV) MemSymbol.mem ![a, constantMap (L := LV) (M := M) VSymbol.V]

lemma realize_varInV {n : ℕ} (i : Fin n) (v : Empty → M) (xs : Fin n → M) :
    (varInV i).Realize v xs ↔ InV (xs i) := by
  simp [varInV, inV, InV]

/-- What a single Reflection instance says in a model of the scheme. -/
lemma reflection_sem (hM : M ⊨ reflectionScheme) {n : ℕ}
    (φ : L0.BoundedFormula Empty (n + 1)) (xs : Fin n → M) (hxs : ∀ i, InV (xs i)) (y : M)
    (hy : (incl.onBoundedFormula φ).Realize default (Fin.snoc xs y)) :
    ∃ z, InV z ∧ (incl.onBoundedFormula φ).Realize default (Fin.snoc xs z) := by
  have h : M ⊨ reflectionAxiom φ := hM.realize_of_mem _ ⟨n, φ, rfl⟩
  unfold reflectionAxiom Sentence.Realize at h
  rw [BoundedFormula.realize_alls] at h
  have h2 := h xs
  simp only [BoundedFormula.realize_imp, BoundedFormula.realize_iInf, BoundedFormula.realize_ex,
    BoundedFormula.realize_inf, realize_varInV, Fin.snoc_last] at h2
  exact h2 hxs ⟨y, hy⟩

lemma snoc_inV {n : ℕ} (xs : Fin n → M) (hxs : ∀ i, InV (xs i)) (z : M) (hz : InV z) :
    ∀ i, InV (Fin.snoc (α := fun _ => M) xs z i) := by
  intro i
  refine Fin.lastCases ?_ ?_ i
  · simpa using hz
  · intro j
    simpa using hxs j

/-- In a model of the Reflection scheme, relativization to `V` does not change the truth value
of a formula whose bound variables take values in `V`. -/
lemma relativize_iff (hM : M ⊨ reflectionScheme) {n : ℕ} (φ : L0.BoundedFormula Empty n) :
    ∀ xs : Fin n → M, (∀ i, InV (xs i)) →
      ((relativize φ).Realize default xs ↔ (incl.onBoundedFormula φ).Realize default xs) := by
  induction φ with
  | falsum => intro xs _; exact Iff.rfl
  | equal t₁ t₂ => intro xs _; exact Iff.rfl
  | rel R ts => intro xs _; exact Iff.rfl
  | imp φ ψ ih1 ih2 =>
    intro xs hxs
    simp only [relativize, LHom.onBoundedFormula, BoundedFormula.realize_imp]
    rw [ih1 xs hxs, ih2 xs hxs]
  | all φ ih =>
    intro xs hxs
    simp only [relativize, LHom.onBoundedFormula, BoundedFormula.realize_all,
      BoundedFormula.realize_imp, realize_varInV, Fin.snoc_last]
    constructor
    · intro h y
      by_contra hy
      obtain ⟨z, hz, hz'⟩ := reflection_sem hM φ.not xs hxs y hy
      have hz'' : ¬ (incl.onBoundedFormula φ).Realize default (Fin.snoc xs z) := hz'
      exact hz'' ((ih (Fin.snoc xs z) (snoc_inV xs hxs z hz)).1 (h z hz))
    · intro h y hy
      exact (ih (Fin.snoc xs y) (snoc_inV xs hxs y hy)).2 (h y)

end OMA.P_mo_319127

open OMA.P_mo_319127 in
theorem OMA.solution : type_of% @OMA.S_mo_319127.main := by
  intro φ
  rw [Theory.models_sentence_iff]
  intro M
  unfold counterReflectionAxiom
  rw [Sentence.realize_imp]
  intro h
  exact (relativize_iff M.is_model φ default (fun i => Fin.elim0 i)).1 h
