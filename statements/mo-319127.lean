import Mathlib

/-!
# Does Counter-Reflection add strength to Reflective Set Theory?

Source: https://mathoverflow.net/questions/319127
Credit: @thomaskuijv

The question introduces Reflective Set Theory RfST, a one-sorted first-order theory whose
primitives are equality, membership and one constant symbol V for the class of all sets.
Besides identity theory its axioms are Extensionality, Class Comprehension,
Super-Transitivity, Reflection, Counter-Reflection, Foundation and Choice. The two schemes
that matter here are:

* Reflection: for every formula phi(y, x_1, ..., x_n) that does not use V and in which only
  y, x_1, ..., x_n occur free, the sentence
  forall x_1, ..., x_n in V, ((exists y, phi) -> exists y in V, phi);
* Counter-Reflection: for every sentence phi that does not use V, the sentence
  phi^V -> phi, where phi^V is obtained by bounding every quantifier of phi by V.

The post also asks how far RfST is from Muller's requirements for a foundational theory and
from Friedman's criteria for new axioms; those parts are not mathematical statements and are
not formalized. Its mathematical question is the remark just before the words Hence the
question: whether the Counter-Reflection principle is too strong, the asker tending to think
that Counter-Reflection does not add strength. We state that this is so in the strongest
sense: every instance of Counter-Reflection is a consequence of the Reflection scheme alone.
(Reflection is the Tarski-Vaught condition, so the members of V form an elementary
substructure of the universe for formulas not using V.) By the completeness theorem every
Counter-Reflection instance is then provable from Reflection, hence from the other axioms of
RfST, so RfST and RfST without Counter-Reflection have the same theorems. How strong RfST
without Counter-Reflection is (for instance compared with ZFC, the asker's concern about
super-abundancy) is a different question and is not addressed here.

Conventions:
* We use Mathlib's first-order logic `FirstOrder.Language`, in which equality is built in.
  `L0` is the language with a single binary relation symbol (membership) and no function
  symbols; its formulas are exactly the formulas that do not use V. `LV` adds one constant
  symbol `VSymbol.V` for V, and `incl` is the inclusion of `L0` into `LV`. The membership
  symbol `MemSymbol.mem` applied to the terms `(a, b)` is read as a ∈ b.
* A formula phi(y, x_1, ..., x_n) is an `L0.BoundedFormula Empty (n + 1)`: it has no free
  variables in the sense of Mathlib, and its bound variables `0, ..., n - 1` stand for
  x_1, ..., x_n while variable `n` stands for y (every formula whose free variables are among
  y, x_1, ..., x_n can be written so). `reflectionAxiom phi` is the sentence
  forall x_1 ... x_n, (x_1 in V and ... and x_n in V) ->
  ((exists y, phi) -> exists y, (y in V and phi)),
  where the conjunction is Mathlib's finite conjunction `BoundedFormula.iInf` (true if n = 0).
* `relativize phi` is phi^V: each universal quantifier forall y, psi becomes
  forall y, (y in V -> psi). Mathlib defines exists as not forall not, so exists y, psi
  becomes, up to logical equivalence, exists y, (y in V and psi); thus every quantifier is
  bounded by V.
* `T ⊨ᵇ sigma` is Mathlib's semantic consequence relation (sigma holds in every nonempty
  model of T); by the completeness theorem it agrees with provability from T. The claim is
  made for the Reflection scheme alone, which is stronger than the same claim for all the
  axioms of RfST other than Counter-Reflection.
* The claim is neither vacuous nor trivial. The Reflection scheme has models (for example
  any nonempty structure in which every element belongs to V). Counter-Reflection is not
  logically valid: in the structure with two elements V and b whose only membership is
  V in V, the instance for phi = forall x, x in x fails, since phi^V holds and phi does not.
-/

namespace OMA.S_mo_319127

open FirstOrder FirstOrder.Language

/-- The relation symbols: a single binary symbol for membership. -/
inductive MemSymbol : ℕ → Type
  | mem : MemSymbol 2

/-- The function symbols of the language of RfST: a single constant symbol for `V`. -/
inductive VSymbol : ℕ → Type
  | V : VSymbol 0

/-- The language of pure set theory (formulas that do not use `V`): membership only. -/
abbrev L0 : Language := ⟨fun _ => Empty, MemSymbol⟩

/-- The language of RfST: membership and the constant symbol `V`. -/
abbrev LV : Language := ⟨VSymbol, MemSymbol⟩

/-- The inclusion of the language `L0` into `LV`. -/
def incl : L0 →ᴸ LV where
  onFunction := fun _ f => Empty.elim f
  onRelation := fun _ R => R

/-- The formula `t ∈ V` of `LV`. -/
def inV {n : ℕ} (t : LV.Term (Empty ⊕ Fin n)) : LV.BoundedFormula Empty n :=
  Relations.boundedFormula₂ (L := LV) MemSymbol.mem t (Constants.term (L := LV) VSymbol.V)

/-- The formula saying that the bound variable number `i` lies in `V`. -/
def varInV {n : ℕ} (i : Fin n) : LV.BoundedFormula Empty n :=
  inV (Term.var (Sum.inr i))

/-- The relativization `φ^V` of an `L0`-formula: every quantifier is bounded by `V`. -/
def relativize : ∀ {n : ℕ}, L0.BoundedFormula Empty n → LV.BoundedFormula Empty n
  | _, .falsum => .falsum
  | _, .equal t₁ t₂ => .equal (incl.onTerm t₁) (incl.onTerm t₂)
  | _, .rel R ts => .rel (incl.onRelation R) (fun i => incl.onTerm (ts i))
  | _, .imp φ ψ => .imp (relativize φ) (relativize ψ)
  | n, .all φ => .all ((varInV (Fin.last n)).imp (relativize φ))

/-- The Reflection instance for the `L0`-formula `φ(x_1, ..., x_n, y)`, where the bound
variables `0, ..., n - 1` of `φ` are the parameters and the bound variable `n` is `y`. -/
noncomputable def reflectionAxiom {n : ℕ} (φ : L0.BoundedFormula Empty (n + 1)) :
    LV.Sentence :=
  ((BoundedFormula.iInf fun i : Fin n => varInV i).imp
    ((incl.onBoundedFormula φ).ex.imp
      ((varInV (Fin.last n) ⊓ incl.onBoundedFormula φ).ex))).alls

/-- The Reflection scheme: all instances of Reflection. -/
def reflectionScheme : LV.Theory :=
  {σ | ∃ (n : ℕ) (φ : L0.BoundedFormula Empty (n + 1)), σ = reflectionAxiom φ}

/-- The Counter-Reflection instance for an `L0`-sentence `φ`, namely `φ^V → φ`. -/
def counterReflectionAxiom (φ : L0.Sentence) : LV.Sentence :=
  (relativize φ).imp (incl.onSentence φ)

theorem main : ∀ φ : L0.Sentence, reflectionScheme ⊨ᵇ counterReflectionAxiom φ := by
  sorry

end OMA.S_mo_319127
