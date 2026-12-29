import Geometry

/-!
# Geometry of Distinguishability

Two experiments can agree on every reported count while requiring different
decisions. Part I proves a concrete failure of reconstruction. Part II defines
a question for contributors. Nothing below postulates an answer to Part II.

For more entry points, see `docs/THEOREMS.md`. The archived computations
about seven vertices are separate from the proofs imported by this file.
-/

namespace Distinguishability

/-! ## I. Can the histogram decide whether a single optimal order exists?

Use subsets of {0,...,10} encoded by eleven bits. The argument of a score
function is a subset mask. A chain contains one maximizer at each size,
with the sets nested. See `Geometry/DiamondResult.lean`.
-/
open Diamonds

abbrev Histogram := ℕ → ℕ → ℕ

def histogram (score : ℕ → ℕ) : Histogram :=
  fun size edges => (joint score size edges).card

def HasOrder (score : ℕ → ℕ) : Prop :=
  ∃ path, chain score path

/-- No rule using just the size-by-edge histogram works on both examples.
The statement allows even a noncomputable rule. -/
theorem noHistogramRule (rule : Histogram → Prop) :
    ¬ ((rule (histogram good) ↔ HasOrder good) ∧
       (rule (histogram bad) ↔ HasOrder bad)) := by
  obtain ⟨same, yes, no⟩ := Diamonds.separation
  have eq : histogram good = histogram bad := funext fun k => funext (same k)
  intro h
  have accept := h.1.mpr yes
  rw [eq] at accept
  exact no (h.2.mp accept)

-- Other proved results, with their original hypotheses visible in the editor.
#check Twenty.result
#check Timing.Table.extremal
#check SumDial.firstThreshold
#check Coedit.realization

/-! ## II. Are four nested pairs enough?

This is a statement to investigate. It is deliberately a definition of a
proposition. Proving either the proposition or its negation would answer
the question. The graph here has SEVEN vertices and may vary across trials.
-/
namespace Seven

abbrev Vertex := Fin 7
abbrev Graph := Vertex → Vertex → Bool
abbrev Query := Finset Vertex × Finset Vertex
abbrev Design (r : ℕ) := Fin r → Query × Query

def Simple (g : Graph) : Prop :=
  (∀ i, g i i = false) ∧ ∀ i j, g i j = g j i

/-- Each edge internal to the intersection contributes twice. -/
def score (g : Graph) (q : Query) : ℕ :=
  q.1.sum fun i => q.2.sum fun j => (g i j).toNat

def nested (q : Query) : Prop := q.1 ⊆ q.2 ∨ q.2 ⊆ q.1

/-- Ticket multiplicity in a finite population of labeled graphs. -/
noncomputable def mass (tickets : List Graph) (g : Graph) : ℕ := by
  classical
  exact (tickets.filter fun h => decide (h = g)).length

/-- Exchangeability requires every relabeling to have the same mass. -/
def Population (tickets : List Graph) : Prop :=
  (∀ g ∈ tickets, Simple g) ∧
  ∀ (g : Graph) (σ : Equiv.Perm Vertex),
    mass tickets g = mass tickets (fun i j => g (σ i) (σ j))

/-- Both answers on a ticket are taken from the same labeled graph. -/
def count (tickets : List Graph) (pair : Query × Query) (a b : ℕ) : ℕ :=
  (tickets.filter fun g => score g pair.1 == a && score g pair.2 == b).length

/-- The experiment supplies a separate joint distribution for each fixed pair.
Equal-size ticket lists encode rational weights with a common denominator. -/
def Recovers {r : ℕ} (plan : Design r) : Prop :=
  ∀ A B : List Graph, Population A → Population B → A.length = B.length →
    (∀ i a b, count A (plan i) a b = count B (plan i) a b) →
    ∀ g, mass A g = mass B g

def NestedFour : Prop :=
  ∃ plan : Design 4,
    (∀ i, nested (plan i).1 ∧ nested (plan i).2) ∧ Recovers plan

end Seven
end Distinguishability
