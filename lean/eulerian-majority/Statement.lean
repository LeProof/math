import Std

/-!
The question in isolation. Vertices are enumerated exactly once in `vertices`.
The erased neighbors in `otherColors` remove the tested edge at both ends.
-/
namespace EulerianMajority

inductive Reach {V : Type} (adj : V → V → Bool) (x : V) : V → Prop
  | refl : Reach adj x x
  | step {y z} : Reach adj x y → adj y z = true → Reach adj x z

def otherColors {V : Type} [DecidableEq V] (vertices : List V)
    (adj : V → V → Bool) (color : V → V → Fin 3) (x y : V) : List (Fin 3) :=
  (((vertices.filter (adj x)).erase y).map (color x)) ++
  (((vertices.filter (adj y)).erase x).map (color y))

/-- Conjecture 5 of Antoniuk, Prorok and Salia for finite simple graphs. -/
def Conjecture5 : Prop :=
  ∀ (V : Type) [DecidableEq V] (vertices : List V) (adj : V → V → Bool),
    vertices.Nodup → (∀ x, x ∈ vertices) →
    (∀ x, adj x x = false) → (∀ x y, adj x y = adj y x) →
    (∀ x y, Reach adj x y) →
    (∀ x, (vertices.filter (adj x)).length % 2 = 0) →
    ∃ color : V → V → Fin 3, (∀ x y, color x y = color y x) ∧
      ∀ x y, adj x y = true → ∀ i : Fin 3,
        let others := otherColors vertices adj color x y
        2 * others.count i ≤ others.length

end EulerianMajority
