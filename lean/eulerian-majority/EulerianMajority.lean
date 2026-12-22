import Statement
import Verify

/-!
Connect the independently stated question to the stronger campaign theorem.
Each star can be permuted to put the tested edge first. The two remaining
lists then count exactly the other edges at the two endpoints.
-/
namespace EulerianMajority

theorem conjecture5 : Conjecture5 := by
  intro V inst vertices adj nod full loop sym connected even
  have conn : ∀ x y, Splitting.Reach adj x y := by
    intro x y
    induction connected x y with
    | refl => exact .refl
    | step _ edge ih => exact .step ih edge
  obtain ⟨color, _, _, symmetric, bound, _⟩ :=
    Splitting.adjacency_equity vertices adj nod full loop sym conn even
  refine ⟨color, symmetric, ?_⟩
  intro x y xy i
  have left := List.perm_cons_erase (List.mem_filter.mpr ⟨full y, xy⟩)
  have right := List.perm_cons_erase
    (List.mem_filter.mpr ⟨full x, (sym y x).trans xy⟩)
  have h := bound x y xy i
  unfold Splitting.hits Splitting.valency at h
  rw [(left.map (color x)).count_eq i, (right.map (color y)).count_eq i,
      left.length_eq, right.length_eq] at h
  simp only [List.map_cons, List.count_cons, beq_iff_eq, List.length_cons,
    symmetric y x] at h
  simp only [otherColors, List.count_append, List.length_append, List.length_map]
  omega

#print axioms conjecture5
end EulerianMajority
