import Std

/-!
Local counting lemmas for the written proof. Lists record actual colors, with
one entry per incidence. The bridge below derives the neighborhood partition
from incidence predicates and a decomposition of each endpoint's incidences.
The choice of trails and their incidence groups is in theorem-progress.md.
-/
namespace Incidence

abbrev C := Fin 3
abbrev Colors := List C

def Half (s : Colors) : Prop := ∀ i : C, 2 * s.count i ≤ s.length

theorem halfPerm {s t : Colors} (p : s.Perm t) : Half s ↔ Half t := by
  unfold Half
  simp only [p.count_eq, p.length_eq]

theorem halfAppend {s t : Colors} (a : Half s) (b : Half t) : Half (s ++ t) := by
  intro i
  rw [List.count_append, List.length_append]
  have := a i
  have := b i
  omega

theorem halfFlatten {gs : List Colors} (ok : ∀ s ∈ gs, Half s) :
    Half gs.flatten := by
  induction gs with
  | nil => intro i; simp
  | cons g gs ih =>
    rw [List.flatten_cons]
    exact halfAppend (ok g (by simp)) (ih (fun s h => ok s (by simp [h])))

/-- What remains from the group at one endpoint after the edge is removed.
Only the indicated color can exceed half, by at most 1/2. -/
def Side (s : Colors) (k : C) : Prop :=
  ∀ i : C, 2 * s.count i + 1 ≤ s.length + if i = k then 2 else 0

theorem mate (k : C) : Side [k] k := by
  intro i
  by_cases h : i = k
  · subst i; simp
  · simp [h, Ne.symm h]

/-- The full block is listed with the edge under test first. -/
theorem block (e k : C) (s : Colors) (len : (e :: s).length = 4)
    (counts : ∀ i : C, (e :: s).count i ≤ if i = k then 2 else 1) :
    Side s k := by
  intro i
  specialize counts i
  rw [List.count_cons] at counts
  rw [List.length_cons] at len
  by_cases h : i = k <;> simp only [h, if_true, if_false] at * <;> omega

/-- Covers two mates, a mate and a trimmed block, or two trimmed blocks.
All groups other than the two containing the tested edge keep their full sizes. -/
theorem distinct {others left right : Colors} {unused : List Colors} {a b : C}
    (partition : others.Perm (left ++ right ++ unused.flatten))
    (ok : ∀ s ∈ unused, Half s)
    (hl : Side left a) (hr : Side right b) (hne : a ≠ b) :
    Half others := by
  apply (halfPerm partition).mpr
  apply halfAppend _ (halfFlatten ok)
  intro i
  rw [List.count_append, List.length_append]
  specialize hl i
  specialize hr i
  by_cases ha : i = a
  · have hb : i ≠ b := by rw [ha]; exact hne
    rw [if_pos ha] at hl
    rw [if_neg hb] at hr
    omega
  · rw [if_neg ha] at hl
    split at hr <;> omega

private theorem pairSum (ps : List Colors) (k : C)
    (ok : ∀ p ∈ ps, p.length = 2 ∧ Half p) :
    ps.flatten.length = 2 * ps.length ∧ Half ps.flatten ∧
      (ps.flatten.count k < ps.length ↔ ∃ p ∈ ps, k ∉ p) := by
  induction ps with
  | nil => simp [Half]
  | cons p ps ih =>
    obtain ⟨len, hp⟩ := ok p (by simp)
    obtain ⟨len', rest, iff'⟩ := ih (fun q hq => ok q (by simp [hq]))
    rw [List.flatten_cons, List.length_append, List.length_cons]
    refine ⟨by omega, halfAppend hp rest, ?_⟩
    rw [List.count_append]
    have one := hp k
    have bound := rest k
    simp only [List.mem_cons, or_and_right, exists_or, exists_eq_left, ← iff']
    by_cases h : k ∈ p
    · have pos := List.count_pos_iff.mpr h
      simp only [h, not_true_eq_false, false_or]
      omega
    · have zero := List.count_eq_zero.mpr h
      simp only [h, not_false_eq_true, true_or, iff_true]
      omega

/-- The exceptional case of equal mate colors. A remaining pair omitting
that color is both necessary and sufficient. -/
theorem equal {others : Colors} {ps : List Colors} {k : C}
    (partition : others.Perm (k :: k :: ps.flatten))
    (ok : ∀ p ∈ ps, p.length = 2 ∧ Half p) :
    Half others ↔ ∃ p ∈ ps, k ∉ p := by
  rw [halfPerm partition]
  obtain ⟨len, bound, iff'⟩ := pairSum ps k ok
  rw [← iff']
  constructor
  · intro h
    specialize h k
    rw [List.count_cons_self, List.count_cons_self, List.length_cons,
      List.length_cons] at h
    omega
  · intro small i
    rw [List.length_cons, List.length_cons]
    by_cases h : k = i
    · subst i
      rw [List.count_cons_self, List.count_cons_self]
      omega
    · rw [List.count_cons_of_ne h, List.count_cons_of_ne h]
      have := bound i
      omega

/-- Distance d from position t-1, where t=0,1,2,3 refers respectively to
positions -1,0,1,2. The missing-color test gives residues 2,1,0,2.
In the application m%3=1. For j=m-1 the second color j%3 is 0, the color at the wrap. -/
theorem partner (m t d : Nat) (ht : t ≤ 3) (lo : 3 ≤ d) (hi : d+3 ≤ m) :
    let j := t+d-1
    2 ≤ j ∧ j < m ∧
    (((j-1)%3 ≠ 2 ∧ j%3 ≠ 2) ↔ d%3 = (5-t)%3) := by
  dsimp
  omega

section Bridge
variable {E : Type} [DecidableEq E]

/-- Enumerate all OTHER edges at either endpoint, once each. -/
def around (es : List E) (u v : E → Bool) (e : E) :=
  es.filter (fun f => decide (f ≠ e) && (u f || v f))

private theorem multiplicity (es : List E) (p : E → Bool) (f : E) :
    (es.filter p).count f = if p f then es.count f else 0 := by
  split
  · exact List.count_filter ‹_›
  · apply List.count_eq_zero.mpr
    simp [List.mem_filter, *]

/-- u and v are the two incidence predicates. Simplicity at the tested
edge means e is the unique member of their intersection in the edge list. -/
theorem separate (es : List E) (u v : E → Bool) (e : E)
    (unique : es.Nodup) (he : e ∈ es) (hu : u e) (hv : v e)
    (simple : ∀ f ∈ es, u f → v f → f = e) :
    (e :: e :: around es u v e).Perm (es.filter u ++ es.filter v) := by
  rw [List.perm_iff_count]
  intro f
  unfold around
  rw [List.count_append, List.count_cons, List.count_cons, multiplicity,
      multiplicity, multiplicity, unique.count]
  by_cases h : f = e
  · subst f; simp [he, hu, hv]
  by_cases hf : f ∈ es
  · cases h₁ : u f <;> cases h₂ : v f
    · simp [h, Ne.symm h]
    · simp [h, Ne.symm h]
    · simp [h, Ne.symm h]
    · exact False.elim (h (simple f hf h₁ h₂))
  · simp [hf, h, Ne.symm h]

/-- At each endpoint we know separately how its incident colors are grouped.
Derive the permutation premise for the two counting lemmas. -/
theorem partition (es : List E) (u v : E → Bool) (e : E) (c : E → C)
    (unique : es.Nodup) (he : e ∈ es) (hu : u e) (hv : v e)
    (simple : ∀ f ∈ es, u f → v f → f = e)
    (left right : Colors) (gs hs : List Colors)
    (gu : ((es.filter u).map c).Perm (c e :: left ++ gs.flatten))
    (gv : ((es.filter v).map c).Perm (c e :: right ++ hs.flatten)) :
    ((around es u v e).map c).Perm (left ++ right ++ (gs ++ hs).flatten) := by
  have h := (separate es u v e unique he hu hv simple).map c
  rw [List.map_append, List.map_cons, List.map_cons] at h
  apply List.Perm.cons_inv (a := c e)
  apply List.Perm.cons_inv (a := c e)
  apply (h.trans (gu.append gv)).trans
  rw [List.perm_iff_count]
  intro i
  simp only [List.flatten_append, List.count_append, List.count_cons]
  omega

end Bridge

#print axioms separate
#print axioms partition
#print axioms mate
#print axioms block
#print axioms distinct
#print axioms equal
#print axioms partner
end Incidence
