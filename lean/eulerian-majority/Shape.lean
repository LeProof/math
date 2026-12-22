import Iteration

namespace Splitting
variable {V : Type} {v a b c x y z : V} {L M E F P : Edges V}

def spokes (v a b c : V) : Edges V := [(v,a),(v,b),(v,c)]
def links (v a b c : V) : Edges V := [(v,a),(a,b),(a,c),(b,c),(b,c)]

/-- The free (v,a) slot is disjoint from the protected (v,a) slot. -/
def Eight (G : Edges V) (v a b c : V) : Prop :=
  [v,a,b,c].Nodup ∧ ∃ E, G.Perm (spokes v a b c ++ E) ∧ Pack (links v a b c) E

theorem View.insert (h : View L (E ++ F)) (j : Joins (x,y) a b) :
    View ((x,y)::L) (E ++ (a,b)::F) := by
  have r : View ((x,y)::L) ((a,b)::L) := by
    rcases j with he|he
    · rw [he]; exact .perm .rfl
    · rw [he]; exact .rev
  exact (r.trans (h.cons _)).trans (.perm List.perm_middle.symm)

def tri (a b c : V) (i j k : Nat) : Edges V :=
  List.replicate i (a,b) ++ (List.replicate j (a,c) ++ List.replicate k (b,c))

theorem triangle_view (o : Opened L)
    (supp : ∀ x, Touch x L → x ∈ [a,b,c]) :
    ∃ i j k, View L (tri a b c i j k) := by
  induction L with
  | nil => exact ⟨0,0,0,.perm .rfl⟩
  | cons e l ih =>
    obtain ⟨x,y⟩ := e
    obtain ⟨n,ol⟩ := opened_cons.mp o
    obtain ⟨i,j,k,h⟩ := ih ol (fun u t => supp u (by simp [t]))
    have mx := supp x (by simp)
    have my := supp y (by simp)
    have cases3 : Joins (x,y) a b ∨ Joins (x,y) a c ∨ Joins (x,y) b c := by
      simp [Joins] at mx my ⊢
      grind
    unfold tri at h
    rcases cases3 with e|e|e
    · refine ⟨i+1,j,k,?_⟩
      rw [tri,List.replicate_succ,List.cons_append]
      exact View.insert (E := []) h e
    · refine ⟨i,j+1,k,?_⟩
      rw [tri,List.replicate_succ,List.cons_append]
      exact View.insert h e
    · refine ⟨i,j,k+1,?_⟩
      rw [tri,List.replicate_succ,← List.append_assoc]
      rw [← List.append_assoc] at h
      exact View.insert h e

variable [DecidableEq V]

theorem view_deg (h : View L M) (x : V) : deg x L = deg x M := h.cuts _
theorem deg_cons : deg z ((a,b)::L) = cross (point z) a b + deg z L := rfl
theorem deg_rep (i : Nat) : deg z (List.replicate i (a,b)) = i * cross (point z) a b := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [List.replicate_succ,deg_cons,ih,Nat.succ_mul,Nat.add_comm]

theorem touch_pos (o : Opened L) (t : Touch z L) : 0 < deg z L := by
  by_cases h : deg z L = 0
  · obtain ⟨e,he,hx⟩ := t
    have := away_zero o h e he
    grind
  · omega

theorem triangle_shape (n : [a,b,c].Nodup) (o : Opened L)
    (da : deg a L = 2) (db : deg b L = 3) (dc : deg c L = 3)
    (out : ∀ x, x ∉ [a,b,c] → deg x L = 0) :
    View L [(a,b),(a,c),(b,c),(b,c)] := by
  obtain ⟨i,j,k,h⟩ := triangle_view (a := a) (b := b) (c := c) o (by
    intro x t
    have := touch_pos o t
    exact Classical.byContradiction (fun m => by have := out x m; omega))
  rw [view_deg h] at da db dc
  simp at n
  obtain ⟨⟨ab,ac⟩,bc⟩ := n
  simp [tri,deg_rep,point,cross,ab,ac,bc,Ne.symm ab,Ne.symm ac,Ne.symm bc] at da db dc
  have hi : i = 1 := by omega
  have hj : j = 1 := by omega
  have hk : k = 2 := by omega
  subst i j k
  exact h

def four (v a b c : V) : Shore V := fun u => decide (u ∈ [v,a,b,c])

theorem finished (n : [v,a,b,c].Nodup) (g : Good (four v a b c) (L ++ spokes v a b c))
    (stop : ∀ z, ¬ Excess (four v a b c) z (L ++ spokes v a b c)) :
    deg v L = 1 ∧ (∀ u ∈ [a,b,c], deg u L = 3) ∧
      (∀ u, u ∉ [v,a,b,c] → deg u L = 0) := by
  have fourdeg (u : V) (hu : u ∈ [v,a,b,c]) :
      deg u (L ++ spokes v a b c) = 4 := by
    have t : four v a b c u = true := by simp [four,hu]
    have lo : 4 ≤ deg u (L ++ spokes v a b c) := by
      by_cases e : u = v
      · exact g.min t (y := a) (by simp [four]) (by simp at n; grind)
      · exact g.min t (y := v) (by simp [four]) e
    have hi : ¬ 4 < deg u (L ++ spokes v a b c) :=
      fun z => stop u (.inl ⟨t,z⟩)
    omega
  have dv := fourdeg v (by simp)
  have da := fourdeg a (by simp)
  have db := fourdeg b (by simp)
  have dc := fourdeg c (by simp)
  simp at n
  obtain ⟨⟨va,vb,vc⟩,⟨ab,ac⟩,bc⟩ := n
  simp [spokes,deg_cons,point,cross,va,vb,vc,ab,ac,bc,
    Ne.symm va,Ne.symm vb,Ne.symm vc,Ne.symm ab,Ne.symm ac,Ne.symm bc] at dv da db dc
  refine ⟨by omega,?_,?_⟩
  · intro u hu
    simp at hu
    rcases hu with rfl|rfl|rfl <;> omega
  · intro u hu
    have t : four v a b c u = false := by simp [four,hu]
    have hi : ¬ 0 < deg u (L ++ spokes v a b c) :=
      fun z => stop u (.inr ⟨t,z⟩)
    rw [deg_app] at hi
    omega

omit [DecidableEq V] in
theorem front_three (h : x ∈ [a,b,c]) : ∃ y z, [a,b,c].Perm [x,y,z] := by
  simp at h
  rcases h with rfl|rfl|rfl
  · exact ⟨_,_,.rfl⟩
  · exact ⟨_,_,.swap _ _ _⟩
  · exact ⟨a,b,List.perm_middle (l₁ := [a,b]) (l₂ := [])⟩

theorem shape (n : [v,a,b,c].Nodup) (o : Opened L)
    (g : Good (four v a b c) (L ++ spokes v a b c))
    (stop : ∀ z, ¬ Excess (four v a b c) z (L ++ spokes v a b c)) :
    ∃ x y z, [a,b,c].Perm [x,y,z] ∧ View L (links v x y z) := by
  obtain ⟨dv,d,out⟩ := finished n g stop
  obtain ⟨W,F,k,h⟩ := gather v L
  obtain ⟨x,rfl⟩ := List.length_eq_one_iff.mp ((gather_deg o k h).symm.trans dv)
  change View L ((v,x)::F) at h
  obtain ⟨vx,of'⟩ := opened_cons.mp (h.op o)
  have t := touch_pos (z := x) (h.op o) (by simp)
  rw [← view_deg h] at t
  have hx : x ∈ [a,b,c] := by
    apply Classical.byContradiction
    intro m
    have := out x (by rw [List.mem_cons]; exact fun r => r.elim (Ne.symm vx) m)
    omega
  obtain ⟨y,z,p⟩ := front_three hx
  have n' := (p.cons v).nodup_iff.mp n
  have nt := (List.nodup_cons.mp n').2
  have dx := d x (p.mem_iff.mpr (by simp))
  have dy := d y (p.mem_iff.mpr (by simp))
  have dz := d z (p.mem_iff.mpr (by simp))
  rw [view_deg h,deg_cons] at dx dy dz
  simp at n'
  obtain ⟨⟨_,vy,vz⟩,⟨xy,xz⟩,_⟩ := n'
  simp [cross,point,vx,vy,vz,xy,xz] at dx dy dz
  refine ⟨x,y,z,p,h.trans ((triangle_shape nt of' (by omega) (by omega) (by omega) ?_).cons _)⟩
  intro u m
  by_cases e : u = v
  · rw [e,deg_away k]
  have dout := out u (fun l => (List.mem_cons.mp l).elim e (fun r => m (p.mem_iff.mp r)))
  rw [view_deg h,deg_cons] at dout
  omega

theorem keepThree (n : [v,a,b,c].Nodup) (o : Opened L)
    (g : Good (four v a b c) (L ++ spokes v a b c)) (dv : deg v L = 1)
    (st : Stock L E) (conn : Connected (spokes v a b c ++ E)) :
    ∃ x y z, [a,b,c].Perm [x,y,z] ∧ Eight (spokes v a b c ++ E) v x y z := by
  have op : Opened (spokes v a b c) := by
    simp [spokes,Opened] at n ⊢
    grind
  have ready : ∀ z, Excess (four v a b c) z (L ++ spokes v a b c) →
      Allowed (four v a b c) z (spokes v a b c) := by
    intro z h
    simp at n
    obtain ⟨⟨va,vb,vc⟩,⟨ab,ac⟩,bc⟩ := n
    by_cases e : z = v
    · subst z
      simp [Excess,four,spokes,deg_cons,point,cross,Ne.symm va,Ne.symm vb,Ne.symm vc,dv] at h
    by_cases m : z ∈ [a,b,c]
    · simp at m
      rcases m with rfl|rfl|rfl <;>
        simp [Allowed,four,spokes,deg_cons,point,cross,va,vb,vc,ab,ac,bc,
          Ne.symm ab,Ne.symm ac,Ne.symm bc]
    · have k : Away z (spokes v a b c) := by
        simp [Away,spokes] at m ⊢
        grind
      simp [Allowed,deg_away k]
  obtain ⟨M,om,gm,sm,stop⟩ := exhaust o op g st ready
  obtain ⟨x,y,z,p,h⟩ := shape n om gm stop
  have pp : (spokes v a b c).Perm (spokes v x y z) := star_perm v p
  refine ⟨x,y,z,p,(p.cons _).nodup_iff.mp n,E,pp.append_right _,?_⟩
  apply recover (z := v) (h.op om) _ _ (stock_map (fun _ => h.carry) sm)
    (conn_perm (pp.append_right _) conn)
  · intro u t
    simp [spokes,links] at t ⊢
    grind
  · simp [links]

#print axioms shape
#print axioms keepThree
end Splitting
