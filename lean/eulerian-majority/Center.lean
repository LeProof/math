import Shape

namespace Splitting

variable {V : Type} {v a b c d : V} {L F G E : Edges V}
  {W B : List V} {T : Shore V}

def exits (T : Shore V) (W : List V) := (W.filter (fun x => !T x)).length

theorem exits_perm (T : Shore V) (p : W.Perm B) : exits T W = exits T B :=
  (p.filter _).length_eq

theorem exits_cons (x : V) :
    exits T (x::W) = (if T x then 0 else 1) + exits T W := by
  cases h : T x <;> simp [exits,h,Nat.add_comm]

theorem three_inside (h : W.length = 4) (k : exits T W ≤ 1) :
    ∃ a b c d, W.Perm [a,b,c,d] ∧ T a = true ∧ T b = true ∧ T c = true := by
  match W with
  | a::b::c::d::[] =>
    simp only [exits_cons] at k
    by_cases hd : T d = true
    · by_cases ha : T a = true
      · by_cases hb : T b = true
        · exact ⟨a,b,d,c,.cons _ (.cons _ (.swap _ _ _)),ha,hb,hd⟩
        · refine ⟨a,c,d,b,.cons _ (List.perm_middle (l₁ := [c,d]) (l₂ := [])).symm,
            ha,?_,hd⟩
          grind
      · refine ⟨b,c,d,a,(List.perm_middle (l₁ := [b,c,d]) (l₂ := [])).symm,?_,?_,hd⟩ <;>
          grind
    · refine ⟨a,b,c,d,.rfl,?_,?_,?_⟩ <;>
        grind
  | [] | [_] | [_,_] | [_,_,_] | _::_::_::_::_::_ => simp at h

theorem Eight.perm (e : Eight E v a b c) (h : G.Perm E) : Eight G v a b c := by
  obtain ⟨n,f,p,w⟩ := e
  exact ⟨n,f,h.trans p,w⟩

variable [DecidableEq V]

theorem enter (nod : [v,a,b,c,d].Nodup) (tv : T v = true)
    (ta : T a = true) (tb : T b = true) (tc : T c = true)
    (o : Opened F) (k : Away v F) (s : Stock F E)
    (g : Good T (star v [a,b,c,d] ++ F))
    (conn : Connected (star v [a,b,c,d] ++ E)) :
    ∃ x y z, Eight (star v [a,b,c,d] ++ E) v x y z := by
  have nd : [v,a,b,c].Nodup := by simp at nod ⊢; grind
  have vd : v ≠ d := by simp at nod; grind
  let P := spokes v a b c
  have h : Good (four v a b c) (P ++ ((v,d)::F)) := by
    apply g.shrink
    intro u hu
    simp [four] at hu
    rcases hu with rfl | rfl | rfl | rfl <;> assumption
  have gp := h.eq (fun S => cut_perm S List.perm_append_comm)
  have dp : deg v ((v,d)::F) = 1 := by
    rw [deg_cons,deg_away k]
    simp [cross,point,Ne.symm vd]
  obtain ⟨x,y,z,_,e⟩ := keepThree nd (opened_cons.mpr ⟨vd,o⟩) gp dp
    (stock_head s) conn
  exact ⟨x,y,z,e⟩

/-- While splitting at v, keep surviving original star edges separate
from the free walks in the remainder. -/
theorem center {W : List V} {F E : Edges V}
    (n : (v::W).Nodup) (tv : T v = true) (few : exits T W ≤ 1)
    (o : Opened F) (k : Away v F) (s : Stock F E)
    (g : Good T (star v W ++ F)) (conn : Connected (star v W ++ E))
    (lo : 4 ≤ W.length) : ∃ a b c, Eight (star v W ++ E) v a b c := by
  by_cases endAt : W.length = 4
  · obtain ⟨a,b,c,d,p,ta,tb,tc⟩ := three_inside endAt few
    have r := star_perm v p
    obtain ⟨x,y,z,e⟩ := enter ((p.cons v).nodup_iff.mp n) tv ta tb tc o k s
      (g.eq (fun S => cut_perm S (r.append_right F))) (conn_perm (r.append_right _) conn)
    exact ⟨x,y,z,e.perm (r.append_right _)⟩
  have nv := (List.nodup_cons.mp n).1
  have big : Excess T v ((star v W ++ F) ++ []) :=
    .inl ⟨tv,by rw [List.append_nil,deg_app,deg_star nv]; omega⟩
  obtain ⟨x,y,D,p,h⟩ := choose_pair k
    (opened_app.mpr ⟨opened_star.mpr nv,o⟩) (by simp [Opened])
    (by simpa using g) big (by simp [Allowed])
  have nd := (p.cons v).nodup_iff.mp n
  have nd' : (v::D).Nodup := by simp at nd ⊢; grind
  have xy : x ≠ y := by simp at nd; grind
  have xv : x ≠ v := by simp at nd; grind
  have yv : y ≠ v := by simp at nd; grind
  have ex : exits T D ≤ 1 := by
    rw [exits_perm T p,exits_cons,exits_cons] at few
    omega
  have ll : W.length = D.length + 2 := by simpa using p.length_eq
  have ev : W.length % 2 = 0 := by
    have r : deg v (star v W ++ F) % 2 = 0 := g.even _
    rwa [deg_app,deg_star nv,deg_away k,Nat.add_zero] at r
  have k' : Away v ((x,y)::F) := by
    intro e he
    rcases List.mem_cons.mp he with rfl|he
    · exact ⟨xv,yv⟩
    · exact k e he
  have s' : Stock ((x,y)::F) ((v,x)::(v,y)::E) :=
    stock_map (fun _ => pack_join) (stock_head (stock_head s))
  have eq : ∀ S, cut S (star v W ++ F) =
      cut S ((((v,x)::(v,y)::(star v D ++ F))) ++ []) := by
    intro S
    rw [List.append_nil]
    exact cut_perm S ((star_perm v p).append_right F)
  have gn := (fuse_good (g.eq eq) (fun S hs => by
    rw [← eq]; simpa using h S hs)).1
  rw [List.append_nil,fuse,if_neg xy] at gn
  have g' : Good T (star v D ++ (x,y)::F) :=
    gn.eq (fun S => cut_perm S List.perm_middle.symm)
  have r : (star v W ++ E).Perm (star v D ++ (v,x)::(v,y)::E) := by
    apply ((star_perm v p).append_right E).trans
    exact (List.perm_middle.symm.cons _).trans List.perm_middle.symm
  obtain ⟨a,b,c,e⟩ := center nd' tv ex (opened_cons.mpr ⟨xy,o⟩) k' s' g'
    (conn_perm r conn) (by omega)
  exact ⟨a,b,c,e.perm r⟩
termination_by W.length

#print axioms center
end Splitting
