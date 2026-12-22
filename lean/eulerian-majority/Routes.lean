import Majority

/- Eight fixed ways to join the original labeled pieces.
   This derivation skips triangle and TrailResidues.core. -/
namespace Splitting
open TrailResidues

def direct (x y z a b : R) : Prop :=
    fits [1,x,1+a+z,1+b+y] = true ∨
    fits [1,x,1+b+z,1+a+y] = true ∨
    fits [1,1+y,1+a,x+z+b] = true ∨
    fits [1,1+z,1+b,x+y+a] = true ∨
    fits [y,x+1,1+1+a,z+b] = true ∨
    fits [z,x+1,1+1+b,y+a] = true ∨
    fits [a,b,y+1+1,1+x+z] = true ∨
    [x+1,y,1+1+b,z+a] = ([2,2,2,2] : List R)

local instance (x y z a b : R) : Decidable (direct x y z a b) := by
  unfold direct
  infer_instance

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem direct_all : ∀ x y z a b : R, x+y+z+a+b = 0 ∨ direct x y z a b := by
  decide

variable {V : Type} {G I J K X Y Z D F : Edges V} {v a b c : V}

local macro "byParts" : tactic =>
  `(tactic| (classical
             rw [List.perm_iff_count]
             intro e
             simp only [List.count_append,List.count_reverse]
             omega))

set_option maxHeartbeats 1200000 in
theorem direct_four (p : EightData G v a b c I J K X Y Z D F)
    (m : G.length % 3 ≠ 0) : Four G := by
  have nod := p.nod
  simp at nod
  obtain ⟨⟨va,vb,vc⟩,⟨ab,ac⟩,bc⟩ := nod
  have hi : res I = 1 := by rw [res,p.li]; rfl
  have hj : res J = 1 := by rw [res,p.lj]; rfl
  have hk : res K = 1 := by rw [res,p.lk]; rfl
  rcases direct_all (res X) (res Y) (res Z) (res D) (res F) with eq|ok
  · have h : res G = res (I ++ J ++ K ++ X ++ Y ++ Z ++ D ++ F) := by
      unfold res
      rw [p.part.length_eq]
    have zero : ∀ r : R, (1+1+1)+r = r := by decide
    simp only [res_app,hi,hj,hk,zero,eq] at h
    exact (m (congrArg Fin.val h)).elim
  rcases ok with h|h|h|h|h|h|h|h
  · apply reorder va (p.part.trans (by byParts)) p.i p.x
      ((p.j.append p.d).append p.z.rev) ((p.k.append p.f.rev).append p.y.rev)
    simpa only [res_app,res_rev,hi,hj,hk] using h
  · apply reorder va (p.part.trans (by byParts)) p.i p.x
      ((p.j.append p.f).append p.z.rev) ((p.k.append p.d.rev).append p.y.rev)
    simpa only [res_app,res_rev,hi,hj,hk] using h
  · apply reorder vb (p.part.trans (by byParts)) p.j (p.i.append p.y) (p.k.append p.d.rev)
      ((p.x.append p.z).append p.f.rev)
    simpa only [res_app,res_rev,hi,hj,hk] using h
  · apply reorder vc (p.part.trans (by byParts)) p.k (p.i.append p.z) (p.j.append p.f)
      ((p.x.append p.y).append p.d)
    simpa only [res_app,res_rev,hi,hj,hk] using h
  · apply reorder ab (p.part.trans (by byParts)) p.y (p.x.rev.append p.j)
      ((p.i.rev.append p.k).append p.d.rev) (p.z.append p.f.rev)
    simpa only [res_app,res_rev,hi,hj,hk] using h
  · apply reorder ac (p.part.trans (by byParts)) p.z (p.x.rev.append p.k)
      ((p.i.rev.append p.j).append p.f) (p.y.append p.d)
    simpa only [res_app,res_rev,hi,hj,hk] using h
  · apply reorder bc (p.part.trans (by byParts)) p.d p.f
      ((p.y.rev.append p.i.rev).append p.k) ((p.j.rev.append p.x).append p.z)
    simpa only [res_app,res_rev,hi,hj,hk] using h
  · refine ⟨a,b,_,_,_,_,ab,p.part.trans (by byParts),.inr ⟨p.x.rev.append p.i,p.y,
      (p.j.rev.append p.k).append p.f.rev,p.z.append p.d.rev,?_⟩⟩
    simpa only [res_app,res_rev,hi,hj,hk] using h

theorem direct_few [DecidableEq V] {U : List V} (u : Universe U) (h : Simple G)
    (c : Connected G) (even : ∀ x, deg x G % 2 = 0)
    (many : 4 ≤ size U (high G)) (few : size U (twos G) ≤ 3)
    (m : G.length % 3 ≠ 0) :
    ∃ f : Paint V, Strong G f ∧ Balanced G f ∧ Spread G f := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,p⟩ := eight_trails u h c even many few
  exact four_color h (direct_four p m)

#print axioms direct_all
#print axioms direct_four
#print axioms direct_few

end Splitting
