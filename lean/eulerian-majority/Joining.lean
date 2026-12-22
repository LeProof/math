import Reduction
import TrailResidues

/-! Turn the finite residue tests into actual joins of recovered walks. -/
namespace Splitting
open TrailResidues

variable {V : Type} {u v w a b c : V} {G P Q X Y Z D F I J K L : Edges V}

def res (P : Edges V) : R := Fin.ofNat 3 P.length

@[simp] theorem res_rev : res P.reverse = res P := by simp [res]

@[simp] theorem res_app : res (P ++ Q) = res P + res Q := by
  apply Fin.ext
  simp [res,Fin.add_def,Nat.mod_add_mod,Nat.add_mod_mod]

def Rows (r : List R) := r = [0,0,0,1] ∨ r = [0,0,2,2] ∨
    r = [1,2,0,2] ∨ r = [1,2,1,1]

/-- All four walks in the correct order for the five periodic assignments.
The second case is ordered UU, UV, VV, UV. -/
def Four (G : Edges V) : Prop :=
  ∃ u v P Q X Y, u ≠ v ∧ G.Perm (P ++ Q ++ X ++ Y) ∧
    ((Walk u v P ∧ Walk u v Q ∧ Walk u v X ∧ Walk u v Y ∧
        Rows [res P,res Q,res X,res Y]) ∨
     (Walk u u P ∧ Walk u v Q ∧ Walk v v X ∧ Walk u v Y ∧
        [res P,res Q,res X,res Y] = [2,2,2,2]))

theorem fits_perm : ∀ a b c d : R, fits [a,b,c,d] = true →
    [a,b,c,d].Perm [0,0,0,1] ∨ [a,b,c,d].Perm [0,0,2,2] ∨
    [a,b,c,d].Perm [1,2,0,2] ∨ [a,b,c,d].Perm [1,2,1,1] := by decide

theorem pull_map {α β : Type} {l : List α} {t : List β} {f : α → β}
    (h : (l.map f).Perm t) : ∃ m, l.Perm m ∧ m.map f = t := by
  classical
  induction t generalizing l with
  | nil =>
    have k := h.eq_nil
    exact ⟨l,.rfl,k⟩
  | cons x t ih =>
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp (h.mem_iff.mpr (by simp : x ∈ x::t))
    have p := List.perm_cons_erase hy
    have q := (p.map f).symm.trans h
    rw [List.map_cons] at q
    obtain ⟨m,k,e⟩ := ih q.cons_inv
    exact ⟨y::m,p.trans (k.cons _),by rw [List.map_cons,e]⟩

theorem reorder (n : u ≠ v) (p : G.Perm (P ++ Q ++ X ++ Y))
    (i : Walk u v P) (j : Walk u v Q) (k : Walk u v X) (l : Walk u v Y)
    (ok : fits [res P,res Q,res X,res Y] = true) : Four G := by
  have choose : ∃ t, ([P,Q,X,Y].map res).Perm t ∧ Rows t := by
    rcases fits_perm _ _ _ _ ok with h|h|h|h
    · exact ⟨_,h,.inl rfl⟩
    · exact ⟨_,h,.inr (.inl rfl)⟩
    · exact ⟨_,h,.inr (.inr (.inl rfl))⟩
    · exact ⟨_,h,.inr (.inr (.inr rfl))⟩
  obtain ⟨t,r,ht⟩ := choose
  obtain ⟨m,pm,rfl⟩ := pull_map r
  have run (s : Edges V) (e : s ∈ m) : Walk u v s := by
    have := pm.mem_iff.mpr e
    simp at this
    rcases this with rfl|rfl|rfl|rfl <;> assumption
  have len := pm.length_eq
  match m with
  | [A,B,C,D] =>
    refine ⟨u,v,A,B,C,D,n,p.trans ?_,.inl ⟨run _ (by simp),run _ (by simp),
      run _ (by simp),run _ (by simp),ht⟩⟩
    simpa [List.append_assoc] using pm.flatten
  | [] | [_] | [_,_] | [_,_,_] | _::_::_::_::_::_ => simp at len

def side (I J : Edges V) : Side := (res I,res J)

@[simp] theorem side_rev : side I.reverse J.reverse = side I J := by simp [side]

/- Permute whole chunks and reverse any of them by checking occurrences
of every original edge ID. -/
local macro "chunks" : tactic =>
  `(tactic| (classical
             rw [List.perm_iff_count]; intro e
             simp only [List.count_append,List.count_reverse]
             omega))

theorem keep_side (n : u ≠ v) (p : G.Perm (I ++ J ++ X ++ Y ++ D ++ F))
    (i : Walk u v I) (j : Walk u v J) (x : Walk u w X) (y : Walk u w Y)
    (d : Walk v w D) (f : Walk v w F)
    (ok : keep (side I J) (side X Y) (side D F) = true) : Four G := by
  simp only [keep,side,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at ok
  rcases ok with (h|h)|⟨⟨⟨r,s⟩,t⟩,z⟩
  · exact reorder n (p.trans (by chunks)) i j (x.append d.rev) (y.append f.rev)
      (by simpa only [res_app,res_rev] using h)
  · exact reorder n (p.trans (by chunks)) i j (x.append f.rev) (y.append d.rev)
      (by simpa only [res_app,res_rev] using h)
  · exact ⟨u,v,_,_,_,_,n,p.trans (by chunks),.inr
      ⟨x.append y.rev,i,d.append f.rev,j,by simp [r,s,t,z]⟩⟩

theorem do_triangle (n : [u,v,w].Nodup) (p : G.Perm (I ++ J ++ X ++ Y ++ D ++ F))
    (i : Walk u v I) (j : Walk u v J) (x : Walk u w X) (y : Walk u w Y)
    (d : Walk v w D) (f : Walk v w F)
    (ok : triangle (side I J) (side X Y) (side D F) = true) : Four G := by
  simp at n
  obtain ⟨⟨uv,uw⟩,vw⟩ := n
  simp only [triangle,Bool.or_eq_true] at ok
  rcases ok with (h|h)|h
  · exact keep_side uv p i j x y d f h
  · exact keep_side uw (p.trans (by chunks)) x y i j d.rev f.rev (by simpa using h)
  · exact keep_side vw (p.trans (by chunks)) d f i.rev j.rev x.rev y.rev (by simpa using h)

theorem EightData.exchange (p : EightData G v a b c I J K X Y Z D F) :
    EightData G v a b c I J K X Y Z F D :=
  ⟨p.nod,p.part.trans (by chunks),p.i,p.j,p.k,p.x,p.y,p.z,p.f,p.d,p.li,p.lj,p.lk,p.long⟩

theorem EightData.renameBC (p : EightData G v a b c I J K X Y Z D F) :
    EightData G v a c b I K J X Z Y D.reverse F.reverse :=
  ⟨by have := p.nod; simp at this ⊢; grind,
    p.part.trans (by chunks),p.i,p.k,p.j,p.x,p.z,p.y,p.d.rev,p.f.rev,p.li,p.lk,p.lj,p.long⟩

theorem EightData.makeLine (p : EightData G v a b c I J K X Y Z D F)
    (ok : line (res X) (res Y) (res Z) (res D) (res F) = true) : Four G := by
  have n := p.nod
  have ri : res I = 1 := by rw [res,p.li]; rfl
  have rj : res J = 1 := by rw [res,p.lj]; rfl
  have rk : res K = 1 := by rw [res,p.lk]; rfl
  simp only [line,Bool.or_eq_true] at ok
  rcases ok with h|h
  · apply do_triangle (by simp at n ⊢; grind) (p.part.trans (by chunks))
      p.i p.x p.j (p.k.append p.f.rev) p.y (p.z.append p.d.rev)
    simpa only [side,ri,rj,rk,res_app,res_rev] using h
  · apply do_triangle (by simp at n ⊢; grind) (p.part.trans (by chunks))
      p.j (p.x.append p.y) p.k (p.i.append p.z) p.d p.f
    simpa only [side,ri,rj,rk,res_app,res_rev] using h

theorem EightData.toFour (p : EightData G v a b c I J K X Y Z D F)
    (m : G.length % 3 ≠ 0) : Four G := by
  rcases TrailResidues.core (res X) (res Y) (res Z) (res D) (res F) with k|h
  · have e : res G = res X + res Y + res Z + res D + res F := by
      have h : res G = res (I ++ J ++ K ++ X ++ Y ++ Z ++ D ++ F) := by
        unfold res
        rw [p.part.length_eq]
      have r : res I + res J + res K = 0 := by
        unfold res
        rw [p.li,p.lj,p.lk]
        rfl
      have zero : ∀ a : R, 0 + a = a := by decide
      rw [h]
      simp only [res_app,r,zero]
    apply False.elim
    apply m
    have hh := congrArg Fin.val (e.trans k)
    exact hh
  · simp only [Bool.or_eq_true] at h
    rcases h with ((h|h)|h)|h
    · exact p.makeLine h
    · exact p.exchange.makeLine h
    · exact p.renameBC.makeLine (by simpa using h)
    · exact p.renameBC.exchange.makeLine (by simpa using h)

theorem four_trails [DecidableEq V] {U : List V} (u : Universe U) (h : Simple G)
    (c : Connected G) (even : ∀ x, deg x G % 2 = 0)
    (many : 4 ≤ size U (high G)) (few : size U (twos G) ≤ 3)
    (m : G.length % 3 ≠ 0) : Four G := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,p⟩ := eight_trails u h c even many few
  exact p.toFour m

#print axioms fits_perm
#print axioms EightData.toFour
#print axioms four_trails
end Splitting
