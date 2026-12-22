import Periodic
import Incidence

namespace Splitting
open TrailResidues
variable {V : Type} {u v z : V} {P Q X Y G : Edges V} {a b c d : Word}
    {t : Bool} {f : Paint V} {i s r : R}

def extra (a : Word) : List R :=
  match a.r.val with
  | 0 => []
  | 1 => [a.c]
  | _ => [a.c,a.c+a.s]

theorem advance : ∀ c s r i : R, s ≠ 0 →
    (c::extra ⟨r,c+s,s⟩).count i =
    (if r = 2 then 1 else 0) + (extra ⟨1+r,c,s⟩).count i := by decide

theorem run_count (p : Run f s r P) (k : s ≠ 0) :
    ∃ n : Nat, ∀ i : R, (P.map f).count i = n + (extra ⟨res P,r,s⟩).count i := by
  induction P generalizing r with
  | nil => exact ⟨0,fun _ => rfl⟩
  | cons e P ih =>
    obtain ⟨n,h⟩ := ih p.2
    refine ⟨n + (if res P = 2 then 1 else 0),?_⟩
    intro i
    have eq : res (e::P) = 1 + res P := res_app (P := [e]) (Q := P)
    have q := advance r s (res P) i k
    rw [List.count_cons] at q
    rw [List.map_cons,p.1,List.count_cons,h,eq]
    omega

theorem Painted.counts (p : Painted f a P) (k : a.s ≠ 0) :
    ∃ n : Nat, ∀ i : R, (P.map f).count i = n + (extra a).count i := by
  simpa only [p.1] using run_count p.2 k

def Spread (G : Edges V) (f : Paint V) :=
  ∀ i j : R, (G.map f).count i ≤ (G.map f).count j + 1

theorem spread (h : G.Perm (P ++ Q ++ X ++ Y)) (ok : Test t a b c d)
    (p : Painted f a P) (q : Painted f b Q) (x : Painted f c X) (y : Painted f d Y) :
    Spread G f := by
  obtain ⟨ka,kb,kc,kd,ex,_⟩ := ok
  obtain ⟨_,hp⟩ := p.counts ka
  obtain ⟨_,hq⟩ := q.counts kb
  obtain ⟨_,hx⟩ := x.counts kc
  obtain ⟨_,hy⟩ := y.counts kd
  intro i j
  have allR : ∀ i : R, i ∈ [0,1,2] := by decide
  have small := of_decide_eq_true (List.all_eq_true.mp
    (List.all_eq_true.mp (Bool.and_eq_true_iff.mp ex).2 i (allR i)) j (allR j))
  change ([a,b,c,d].flatMap extra).count i ≤ ([a,b,c,d].flatMap extra).count j + 1 at small
  simp only [List.flatMap_cons,List.flatMap_nil,List.count_append,List.count_nil] at small
  simp only [(h.map f).count_eq,List.map_append,List.count_append,hp,hq,hx,hy]
  omega

variable [DecidableEq V]

def incident (u : V) (e : V × V) := decide (e.1 = u ∨ e.2 = u)

def others (G : Edges V) (e : V × V) :=
  G.filter fun k => decide (k ≠ e) && (incident e.1 k || incident e.2 k)

def Strong (G : Edges V) (f : Paint V) :=
  ∀ e ∈ G, ∀ i : R, ((others G e).map f).count i ≤ (deg e.1 G + deg e.2 G - 2) / 2

def Balanced (G : Edges V) (f : Paint V) :=
  ∀ z : V, ∀ i : R, 2 * ((G.filter (incident z)).map f).count i ≤ deg z G

theorem score_eq (o : Opened G) (f : Paint V) (z : V) (i : R) :
    score f i z G = 2 * (((G.filter (incident z)).map f).count i : Int) - deg z G := by
  induction G with
  | nil => simp [score]
  | cons e G ih =>
    obtain ⟨a,b⟩ := e
    obtain ⟨n,k⟩ := opened_cons.mp o
    by_cases ha : a = z
    · subst a
      by_cases e : f (z,b) = i <;>
        simp [score,ih k,pay,wt,deg_cons,cross,point,n,Ne.symm n,incident,e] <;>
        omega
    by_cases hb : b = z
    · subst b
      by_cases e : f (a,z) = i <;>
        simp [score,ih k,pay,wt,deg_cons,cross,point,n,Ne.symm n,incident,e] <;>
        omega
    simp [score,ih k,pay,deg_cons,cross,point,ha,hb,Ne.symm ha,Ne.symm hb,incident]

theorem separate (h : Simple G) {e : V × V} (m : e ∈ G) :
    (e::e::others G e).Perm (G.filter (incident e.1) ++ G.filter (incident e.2)) := by
  apply Incidence.separate G (incident e.1) (incident e.2) e h.ids m
    (by simp [incident]) (by simp [incident])
  obtain ⟨u,v⟩ := e
  have n : u ≠ v := h.op (u,v) m
  have anti : (v,u) ∉ G := h.anti (u,v) m
  rintro ⟨x,y⟩ r
  simp [incident]
  grind

theorem actual (h : Simple G) (s : BalancedStrong G f) : Strong G f ∧ Balanced G f := by
  constructor
  · intro e m i
    obtain ⟨bound,k⟩ := s i
    have l := bound e.1
    have r := bound e.2
    have q := ((separate h m).map f).count_eq i
    simp only [List.map_cons,List.map_append,List.count_append,List.count_cons,beq_iff_eq] at q
    have eq1 := score_eq h.op f e.1 i
    have eq2 := score_eq h.op f e.2 i
    by_cases ci : f e = i
    · rw [if_pos ci] at q
      omega
    rw [if_neg ci] at q
    have bad : ¬ (TightAt G f i e.1 ∧ TightAt G f i e.2) :=
      fun a => ci (k e m a.1 a.2)
    unfold TightAt at bad
    omega
  · intro z i
    have := (s i).1 z
    rw [score_eq h.op] at this
    omega

theorem four_color (h : Simple G) (p : Four G) :
    ∃ f : Paint V, Strong G f ∧ Balanced G f ∧ Spread G f := by
  obtain ⟨u,v,t,P,Q,X,Y,r,m⟩ := route p
  obtain ⟨f,a,b,c,d,k,p,q,x,y,s⟩ := paintRouting r h.ids m
  exact ⟨f,(actual h s).1,(actual h s).2,spread r.perm k p q x y⟩

/-- The target and both refinements on the entire branch using Sections 2–4. -/
theorem few_twos {U : List V} (u : Universe U) (h : Simple G) (c : Connected G)
    (even : ∀ x, deg x G % 2 = 0)
    (many : 4 ≤ size U (high G)) (few : size U (twos G) ≤ 3)
    (m : G.length % 3 ≠ 0) :
    ∃ f : Paint V, Strong G f ∧ Balanced G f ∧ Spread G f :=
  four_color h (four_trails u h c even many few m)

#print axioms actual
#print axioms spread
#print axioms few_twos
end Splitting
