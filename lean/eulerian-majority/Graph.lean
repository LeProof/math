import Center

namespace Splitting
variable {V : Type} {v a b c x y z : V} {L F G E : Edges V}

/-- Each undirected edge is listed once in an arbitrary orientation. -/
structure Simple (G : Edges V) : Prop where
  op : Opened G
  ids : G.Nodup
  anti : ∀ e ∈ G, e.swap ∉ G

theorem Simple.tail (h : Simple ((a,b)::G)) : Simple G := by
  refine ⟨(opened_cons.mp h.op).2,(List.nodup_cons.mp h.ids).2,?_⟩
  intro e he k
  exact h.anti e (by simp [he]) (by simp [k])

/-- ID-level conclusion for the original graph, including the three
protected slots with their actual orientations. -/
def Partition (G : Edges V) (v a b c : V) : Prop :=
  [v,a,b,c].Nodup ∧ ∃ i j k E, Joins i v a ∧ Joins j v b ∧ Joins k v c ∧
    G.Perm (i::j::k::E) ∧ Pack (links v a b c) E

def Respects (f : V × V → V × V) := ∀ e, f e = e ∨ f e = e.swap

theorem Walk.rename {f : V × V → V × V} (p : Walk a b E) (h : Respects f) :
    Walk a b (E.map f) := by
  induction p with
  | nil => exact .nil _
  | @step x y z e l j _ ih =>
    refine .step ?_ ih
    rcases h e with k|k <;> rw [k] <;> rcases j with rfl|rfl <;> simp [Joins]

theorem Pack.rename {f : V × V → V × V} (p : Pack L E) (h : Respects f) :
    Pack L (E.map f) := by
  induction L generalizing E with
  | nil => rw [Pack] at p ⊢; simp [p]
  | cons e l ih =>
    cases e
    obtain ⟨r,s,hp,g,k⟩ := p
    exact ⟨_,_,by simpa using hp.map f,g.rename h,ih k⟩

theorem Eight.rename {f : V × V → V × V} (e : Eight G v a b c) (h : Respects f)
    (eq : G.map f = E) : Partition E v a b c := by
  obtain ⟨n,l,p,k⟩ := e
  subst E
  exact ⟨n,_,_,_,_,h (v,a),h (v,b),h (v,c),p.map f,k.rename h⟩

variable [DecidableEq V] {T : Shore V}

def neighbors (z : V) : Edges V → List V
  | [] => []
  | (a,b)::G => if a = z then b::neighbors z G else if b = z then a::neighbors z G
    else neighbors z G

theorem mem_neighbors : x ∈ neighbors z G ↔ (z,x) ∈ G ∨ (x,z) ∈ G := by
  induction G with
  | nil => simp [neighbors]
  | cons e l ih =>
    obtain ⟨a,b⟩ := e
    by_cases ha : a = z <;> by_cases hb : b = z <;> simp [neighbors,ha,hb,ih] <;> grind

theorem distinct_neighbors (h : Simple G) (z : V) : (z::neighbors z G).Nodup := by
  induction G with
  | nil => simp [neighbors]
  | cons e l ih =>
    obtain ⟨a,b⟩ := e
    have n : a ≠ b := (opened_cons.mp h.op).1
    have k := List.nodup_cons.mp (ih h.tail)
    have no := (List.nodup_cons.mp h.ids).1
    have no' : (b,a) ∉ l := fun m =>
      h.anti (a,b) (by simp) (List.mem_cons_of_mem _ m)
    by_cases ha : a = z
    · subst z
      simp [neighbors,k.1,k.2,mem_neighbors,no,no',n]
    by_cases hb : b = z
    · subst z
      simp [neighbors,ha,k.1,k.2,mem_neighbors,no,no',Ne.symm n]
    · simpa [neighbors,ha,hb] using ih h.tail

def turn (z : V) (e : V × V) := if e.2 = z then e.swap else e
def restore (G : Edges V) (e : V × V) := if e ∈ G then e else e.swap

theorem restore_turn (h : Simple G) (z : V) :
    (G.map (turn z)).map (restore G) = G := by
  rw [List.map_map]
  apply List.map_congr_left (g := id) _ |>.trans (List.map_id _)
  intro e he
  by_cases k : e.2 = z
  · simp [turn,k,restore,h.anti e he]
  · simp [turn,k,restore,he]

theorem turn_cut (z : V) (G : Edges V) (S : Shore V) :
    cut S G = cut S (G.map (turn z)) := by
  induction G with
  | nil => rfl
  | cons e l ih =>
    obtain ⟨a,b⟩ := e
    by_cases h : b = z <;> simp [turn,h,cut,ih,cross_symm S a z]

theorem initial (o : Opened G) (z : V) :
    ∃ F, Away z F ∧ Opened F ∧ (G.map (turn z)).Perm (star z (neighbors z G) ++ F) := by
  induction G with
  | nil => exact ⟨[],by simp [Away],by simp [Opened],.rfl⟩
  | cons e G ih =>
    obtain ⟨a,b⟩ := e
    obtain ⟨n,k⟩ := opened_cons.mp o
    obtain ⟨F,u,w,p⟩ := ih k
    by_cases ha : a = z
    · subst a
      refine ⟨F,u,w,?_⟩
      rw [List.map_cons,neighbors,if_pos rfl,show turn z (z,b) = (z,b) by simp [turn,Ne.symm n]]
      exact p.cons _
    by_cases hb : b = z
    · subst b
      refine ⟨F,u,w,?_⟩
      rw [List.map_cons,neighbors,if_neg ha,if_pos rfl,show turn z (a,z) = (z,a) by simp [turn]]
      exact p.cons _
    refine ⟨(a,b)::F,?_,opened_cons.mpr ⟨n,w⟩,?_⟩
    · intro e he
      rcases List.mem_cons.mp he with rfl|he
      · exact ⟨ha,hb⟩
      · exact u e he
    · rw [List.map_cons,neighbors,if_neg ha,if_neg hb,show turn z (a,b) = (a,b) by simp [turn,hb]]
      exact (p.cons _).trans List.perm_middle.symm

theorem chosen (h : Simple G) (conn : Connected G) (g : Good T G) (tv : T v = true)
    (high : 4 ≤ deg v G) (few : exits T (neighbors v G) ≤ 1) :
    ∃ a b c, Partition G v a b c := by
  obtain ⟨F,k,o,p⟩ := initial h.op v
  have eq (S : Shore V) := (turn_cut v G S).trans (cut_perm S p)
  have n := distinct_neighbors h v
  have len : 4 ≤ (neighbors v G).length := by
    unfold deg at high
    rw [eq] at high
    change 4 ≤ deg v (star v (neighbors v G) ++ F) at high
    rwa [deg_app,deg_star (List.nodup_cons.mp n).1,deg_away k,Nat.add_zero] at high
  obtain ⟨a,b,c,r⟩ := center n tv few o k (stock_start F) (g.eq eq)
    (fun S d => conn S ((eq S).trans d)) len
  refine ⟨a,b,c,(r.perm p).rename ?_ (restore_turn h v)⟩
  intro e
  unfold restore
  split <;> simp

#print axioms chosen
end Splitting
