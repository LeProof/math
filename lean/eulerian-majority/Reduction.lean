import Counting

namespace Splitting
variable {V : Type} {v a b c x y z : V} {G : Edges V}
  {T A B H : Shore V} {U W : List V}

def AllEven (G : Edges V) := ∀ S, cut S G % 2 = 0

theorem cut_min (c : Connected G) (ev : AllEven G) (a : A x = true)
    (b : A y = false) : 2 ≤ cut A G := by
  have ne : cut A G ≠ 0 := by
    intro e
    have := c A e x y
    simp [a,b] at this
  have := ev A
  omega

theorem two_cut (c : Connected G) (ev : AllEven G) (bad : ¬ Good T G) :
    ∃ S, Sep T S ∧ cut S G = 2 := by
  apply Classical.byContradiction
  intro no
  apply bad
  refine ⟨ev,?_⟩
  intro S h
  have ne : cut S G ≠ 2 := fun e => no ⟨S,h,e⟩
  obtain ⟨⟨x,_,a⟩,⟨y,_,b⟩⟩ := h
  have := cut_min c ev a b
  have := ev S
  omega

theorem flip_sep (s : Sep T A) : Sep T (flip A) := by
  obtain ⟨⟨x,t,a⟩,⟨y,u,b⟩⟩ := s
  exact ⟨⟨y,u,by simp [flip,b]⟩,x,t,by simp [flip,a]⟩

theorem orient_two (c : Connected G) (ev : AllEven G) (bad : ¬ Good T G) (y : V) :
    ∃ S, Sep T S ∧ cut S G = 2 ∧ S y = false := by
  obtain ⟨S,p,k⟩ := two_cut c ev bad
  cases e : S y with
  | false => exact ⟨S,p,k,e⟩
  | true => exact ⟨flip S,flip_sep p,by rw [cut_flip,k],by simp [flip,e]⟩

structure Candidate (U : List V) (G : Edges V) (H A : Shore V) : Prop where
  sep : Sep H A
  two : cut A G = 2
  few : size U (inter A (flip H)) ≤ 1

theorem start (c : Connected G) (ev : AllEven G) (bad : ¬ Good H G)
    (few : size U (flip H) ≤ 3) : ∃ A, Candidate U G H A := by
  obtain ⟨A,p,k⟩ := two_cut c ev bad
  have := size_split U A (flip H)
  by_cases h : size U (inter A (flip H)) ≤ 1
  · exact ⟨A,p,k,h⟩
  · exact ⟨flip A,flip_sep p,by rw [cut_flip,k],by omega⟩

/-- Intersect with another two-cut, oriented away from one excluded high
vertex. Each recursive step excludes another vertex. -/
theorem narrow {A : Shore V} (u : Universe U) (c : Connected G)
    (ev : AllEven G) (r : Candidate U G H A) :
    ∃ B, Candidate U G H B ∧ Good (inter B H) G := by
  by_cases g : Good (inter A H) G
  · exact ⟨A,r,g⟩
  obtain ⟨y,hy,ay⟩ := r.sep.2
  obtain ⟨S,⟨⟨x,tx,sx⟩,⟨z,tz,sz⟩⟩,ks,sy⟩ := orient_two c ev g y
  simp [inter] at tx tz
  have ix : inter A S x = true := by simp [inter,tx.1,sx]
  have iy : inter A S y = false := by simp [inter,ay]
  have ux : union A S x = true := by simp [union,sx]
  have uy : union A S y = false := by simp [union,ay,sy]
  have k : cut (inter A S) G = 2 := by
    have := cut_min c ev ix iy
    have := cut_min c ev ux uy
    have := r.two
    have := submod A S G
    omega
  have few : size U (inter (inter A S) (flip H)) ≤ 1 := by
    apply Nat.le_trans _ r.few
    apply size_mono
    intro w h
    simp [inter] at h ⊢
    exact ⟨h.1.1,h.2⟩
  have lt := size_inter_lt u tz.1 sz
  exact narrow (A := inter A S) u c ev ⟨⟨⟨x,tx.2,ix⟩,y,hy,iy⟩,k,few⟩
termination_by size U A

theorem cut_high (A H : Shore V) (G : Edges V) :
    cut (inter A H) G ≤ cut A G + cut (inter A (flip H)) G := by
  have eq : diff A (inter A (flip H)) = inter A H := by
    funext x
    cases a : A x <;> cases b : H x <;> simp [diff,inter,flip,a,b]
  have h := posimod A (inter A (flip H)) G
  rw [eq] at h
  omega

variable [DecidableEq V]

def high (G : Edges V) : Shore V := fun x => decide (4 ≤ deg x G)

theorem is_high : high G x = true ↔ 4 ≤ deg x G := by simp [high]

theorem low_bound (ev : AllEven G) (h : flip (high G) x = true) : deg x G ≤ 2 := by
  have : deg x G % 2 = 0 := ev _
  simp [flip,high] at h
  omega

theorem one_bound (u : Universe U) (o : Opened G) (s : A x = true) :
    exits A (neighbors x G) ≤ cut A G := by
  rw [← boundary u o]
  have m : x ∈ U.filter A := List.mem_filter.mpr ⟨u.full x,s⟩
  generalize U.filter A = W at *
  induction W with
  | nil => simp at m
  | cons y W ih =>
    change _ ≤ exits A (neighbors y G) + total W A G
    rcases List.mem_cons.mp m with rfl|h
    · omega
    · have := ih h
      omega

omit [DecidableEq V] in
theorem inter_comm (A B : Shore V) : inter A B = inter B A := by
  funext x
  simp [inter,Bool.and_comm]

/-- A high vertex inside A forces |A| ≥ 3. If every high vertex
had at least two exits from T = A ∩ H then |T| ≤ 2. Each would
then have at least three exits, forcing |T| ≤ 1, a contradiction. -/
theorem proper_choice (u : Universe U) (h : Simple G) (ev : AllEven G)
    (r : Candidate U G (high G) A) :
    ∃ v, inter A (high G) v = true ∧ exits (inter A (high G)) (neighbors v G) ≤ 1 := by
  let T := inter A (high G)
  have ku : cut (inter A (flip (high G))) G ≤ 2 := by
    have le := upper (A := inter A (flip (high G))) u h.op 2 (fun _ hx =>
      low_bound ev (Bool.and_eq_true_iff.mp hx).2)
    have := r.few
    omega
  have kt : cut T G ≤ 4 := by
    have q : cut T G ≤ _ := cut_high A (high G) G
    have := r.two
    omega
  have sz : 3 ≤ size U A := by
    obtain ⟨x,hx,ax⟩ := r.sep.1
    have := is_high.mp hx
    have := inside_le u h ax
    have := one_bound u h.op ax
    have := r.two
    have e := exits_split A (neighbors x G)
    rw [neighbors_length h.op] at e
    omega
  have st : 2 ≤ size U T := by
    have q := size_split U (high G) A
    rw [inter_comm (high G) A,inter_comm (flip (high G)) A] at q
    have := r.few
    unfold T
    omega
  apply Classical.byContradiction
  intro no
  have two : 2 * size U T ≤ cut T G := lower u h.op 2 (by
    intro x s
    have k : ¬ exits T (neighbors x G) ≤ 1 := fun e => no ⟨x,s,e⟩
    omega)
  have three : 3 * size U T ≤ cut T G := lower u h.op 3 (by
    intro x s
    have := inside_le u h s
    have := is_high.mp (Bool.and_eq_true_iff.mp s).2
    have e := exits_split T (neighbors x G)
    rw [neighbors_length h.op] at e
    omega)
  omega

theorem terminals (u : Universe U) (h : Simple G) (c : Connected G) (ev : AllEven G)
    (many : 4 ≤ size U (high G)) (few : size U (flip (high G)) ≤ 3) :
    ∃ T v, Good T G ∧ T v = true ∧ 4 ≤ deg v G ∧ exits T (neighbors v G) ≤ 1 := by
  by_cases g : Good (high G) G
  · have le := upper (A := flip (high G)) u h.op 2 (fun _ => low_bound ev)
    rw [cut_flip] at le
    apply Classical.byContradiction
    intro no
    have two : 2 * size U (high G) ≤ cut (high G) G := lower u h.op 2 (by
      intro x s
      have : ¬ exits (high G) (neighbors x G) ≤ 1 := fun k =>
        no ⟨_,x,g,s,is_high.mp s,k⟩
      omega)
    omega
  · obtain ⟨A,r⟩ := start c ev g few
    obtain ⟨B,k,p⟩ := narrow u c ev r
    obtain ⟨v,t,e⟩ := proper_choice u h ev k
    exact ⟨_,v,p,t,is_high.mp (Bool.and_eq_true_iff.mp t).2,e⟩

/-- Section 2. No residue assumption is needed. -/
theorem reduction (u : Universe U) (h : Simple G) (c : Connected G)
    (even : ∀ x, deg x G % 2 = 0)
    (many : 4 ≤ size U (high G)) (few : size U (flip (high G)) ≤ 3) :
    ∃ v a b c, Partition G v a b c := by
  obtain ⟨T,v,g,t,d,k⟩ := terminals u h c (even_cuts u h.op even) many few
  exact ⟨v,chosen h c g t d k⟩

#print axioms narrow
#print axioms terminals
#print axioms reduction
end Splitting


namespace Splitting

variable {V : Type} {x y v a b c : V} {G E L P Q I J K X Y Z D F : Edges V}

/-- Every stored walk is Eulerian on its own occurrences. -/
theorem Walk.parity (h : Walk x y E) (S : Shore V) :
    cut S E % 2 = cross S x y % 2 := by
  induction h with
  | nil => simp [cut,cross]
  | @step u v w e l j _ ih =>
    rcases j with rfl|rfl <;>
      cases d : S u <;> cases f : S v <;> cases g : S w <;>
      simp [cut,cross,d,f,g] at ih ⊢ <;> omega

theorem Bin.even (h : Bin E) : AllEven E := by
  intro S
  induction h with
  | nil => rfl
  | add w _ ih =>
    have k := w.parity S
    simp [cross] at k
    rw [cut_add]; omega

theorem Walk.nonempty (h : Walk x y E) (n : x ≠ y) : E ≠ [] := by
  intro eq
  subst E
  cases h
  exact n rfl

theorem Walk.one {i : V × V} (h : Walk x y [i]) : Joins i x y := by
  cases h with | step j p => cases p; exact j

theorem parallel {i : V × V} (h : Simple G) (hi : Joins i v a)
    (w : Walk v a X) (e : G.Perm (i::(X ++ L))) : 2 ≤ X.length := by
  cases X with
  | nil =>
    cases w
    have := h.op i (e.mem_iff.mpr (by simp))
    rcases hi with rfl|rfl <;> contradiction
  | cons j r =>
    cases r with
    | cons => simp
    | nil =>
      have n := (List.nodup_cons.mp (e.nodup_iff.mp h.ids)).1
      have k := h.anti i (e.mem_iff.mpr (by simp))
      have q : i.swap ≠ j := fun l => k (e.mem_iff.mpr (by simp [l]))
      have m := w.one
      rcases hi with rfl|rfl <;> rcases m with rfl|rfl <;> simp at n q

/-- The eight actual lists in their joining order. The three protected
slots are I,J,K. The free slots X,Y,Z,D,F are vA, AB, AC, BC, BC. -/
structure EightData (G : Edges V) (v a b c : V) (I J K X Y Z D F : Edges V) : Prop where
  nod : [v,a,b,c].Nodup
  part : G.Perm (I ++ J ++ K ++ X ++ Y ++ Z ++ D ++ F)
  i : Walk v a I
  j : Walk v b J
  k : Walk v c K
  x : Walk v a X
  y : Walk a b Y
  z : Walk a c Z
  d : Walk b c D
  f : Walk b c F
  li : I.length = 1
  lj : J.length = 1
  lk : K.length = 1
  long : 2 ≤ X.length

theorem Partition.unpack (p : Partition G v a b c) (h : Simple G) :
    ∃ I J K X Y Z D F, EightData G v a b c I J K X Y Z D F := by
  obtain ⟨nod,i,j,k,E,ji,jj,jk,r,w⟩ := p
  unfold links at w
  simp only [Pack] at w
  obtain ⟨X,E1,p1,wx,Y,E2,p2,wy,Z,E3,p3,wz,D,E4,p4,wd,F,E5,p5,wf,rfl⟩ := w
  have t : G.Perm (i::j::k::(X ++ Y ++ Z ++ D ++ F)) := by
    apply r.trans
    simp only [List.append_assoc]
    apply List.Perm.cons; apply List.Perm.cons; apply List.Perm.cons
    apply p1.trans; apply List.Perm.append_left
    apply p2.trans; apply List.Perm.append_left
    apply p3.trans; apply List.Perm.append_left
    apply p4.trans; apply List.Perm.append_left
    simpa using p5
  refine ⟨[i],[j],[k],X,Y,Z,D,F,nod,by simpa using t,.step ji (.nil _),
    .step jj (.nil _),.step jk (.nil _),wx,wy,wz,wd,wf,rfl,rfl,rfl,?_⟩
  apply parallel (L := j::k::(Y ++ Z ++ D ++ F)) h ji wx
  apply t.trans
  simp only [List.append_assoc]
  exact ((List.perm_middle.symm.cons j).trans List.perm_middle.symm).cons i

theorem EightData.distinct (p : EightData G v a b c I J K X Y Z D F) (h : Simple G) :
    (I ++ J ++ K ++ X ++ Y ++ Z ++ D ++ F).Nodup :=
  p.part.nodup_iff.mp h.ids

variable [DecidableEq V] {U : List V}

def twos (G : Edges V) : Shore V := fun x => decide (deg x G = 2)

/-- Version with the exact low count from the application. -/
theorem eight_trails (u : Universe U) (h : Simple G) (c : Connected G)
    (even : ∀ x, deg x G % 2 = 0)
    (many : 4 ≤ size U (high G)) (few : size U (twos G) ≤ 3) :
    ∃ v a b c I J K X Y Z D F, EightData G v a b c I J K X Y Z D F := by
  have l : size U (flip (high G)) ≤ 3 := by
    apply Nat.le_trans _ few
    apply size_mono
    intro x hx
    have ev := even_cuts u h.op even
    have k := low_bound ev hx
    have m : U.filter (high G) ≠ [] := by
      unfold size at many
      intro no
      simp [no] at many
    obtain ⟨y,my⟩ := List.exists_mem_of_ne_nil _ m
    have yy := is_high.mp (List.mem_filter.mp my).2
    have n : y ≠ x := fun e => by subst y; omega
    have z : 2 ≤ deg x G :=
      cut_min c ev (A := point x) (x := x) (y := y) (by simp [point]) (by simp [point,n])
    simp [twos]; omega
  obtain ⟨v,a,b,c,p⟩ := reduction u h c even many l
  exact ⟨v,a,b,c,p.unpack h⟩

#print axioms Bin.even
#print axioms parallel
#print axioms eight_trails
end Splitting
