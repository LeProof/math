import Splitting

/-!
The original edge list is a list of IDs. Each ID is its pair of vertices in a
fixed order. Traversing an edge backwards leaves this ID unchanged.
The endpoint list is a multigraph. It can be reoriented or permuted freely.
-/
namespace Splitting
variable {V : Type} {a b c x y z : V} {L M E F G U R P : Edges V}

def Touch (x : V) (E : Edges V) := ∃ e ∈ E, e.1 = x ∨ e.2 = x

@[simp] theorem touch_cons {e : V × V} :
    Touch x (e::E) ↔ (e.1 = x ∨ e.2 = x) ∨ Touch x E := by
  simp [Touch, or_and_right, exists_or]

@[simp] theorem touch_nil : ¬ Touch x [] := by simp [Touch]

@[simp] theorem touch_app : Touch x (E ++ F) ↔ Touch x E ∨ Touch x F := by
  simp [Touch, or_and_right, exists_or]

theorem touch_perm (h : E.Perm F) : Touch x E ↔ Touch x F := by
  simp only [Touch, h.mem_iff]

theorem cut_perm (S : Shore V) (h : E.Perm F) : cut S E = cut S F := by
  induction h with
  | nil => rfl
  | cons e _ ih => cases e; simp [cut,ih]
  | swap e f l => cases e; cases f; simp [cut,Nat.add_left_comm]
  | trans _ _ ih jh => exact ih.trans jh

def Joins (e : V × V) (a b : V) := e = (a,b) ∨ e = (b,a)

inductive Walk : V → V → Edges V → Prop
| nil (a : V) : Walk a a []
| step {a b c e l} : Joins e a b → Walk b c l → Walk a c (e::l)

theorem Walk.append (h : Walk a b E) (g : Walk b c F) : Walk a c (E ++ F) := by
  induction h with
  | nil => exact g
  | step j _ ih => exact .step j (ih g)

theorem Walk.rev (h : Walk a b E) : Walk b a E.reverse := by
  induction h with
  | nil => exact .nil _
  | step j _ ih =>
    rw [List.reverse_cons]
    exact ih.append (.step (Or.symm j) (.nil _))

theorem Walk.ends (h : Walk a b E) (n : a ≠ b) : Touch a E ∧ Touch b E := by
  have fst : ∀ {u v : V} {D : Edges V}, Walk u v D → u ≠ v → Touch u D := by
    intro u v D w k
    cases w with
    | nil => exact (k rfl).elim
    | step j _ => rcases j with rfl | rfl <;> simp
  exact ⟨fst h n, (touch_perm (List.reverse_perm _)).mp (fst h.rev (Ne.symm n))⟩

theorem Walk.split (h : Walk a b E) (t : Touch x E) :
    ∃ l r, E = l ++ r ∧ Walk a x l ∧ Walk x b r := by
  induction h with
  | nil => simp at t
  | @step u v w e l j p ih =>
    rcases touch_cons.mp t with tt|tt
    · have eq : x = u ∨ x = v := by
        rcases j with rfl|rfl <;> simp only at tt <;> grind
      rcases eq with rfl|rfl
      · exact ⟨[],_,rfl,.nil _,.step j p⟩
      · exact ⟨[e],l,rfl,.step j (.nil _),p⟩
    · obtain ⟨s,r,rfl,f,g⟩ := ih tt
      exact ⟨e::s,r,rfl,.step j f,g⟩

/-- Partition the original edge occurrences E into ordered walks for L. -/
def Pack : Edges V → Edges V → Prop
  | [], E => E = []
  | (a,b)::L, E => ∃ p q, E.Perm (p ++ q) ∧ Walk a b p ∧ Pack L q

theorem pack_perm (h : E.Perm F) (p : Pack L E) : Pack L F := by
  cases L with
  | nil => rw [Pack] at p ⊢; rw [p] at h; exact h.symm.eq_nil
  | cons e L =>
    cases e
    obtain ⟨r,s,hp,w,b⟩ := p
    exact ⟨r,s,h.symm.trans hp,w,b⟩

theorem pack_order (h : L.Perm M) (p : Pack L E) : Pack M E := by
  induction h generalizing E with
  | nil => exact p
  | cons e _ ih =>
    cases e
    obtain ⟨r,s,hp,w,b⟩ := p
    exact ⟨r,s,hp,w,ih b⟩
  | swap e f l =>
    cases e; cases f
    obtain ⟨r,s,hp,w,t,u,hq,g,b⟩ := p
    exact ⟨t,r ++ u,(hp.trans (hq.append_left r)).trans
      (List.perm_append_comm_assoc r t u),g,r,u,.rfl,w,b⟩
  | trans _ _ ih jh => exact jh (ih p)

theorem pack_rev (p : Pack ((a,b)::L) E) : Pack ((b,a)::L) E := by
  obtain ⟨r,s,hp,w,b⟩ := p
  exact ⟨r.reverse,s,hp.trans ((List.reverse_perm _).symm.append_right _),w.rev,b⟩

theorem pack_join (p : Pack ((z,x)::(z,y)::L) E) : Pack ((x,y)::L) E := by
  obtain ⟨r,s,hp,w,t,u,hq,g,b⟩ := pack_rev p
  refine ⟨r ++ t,u,?_,w.append g,b⟩
  rw [List.append_assoc]
  exact hp.trans (hq.append_left _)

def Opened (L : Edges V) := ∀ e ∈ L, e.1 ≠ e.2

theorem pack_touch (o : Opened L) (p : Pack L E) (t : Touch x L) : Touch x E := by
  induction L generalizing E with
  | nil => simp at t
  | cons e L ih =>
    obtain ⟨a,b⟩ := e
    obtain ⟨r,s,hp,w,g⟩ := p
    rw [touch_perm hp,touch_app]
    rcases touch_cons.mp t with (rfl|rfl)|t
    · exact .inl (w.ends (o (a,b) (by simp))).1
    · exact .inl (w.ends (o (a,b) (by simp))).2
    · exact .inr (ih (fun e h => o e (by simp [h])) g t)

theorem pack_insert (p : Pack L E) (t : Touch x E) (w : Walk x x F) :
    Pack L (E ++ F) := by
  induction L generalizing E with
  | nil => rw [Pack] at p; simp [p] at t
  | cons e L ih =>
    cases e
    obtain ⟨r,s,hp,g,b⟩ := p
    rw [touch_perm hp,touch_app] at t
    apply pack_perm (hp.symm.append_right F)
    rw [List.append_assoc]
    rcases t with tr|ts
    · obtain ⟨i,j,rfl,gi,gj⟩ := g.split tr
      refine ⟨i ++ (F ++ j),s,?_,gi.append (w.append gj),b⟩
      simp only [List.append_assoc]
      exact (List.perm_append_comm (l₁ := j ++ s) (l₂ := F) |>
        fun h => by rw [List.append_assoc] at h; exact h.append_left i)
    · exact ⟨r,s ++ F,.rfl,g,ih b ts⟩

/-- Discarded loops retain their entire closed walks. -/
inductive Bin : Edges V → Prop
| nil : Bin []
| add {x : V} {p q : Edges V} : Walk x x p → Bin q → Bin (p ++ q)

def Stock (L E : Edges V) :=
  ∃ U R, E.Perm (U ++ R) ∧ Pack L U ∧ Bin R

theorem stock_perm (h : E.Perm F) (p : Stock L E) : Stock L F := by
  obtain ⟨u,r,hp,b,c⟩ := p
  exact ⟨u,r,h.symm.trans hp,b,c⟩

theorem stock_map (f : ∀ U, Pack L U → Pack M U) (p : Stock L E) : Stock M E := by
  obtain ⟨u,r,hp,b,c⟩ := p
  exact ⟨u,r,hp,f u b,c⟩

theorem stock_head (p : Stock L E) : Stock ((a,b)::L) ((a,b)::E) := by
  obtain ⟨u,r,hp,b,c⟩ := p
  exact ⟨_::u,r,hp.cons _,⟨[_],u,.rfl,.step (.inl rfl) (.nil _),b⟩,c⟩

theorem stock_start (E : Edges V) : Stock E E := by
  induction E with
  | nil => exact ⟨[],[],.rfl,rfl,.nil⟩
  | cons e _ ih => cases e; exact stock_head ih

theorem stock_loop (p : Stock ((x,x)::L) E) : Stock L E := by
  obtain ⟨u,r,hp,⟨s,t,hq,g,b⟩,c⟩ := p
  refine ⟨t,s ++ r,?_,b,.add g c⟩
  apply hp.trans
  apply (hq.append_right r).trans
  rw [List.append_assoc]
  exact List.perm_append_comm_assoc _ _ _

theorem Bin.pick (h : Bin R) (t : Touch x R) :
    ∃ p q, R.Perm (p ++ q) ∧ p ≠ [] ∧ Walk x x p ∧ Bin q := by
  induction h with
  | nil => simp at t
  | @add z i j w _ ih =>
    rcases touch_app.mp t with t|t
    · obtain ⟨l,r,eq,wl,wr⟩ := w.split t
      refine ⟨r ++ l,j,?_,?_,wr.append wl,by assumption⟩
      · rw [eq]; exact List.perm_append_comm.append_right _
      · intro bad
        obtain ⟨rfl,rfl⟩ := List.append_eq_nil_iff.mp bad
        simp [eq] at t
    · obtain ⟨p,q,hp,n,g,b⟩ := ih t
      exact ⟨p,i ++ q,(hp.append_left _).trans (List.perm_append_comm_assoc _ _ _),
        n,g,.add w b⟩

def Connected (E : Edges V) := ∀ S, cut S E = 0 → ∀ a b, S a = S b

theorem conn_perm (h : E.Perm F) (c : Connected E) : Connected F := by
  intro S k
  exact c S ((cut_perm S h).trans k)

theorem cut_zero (S : Shore V) (h : ∀ e ∈ E, S e.1 = S e.2) : cut S E = 0 := by
  induction E with
  | nil => rfl
  | cons e l ih =>
    obtain ⟨a,b⟩ := e
    have hh : S a = S b := h (a,b) (by simp)
    rw [cut,ih (fun e he => h e (by simp [he]))]
    simp [cross,hh]

theorem meeting (c : Connected (P ++ (U ++ R)))
    (inside : ∀ x, Touch x P → Touch x U) (s : Touch z U) (r : R ≠ []) :
    ∃ x, Touch x U ∧ Touch x R := by
  classical
  apply Classical.byContradiction
  intro no
  let S : Shore V := fun x => decide (Touch x U)
  have out : ∀ x, Touch x R → S x = false := by
    intro x h
    have : ¬ Touch x U := fun u => no ⟨x,u,h⟩
    simp [S,this]
  have zero : cut S (P ++ (U ++ R)) = 0 := by
    apply cut_zero
    intro e h
    simp only [List.mem_append] at h
    rcases h with he|he|he
    · simp [S,inside _ ⟨e,he,.inl rfl⟩,inside _ ⟨e,he,.inr rfl⟩]
    · have a : Touch e.1 U := ⟨e,he,.inl rfl⟩
      have b : Touch e.2 U := ⟨e,he,.inr rfl⟩
      simp [S,a,b]
    · rw [out _ ⟨e,he,.inl rfl⟩,out _ ⟨e,he,.inr rfl⟩]
  obtain ⟨e,l,eq⟩ := List.exists_cons_of_ne_nil r
  have one := c S zero z e.1
  rw [out _ ⟨e,by simp [eq],.inl rfl⟩] at one
  simp [S,s] at one

theorem absorb {U R : Edges V} (o : Opened L) (inside : ∀ x, Touch x P → Touch x L)
    (s : Touch z L) (p : Pack L U) (b : Bin R) (c : Connected (P ++ (U ++ R))) :
    Pack L (U ++ R) := by
  by_cases r : R = []
  · simpa [r] using p
  obtain ⟨x,t,u⟩ := meeting c (fun x h => pack_touch o p (inside x h))
    (pack_touch o p s) r
  obtain ⟨i,j,h,n,w,k⟩ := b.pick u
  have perm : (U ++ R).Perm ((U ++ i) ++ j) := by
    rw [List.append_assoc]
    exact h.append_left _
  have lt : j.length < R.length := by
    have := h.length_eq
    have : i.length ≠ 0 := by simpa using n
    rw [List.length_append] at *
    omega
  exact pack_perm perm.symm (absorb o inside s (pack_insert p t w) k
    (conn_perm (perm.append_left P) c))
termination_by R.length

/-- All exposed ends of protected edges must occur on the free part.
No restriction on cut vertices or repetitions of vertices within walks. -/
theorem recover (o : Opened L) (inside : ∀ x, Touch x P → Touch x L)
    (s : Touch z L) (p : Stock L E) (c : Connected (P ++ E)) : Pack L E := by
  obtain ⟨u,r,h,b,k⟩ := p
  exact pack_perm h.symm (absorb o inside s b k (conn_perm (h.append_left P) c))

#print axioms pack_join
#print axioms recover
end Splitting
