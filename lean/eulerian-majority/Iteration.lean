import Trails

namespace Splitting
variable {V : Type} [DecidableEq V] {a b c x y z : V} {L M E F G P : Edges V}
  {W D : List V} {T : Shore V}

def point (z : V) : Shore V := fun u => decide (u = z)
def deg (z : V) (E : Edges V) := cut (point z) E
def Away (z : V) (F : Edges V) := ∀ e ∈ F, e.1 ≠ z ∧ e.2 ≠ z

@[simp] theorem deg_app : deg z (E ++ F) = deg z E + deg z F := cut_add _ _ _
@[simp] theorem deg_nil : deg z [] = 0 := rfl
theorem deg_away (h : Away z E) : deg z E = 0 := by
  apply cut_zero
  intro e he
  simp [point,(h e he).1,(h e he).2]

theorem deg_star (h : z ∉ W) : deg z (star z W) = W.length := by
  unfold deg
  rw [← cut_flip]
  apply star_out
  · simp [flip,point]
  · intro w hw
    have k : w ≠ z := fun e => h (e ▸ hw)
    simp [flip,point,k]

theorem away_zero (o : Opened E) (h : deg z E = 0) : Away z E := by
  induction E with
  | nil => simp [Away]
  | cons e E ih =>
    obtain ⟨a,b⟩ := e
    change cross (point z) a b + deg z E = 0 at h
    have n : a ≠ b := o (a,b) (by simp)
    have hh : a ≠ z ∧ b ≠ z := by
      by_cases u : a = z <;> by_cases v : b = z <;>
        simp [cross,point,u,v] at h ⊢ <;> grind
    have k := ih (fun e he => o e (by simp [he])) (by omega)
    intro f hf
    rcases List.mem_cons.mp hf with rfl|hf
    · exact hh
    · exact k f hf

omit [DecidableEq V] in
@[simp] theorem opened_cons : Opened ((a,b)::L) ↔ a ≠ b ∧ Opened L := by
  simp [Opened]
omit [DecidableEq V] in
@[simp] theorem opened_app : Opened (L ++ M) ↔ Opened L ∧ Opened M := by
  simp [Opened,or_imp,forall_and]
omit [DecidableEq V] in
@[simp] theorem opened_star : Opened (star z W) ↔ z ∉ W := by
  induction W with
  | nil => simp [Opened,star]
  | cons a W ih =>
    change Opened ((z,a)::star z W) ↔ _
    simp [ih]

omit [DecidableEq V] in
theorem cross_symm (S : Shore V) (a b : V) : cross S a b = cross S b a := by
  simp [cross,eq_comm]

/-- Reorder and orient the free list. The witnesses for protected edges
stay separate throughout. -/
structure View (L M : Edges V) : Prop where
  cuts : ∀ S, cut S L = cut S M
  len : L.length = M.length
  op : Opened L → Opened M
  carry : ∀ {E}, Pack L E → Pack M E

omit [DecidableEq V] in
theorem View.perm (h : L.Perm M) : View L M :=
  ⟨fun S => cut_perm S h,h.length_eq,fun o e he => o e (h.mem_iff.mpr he),
    fun p => pack_order h p⟩

omit [DecidableEq V] in
theorem View.trans (p : View L M) (q : View M F) : View L F :=
  ⟨fun S => (p.cuts S).trans (q.cuts S),p.len.trans q.len,fun o => q.op (p.op o),
    fun h => q.carry (p.carry h)⟩

omit [DecidableEq V] in
theorem View.cons (e : V × V) (h : View L M) : View (e::L) (e::M) := by
  cases e
  refine ⟨fun S => by simp [cut,h.cuts S],by simp [h.len],?_,?_⟩
  · simp only [opened_cons]
    exact fun ⟨a,b⟩ => ⟨a,h.op b⟩
  · intro E p
    obtain ⟨r,s,hp,w,b⟩ := p
    exact ⟨r,s,hp,w,h.carry b⟩

omit [DecidableEq V] in
theorem View.rev : View ((a,b)::L) ((b,a)::L) := by
  exact ⟨fun S => by rw [cut,cut,cross_symm],rfl,by simp [ne_comm],
    fun p => pack_rev p⟩

omit [DecidableEq V] in
theorem View.left (F : Edges V) (h : View L M) : View (F ++ L) (F ++ M) := by
  induction F with
  | nil => exact h
  | cons a l ih => exact ih.cons a

omit [DecidableEq V] in
theorem gather (z : V) (L : Edges V) :
    ∃ W F, Away z F ∧ View L (star z W ++ F) := by
  induction L with
  | nil => exact ⟨[],[],by simp [Away],.perm .rfl⟩
  | cons e L ih =>
    obtain ⟨a,b⟩ := e
    obtain ⟨W,F,k,h⟩ := ih
    by_cases ha : a = z
    · subst a
      exact ⟨b::W,F,k,h.cons _⟩
    by_cases hb : b = z
    · subst b
      exact ⟨a::W,F,k,(h.cons _).trans .rev⟩
    refine ⟨W,(a,b)::F,?_,(h.cons _).trans (.perm List.perm_middle.symm)⟩
    intro e he
    rcases List.mem_cons.mp he with rfl|he
    · exact ⟨ha,hb⟩
    · exact k e he

theorem gather_deg (o : Opened L) (k : Away z F) (h : View L (star z W ++ F)) :
    deg z L = W.length := by
  have n := opened_star.mp (opened_app.mp (h.op o)).1
  unfold deg
  rw [h.cuts]
  change deg z (_ ++ _) = _
  rw [deg_app,deg_star n,deg_away k,Nat.add_zero]

structure Good (T : Shore V) (E : Edges V) : Prop where
  even : ∀ S, cut S E % 2 = 0
  large : ∀ S, Sep T S → 4 ≤ cut S E

omit [DecidableEq V] in
theorem Good.eq (p : Good T E) (h : ∀ S, cut S E = cut S F) : Good T F :=
  ⟨fun S => by rw [← h]; exact p.even S,fun S q => by rw [← h]; exact p.large S q⟩

omit [DecidableEq V] in
theorem Good.shrink {R : Shore V} (p : Good T E) (h : ∀ x, R x = true → T x = true) :
    Good R E := by
  refine ⟨p.even,?_⟩
  rintro S ⟨⟨x,tx,sx⟩,y,ty,sy⟩
  exact p.large S ⟨⟨x,h _ tx,sx⟩,y,h _ ty,sy⟩

theorem Good.min (g : Good T E) (xT : T x = true) (yT : T y = true) (n : x ≠ y) :
    4 ≤ deg x E := by
  exact g.large (point x) ⟨⟨x,xT,by simp [point]⟩,y,yT,by simp [point,Ne.symm n]⟩

def fuse (x y : V) (L : Edges V) := if x = y then L else (x,y)::L

theorem fuse_cut (S : Shore V) : cut S (fuse x y L ++ P) =
    cross S x y + cut S (L ++ P) := by
  by_cases h : x = y
  · simp [fuse,h,cross]
  · simp [fuse,h,cut]

theorem fuse_stock (p : Stock ((z,x)::(z,y)::L) E) : Stock (fuse x y L) E := by
  have h := stock_map (fun _ => pack_join) p
  unfold fuse
  split
  · rename_i e
    subst y
    exact stock_loop h
  · exact h

theorem fuse_good (g : Good T (((z,x)::(z,y)::L) ++ P))
    (legal : ∀ S, Sep T S → 4 + cross S z x + cross S z y ≤
      cut S (((z,x)::(z,y)::L) ++ P) + cross S x y) :
    Good T (fuse x y L ++ P) ∧
      ∀ S, cut S (fuse x y L ++ P) ≤ cut S (((z,x)::(z,y)::L) ++ P) := by
  have loss02 (S : Shore V) :
      cross S z x + cross S z y = cross S x y ∨
      cross S z x + cross S z y = cross S x y + 2 := by
    cases a : S z <;> cases b : S x <;> cases c : S y <;> simp [cross,a,b,c]
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro S
    have := g.even S
    have := loss02 S
    simp only [fuse_cut,List.cons_append,cut] at *
    omega
  · intro S s
    have := legal S s
    simp only [fuse_cut,List.cons_append,cut] at *
    omega
  · intro S
    have := loss02 S
    simp only [fuse_cut,List.cons_append,cut]
    omega

def Excess (T : Shore V) (z : V) (E : Edges V) :=
  (T z = true ∧ 4 < deg z E) ∨ (T z = false ∧ 0 < deg z E)

def Allowed (T : Shore V) (z : V) (P : Edges V) :=
  deg z P ≤ 1 ∧ (T z = false → deg z P = 0)

theorem choose_pair (k : Away z F) (o : Opened (star z W ++ F))
    (op : Opened P) (g : Good T ((star z W ++ F) ++ P))
    (big : Excess T z ((star z W ++ F) ++ P)) (ok : Allowed T z P) :
    ∃ x y D, W.Perm (x::y::D) ∧
      ∀ S, Sep T S → 4 + cross S z x + cross S z y ≤
        cut S ((star z W ++ F) ++ P) + cross S x y := by
  obtain ⟨B,H,kh,v⟩ := gather z P
  have dp := gather_deg op kh v
  have dw := deg_star (opened_star.mp (opened_app.mp o).1)
  have ev : deg z ((star z W ++ F) ++ P) % 2 = 0 := g.even _
  unfold Excess at big
  unfold Allowed at ok
  simp only [deg_app,deg_away k,dw,dp] at ev big ok
  cases W with
  | nil => simp only [List.length_nil] at big ev; omega
  | cons x W =>
    let A := (z,x)::(star z W ++ star z B ++ (F ++ H))
    have eq : ∀ S, cut S ((star z (x::W) ++ F) ++ P) = cut S A := by
      intro S
      change cut S ((((z,x)::star z W) ++ F) ++ P) = _
      simp only [A,cut_add,cut,v.cuts S]
      omega
    have ag := g.eq eq
    have away : Away z (F ++ H) := by
      intro e he
      exact (List.mem_append.mp he).elim (k e) (kh e)
    have regime : (6 ≤ 1 + W.length + B.length ∧ B.length ≤ 1) ∨
        (T z = false ∧ B = [] ∧ 2 ≤ 1 + W.length) := by
      simp only [List.length_cons] at big ev
      rcases big with ⟨_,h⟩|⟨u,h⟩
      · left; omega
      · have := ok.2 u
        exact .inr ⟨u,List.length_eq_zero_iff.mp this,by omega⟩
    obtain ⟨y,hy,leg⟩ := partner (z := z) (x := x) W B (F ++ H)
      away regime ag.even ag.large
    exact ⟨x,y,_,(List.perm_cons_erase hy).cons x,fun S s => by rw [eq]; exact leg S s⟩

omit [DecidableEq V] in
theorem star_perm (z : V) (h : W.Perm D) : (star z W).Perm (star z D) :=
  h.map _

theorem step (o : Opened L) (op : Opened P) (g : Good T (L ++ P))
    (s : Stock L E) (big : Excess T z (L ++ P)) (ok : Allowed T z P) :
    ∃ M, M.length < L.length ∧ Opened M ∧ Good T (M ++ P) ∧ Stock M E ∧
      ∀ S, cut S (M ++ P) ≤ cut S (L ++ P) := by
  obtain ⟨W,F,k,v⟩ := gather z L
  have eq : ∀ S, cut S (L ++ P) = cut S ((star z W ++ F) ++ P) :=
    fun S => by rw [cut_add,cut_add,v.cuts]
  have b : Excess T z ((star z W ++ F) ++ P) := by
    unfold Excess deg at big ⊢
    rwa [← eq]
  obtain ⟨x,y,D,p,h⟩ := choose_pair k (v.op o) op (g.eq eq) b ok
  let R := star z D ++ F
  have r : (star z W ++ F).Perm ((z,x)::(z,y)::R) :=
    (star_perm z p).append_right _
  have u : View L ((z,x)::(z,y)::R) := v.trans (.perm r)
  have eq' : ∀ S, cut S (L ++ P) = cut S (((z,x)::(z,y)::R) ++ P) :=
    fun S => by rw [cut_add,cut_add,u.cuts]
  obtain ⟨gm,le⟩ := fuse_good (g.eq eq') (fun S hs => by
    rw [← eq',eq]; exact h S hs)
  have orr := (opened_cons.mp (opened_cons.mp (u.op o)).2).2
  refine ⟨fuse x y R,?_,?_,gm,fuse_stock (stock_map (fun _ => u.carry) s),?_⟩
  · rw [u.len]
    unfold fuse
    split <;> simp <;> omega
  · unfold fuse
    split
    · exact orr
    · exact opened_cons.mpr ⟨by assumption,orr⟩
  · intro S
    rw [eq']
    exact le S

/-- Stop when the singleton cut at each vertex is at most its quota.
The hypothesis on blocked vertices is required only at the start. -/
theorem exhaust {L : Edges V} (o : Opened L) (op : Opened P)
    (g : Good T (L ++ P)) (s : Stock L E)
    (ready : ∀ z, Excess T z (L ++ P) → Allowed T z P) :
    ∃ M, Opened M ∧ Good T (M ++ P) ∧ Stock M E ∧ ∀ z, ¬ Excess T z (M ++ P) := by
  by_cases h : ∃ z, Excess T z (L ++ P)
  · obtain ⟨z,b⟩ := h
    obtain ⟨M,lt,om,gm,sm,le⟩ := step o op g s b (ready z b)
    refine exhaust om op gm sm ?_
    intro w hw
    apply ready
    have l : deg w (M ++ P) ≤ deg w (L ++ P) := le _
    unfold Excess at *
    rcases hw with ⟨t,k⟩ | ⟨t,k⟩
    · exact .inl ⟨t,by omega⟩
    · exact .inr ⟨t,by omega⟩
  · exact ⟨L,o,g,s,fun z b => h ⟨z,b⟩⟩
termination_by L.length

#print axioms fuse_good
#print axioms step
#print axioms exhaust
end Splitting
