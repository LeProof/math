import Joining

namespace Splitting
open TrailResidues

variable {V : Type} {u v w z : V} {P Q G : Edges V} {e : V × V} {c s i : R}

abbrev Paint (V : Type) := V × V → R
variable {f : Paint V}

def Run (f : Paint V) (s : R) : R → Edges V → Prop
  | _, [] => True
  | c, e::P => f e = c ∧ Run f s (c+s) P

theorem Run.agree {g : Paint V} (r : Run f s c P) (h : ∀ e ∈ P, g e = f e) :
    Run g s c P := by
  induction P generalizing c with
  | nil => trivial
  | cons e P ih =>
    exact ⟨(h _ (by simp)).trans r.1,ih r.2 (fun a ha => h a (by simp [ha]))⟩

/-- Extend a partial assignment while leaving the remaining trails fixed. -/
theorem paintMore (p : (P ++ Q).Nodup) (g : Paint V) (c s : R) :
    ∃ f : Paint V, Run f s c P ∧ ∀ e ∈ Q, f e = g e := by
  classical
  induction P generalizing c with
  | nil => exact ⟨g,trivial,fun _ _ => rfl⟩
  | cons e P ih =>
    obtain ⟨ne,n⟩ := List.nodup_cons.mp p
    obtain ⟨f,r,h⟩ := ih n (c+s)
    let k : Paint V := fun a => if a = e then c else f a
    have same (a) (ha : a ∈ P ++ Q) : k a = f a := by
      have : a ≠ e := fun eq => ne (eq ▸ ha)
      simp [k,this]
    exact ⟨k,⟨by simp [k],r.agree (fun a ha => same a (by simp [ha]))⟩,
      fun a ha => (same a (by simp [ha])).trans (h a ha)⟩

def lastC (c s n : R) := c + (n-1)*s

theorem last_shift : ∀ c s n : R, lastC c s (1+n) = lastC (c+s) s n := by decide

theorem last_cons (c s : R) (e : V × V) (P : Edges V) :
    lastC c s (res (e::P)) = lastC (c+s) s (res P) := by
  have eq : res (e::P) = 1 + res P := res_app (P := [e]) (Q := P)
  rw [eq,last_shift]

@[simp] theorem last_single (c s : R) (e : V × V) : lastC c s (res [e]) = c := by
  have h : ∀ c s : R, lastC c s 1 = c := by decide
  exact h c s

def wt (i c : R) : Int := if c = i then 1 else -1

theorem colors3 : ∀ c s : R, s ≠ 0 →
    c ≠ c+s ∧ c ≠ c+s+s ∧ c+s ≠ c+s+s ∧ c+s-s = c := by decide

variable [DecidableEq V]

def pay (z u : V) (i c : R) : Int := if z = u then wt i c else 0

def score (f : Paint V) (i : R) (z : V) : Edges V → Int
  | [] => 0
  | (a,b)::G => pay z a i (f (a,b)) + pay z b i (f (a,b)) + score f i z G

theorem score_app (f : Paint V) (i : R) (z : V) (P Q : Edges V) :
    score f i z (P ++ Q) = score f i z P + score f i z Q := by
  induction P with
  | nil => simp [score]
  | cons e l ih => cases e; simp [score,ih,Int.add_assoc]

theorem score_perm (f : Paint V) (i : R) (z : V) (p : P.Perm Q) :
    score f i z P = score f i z Q := by
  induction p with
  | nil => rfl
  | cons e _ ih => cases e; simp [score,ih]
  | swap e a => cases e; cases a; simp only [score]; omega
  | trans _ _ h k => exact h.trans k

theorem score_head (j : Joins e u v) (h : f e = c) (i : R) (z : V) :
    score f i z (e::P) = pay z u i c + pay z v i c + score f i z P := by
  rcases j with rfl|rfl <;> simp only [score,h] <;> omega

theorem pair_nonpos (z u : V) (i : R) (h : s ≠ 0) :
    pay z u i c + pay z u i (c+s) ≤ 0 := by
  have := (colors3 c s h).1
  unfold pay wt
  split <;> grind

/-- All internal passages contribute nonpositively to the score
(twice a color count minus degree). This includes visits to an end. -/
theorem run_bound (p : Walk u v P) (r : Run f s c P) (n : P ≠ []) (k : s ≠ 0)
    (z : V) (i : R) :
    score f i z P ≤ pay z u i c + pay z v i (lastC c s (res P)) := by
  induction p generalizing c with
  | nil => contradiction
  | @step a b d e l j w ih =>
    rw [score_head j r.1]
    by_cases eq : l = []
    · subst l
      cases w
      simp [score]
    rw [last_cons]
    have := ih r.2 eq
    have := pair_nonpos (c := c) z b i k
    omega

/-- At vertices in H, the internal visits must each contain i. At
either endpoint in H the inward color must avoid i. -/
theorem tight_run (H : V → Prop) (i : R)
    (p : Walk u v P) (r : Run f s c P) (n : P ≠ []) (k : s ≠ 0)
    (full : ∀ z, H z → pay z u i c + pay z v i (lastC c s (res P)) <
      score f i z P + 2)
    (left : H u → i ≠ c+s)
    (right : H v → i ≠ lastC c s (res P) - s)
    (both : P.length = 1 → H u → H v → c = i) :
    ∀ e ∈ P, H e.1 → H e.2 → f e = i := by
  induction p generalizing c with
  | nil => contradiction
  | @step a b d e l j w ih =>
    have ends : H e.1 → H e.2 → H a ∧ H b := by
      rcases j with rfl|rfl <;> simp only <;> grind
    by_cases eq : l = []
    · subst l
      cases w
      intro t ht
      obtain rfl := List.mem_singleton.mp ht
      intro h g
      exact r.1.trans (both rfl (ends h g).1 (ends h g).2)
    have bd := run_bound w r.2 eq k b i
    simp only [last_cons] at full right
    have pair : H b → c = i ∨ c+s = i := by
      intro h
      have q := full b h
      rw [score_head j r.1] at q
      by_cases ci : c = i
      · exact .inl ci
      by_cases si : c+s = i
      · exact .inr si
      simp [pay,wt,ci,si] at q bd
      omega
    intro t ht
    rcases List.mem_cons.mp ht with rfl|ht
    · intro h g
      obtain ⟨ha,hb⟩ := ends h g
      exact r.1.trans ((pair hb).resolve_right (Ne.symm (left ha)))
    apply ih r.2 eq _ _ right _ t ht
    · intro z h
      have := full z h
      rw [score_head j r.1] at this
      have := pair_nonpos (c := c) z b i k
      omega
    · intro h
      have := pair h
      have := colors3 c s k
      grind
    · intro len hb hd
      obtain ⟨q,rfl⟩ := List.length_eq_one_iff.mp len
      have := right hd
      rw [last_single,(colors3 c s k).2.2.2] at this
      exact (pair hb).resolve_left (Ne.symm this)

#print axioms run_bound
#print axioms tight_run
end Splitting


namespace Splitting
open TrailResidues

def endCol (a : Word) := lastC a.c a.s a.r

/-- End scores at the two terminals. -/
def atU (t : Bool) (a b c d : Word) (i : R) : Int :=
  wt i a.c + wt i b.c + wt i (if t then endCol a else c.c) + wt i d.c

def atV (t : Bool) (a b c d : Word) (i : R) : Int :=
  wt i (if t then c.c else endCol a) + wt i (endCol b) + wt i (endCol c) + wt i (endCol d)

def Safe (i : R) (w : Word) (l r : Int) : Prop :=
  (-2 < l → i ≠ w.c + w.s) ∧ (-2 < r → i ≠ endCol w - w.s) ∧
  (w.r = 1 → -2 < l → -2 < r → w.c = i)

def Test (t : Bool) (a b c d : Word) : Prop :=
  a.s ≠ 0 ∧ b.s ≠ 0 ∧ c.s ≠ 0 ∧ d.s ≠ 0 ∧ excess [a,b,c,d] = true ∧
  ∀ i : R, let l := atU t a b c d i
           let r := atV t a b c d i
           l ≤ 0 ∧ r ≤ 0 ∧ Safe i a l (if t then l else r) ∧ Safe i b l r ∧
             Safe i c (if t then r else l) r ∧ Safe i d l r

local instance (i : R) (a : Word) (l r : Int) : Decidable (Safe i a l r) := by
  unfold Safe
  infer_instance
local instance (t : Bool) (a b c d : Word) : Decidable (Test t a b c d) := by
  unfold Test
  dsimp only
  infer_instance

set_option maxRecDepth 4000 in
theorem tests :
    Test false ⟨0,0,1⟩ ⟨0,2,2⟩ ⟨0,0,1⟩ ⟨1,1,1⟩ ∧
    Test false ⟨0,0,1⟩ ⟨0,2,2⟩ ⟨2,0,1⟩ ⟨2,1,1⟩ ∧
    Test false ⟨1,1,2⟩ ⟨2,2,1⟩ ⟨0,0,1⟩ ⟨2,2,1⟩ ∧
    Test false ⟨1,1,2⟩ ⟨2,2,1⟩ ⟨1,0,1⟩ ⟨1,2,1⟩ ∧
    Test true ⟨2,0,1⟩ ⟨2,2,2⟩ ⟨2,0,2⟩ ⟨2,2,2⟩ := by
  decide

variable {V : Type} {u v : V} {P Q X Y G : Edges V} {a b c d : Word}
  {t : Bool} {f : Paint V}

def Match (t : Bool) (P Q X Y : Edges V) :=
  ∃ a b c d : Word, Test t a b c d ∧
    res P = a.r ∧ res Q = b.r ∧ res X = c.r ∧ res Y = d.r

theorem openMatch (h : Rows [res P,res Q,res X,res Y]) : Match false P Q X Y := by
  obtain ⟨h₁,h₂,h₃,h₄,_⟩ := tests
  rcases h with r|r|r|r
  · exact ⟨_,_,_,_,h₁,by simpa using r⟩
  · exact ⟨_,_,_,_,h₂,by simpa using r⟩
  · exact ⟨_,_,_,_,h₃,by simpa using r⟩
  · exact ⟨_,_,_,_,h₄,by simpa using r⟩

structure Routing (G : Edges V) (u v : V) (t : Bool) (P Q X Y : Edges V) : Prop where
  ne : u ≠ v
  perm : G.Perm (P ++ Q ++ X ++ Y)
  p : Walk u (if t then u else v) P
  q : Walk u v Q
  x : Walk (if t then v else u) v X
  y : Walk u v Y
  np : P ≠ []
  nq : Q ≠ []
  nx : X ≠ []
  ny : Y ≠ []

theorem route (h : Four G) : ∃ u v t P Q X Y, Routing G u v t P Q X Y ∧ Match t P Q X Y := by
  obtain ⟨u,v,P,Q,X,Y,n,p,h⟩ := h
  rcases h with ⟨i,j,k,l,r⟩|⟨i,j,k,l,r⟩
  · exact ⟨u,v,false,P,Q,X,Y,⟨n,p,i,j,k,l,i.nonempty n,j.nonempty n,k.nonempty n,
      l.nonempty n⟩,openMatch r⟩
  · have eq : res ([] : Edges V) = 0 := rfl
    have np : P ≠ [] := by intro e; simp [e,eq] at r
    have nx : X ≠ [] := by intro e; simp [e,eq] at r
    exact ⟨u,v,true,P,Q,X,Y,⟨n,p,i,j,k,l,np,j.nonempty n,nx,l.nonempty n⟩,
      _,_,_,_,tests.2.2.2.2,by simpa using r⟩

def Painted (f : Paint V) (a : Word) (P : Edges V) :=
  res P = a.r ∧ Run f a.s a.c P

theorem paintFour (n : (P ++ Q ++ X ++ Y).Nodup)
    (i : res P = a.r) (j : res Q = b.r) (k : res X = c.r) (l : res Y = d.r) :
    ∃ f : Paint V, Painted f a P ∧ Painted f b Q ∧ Painted f c X ∧ Painted f d Y := by
  simp only [List.append_assoc] at n
  have m := (List.nodup_append.mp n).2.1
  have s := (List.nodup_append.mp m).2.1
  have q := (List.nodup_append.mp s).2.1
  obtain ⟨f,y,_⟩ := paintMore (P := Y) (Q := []) (by simpa) (fun _ => 0) d.c d.s
  obtain ⟨g,x,gf⟩ := paintMore s f c.c c.s
  obtain ⟨h,w,hg⟩ := paintMore m g b.c b.s
  obtain ⟨u,r,uh⟩ := paintMore n h a.c a.s
  refine ⟨u,⟨i,r⟩,⟨j,w.agree (fun e he => uh e (by simp [he]))⟩,
    ⟨k,x.agree ?_⟩,l,y.agree ?_⟩
  · intro e he
    exact (uh e (by simp [he])).trans (hg e (by simp [he]))
  · intro e he
    exact (uh e (by simp [he])).trans ((hg e (by simp [he])).trans (gf e he))

#print axioms tests
#print axioms paintFour
end Splitting


namespace Splitting
open TrailResidues
variable {V : Type} [DecidableEq V] {u v z : V} {P Q X Y G : Edges V}
  {a b c d : Word} {t : Bool} {f : Paint V} {i : R}

def fees (u v : V) (a : Word) (i : R) (z : V) :=
  pay z u i a.c + pay z v i (endCol a)

def bill (u v : V) (t : Bool) (a b c d : Word) (i : R) (z : V) :=
  fees u (if t then u else v) a i z + fees u v b i z +
  fees (if t then v else u) v c i z + fees u v d i z

theorem totals (n : u ≠ v) (t : Bool) (a b c d : Word) (i : R) (z : V) :
    bill u v t a b c d i z =
      if z = u then atU t a b c d i else if z = v then atV t a b c d i else 0 := by
  by_cases h : z = u
  · subst z
    cases t <;> simp [bill,fees,pay,n,atU] <;> omega
  by_cases k : z = v
  · subst z
    cases t <;> simp [bill,fees,pay,h,atV] <;> omega
  cases t <;> simp [bill,fees,pay,h,k]

theorem Painted.bound (p : Painted f a P) (w : Walk u v P) (n : P ≠ [])
    (k : a.s ≠ 0) (i : R) (z : V) : score f i z P ≤ fees u v a i z := by
  simpa only [p.1,fees,endCol] using run_bound w p.2 n k z i

def TightAt (G : Edges V) (f : Paint V) (i : R) (z : V) := -2 < score f i z G

def Forced (G P : Edges V) (f : Paint V) (i : R) :=
  ∀ e ∈ P, TightAt G f i e.1 → TightAt G f i e.2 → f e = i

theorem Painted.force (p : Painted f a P) (w : Walk u v P) (n : P ≠ [])
    (k : a.s ≠ 0) {B : V → Int} (ok : Safe i a (B u) (B v))
    (bound : ∀ z, score f i z G ≤ B z)
    (fill : ∀ z, TightAt G f i z → fees u v a i z < score f i z P + 2) :
    Forced G P f i := by
  have high (z) (q : TightAt G f i z) : -2 < B z := Int.lt_of_lt_of_le q (bound z)
  apply tight_run (TightAt G f i) i w p.2 n k
  · simpa only [p.1,fees,endCol] using fill
  · exact fun h => ok.1 (high _ h)
  · rw [p.1]
    exact fun h => ok.2.1 (high _ h)
  · intro h l r
    apply ok.2.2 _ (high _ l) (high _ r)
    rw [← p.1,res,h]
    rfl

/-- At most half of any color at each vertex. If a color is within
less than two score units of equality at both ends, the edge has it. -/
def BalancedStrong (G : Edges V) (f : Paint V) :=
  ∀ i : R, (∀ z, score f i z G ≤ 0) ∧ Forced G G f i

theorem combineFour (r : Routing G u v t P Q X Y) (ok : Test t a b c d)
    (p : Painted f a P) (q : Painted f b Q) (x : Painted f c X) (y : Painted f d Y) :
    BalancedStrong G f := by
  intro i
  obtain ⟨ka,kb,kc,kd,_,ch⟩ := ok
  obtain ⟨lu,lv,oa,ob,oc,od⟩ := ch i
  let B := bill u v t a b c d i
  have bu : B u = atU t a b c d i := by simp [B,totals r.ne]
  have bv : B v = atV t a b c d i := by simp [B,totals r.ne,Ne.symm r.ne]
  have ub (z) : B z ≤ 0 := by
    unfold B
    rw [totals r.ne]
    split
    · exact lu
    split
    · exact lv
    · exact Int.le_refl _
  have eq (z) : score f i z G =
      score f i z P + score f i z Q + score f i z X + score f i z Y := by
    rw [score_perm f i z r.perm]
    simp only [score_app]
  have bounds (z : V) := And.intro (p.bound r.p r.np ka i z)
    (And.intro (q.bound r.q r.nq kb i z)
      (And.intro (x.bound r.x r.nx kc i z) (y.bound r.y r.ny kd i z)))
  have upper (z : V) : score f i z G ≤ B z := by
    rw [eq]
    unfold B bill
    have := bounds z
    omega
  have allfull (z : V) (h : TightAt G f i z) :
      fees u (if t then u else v) a i z < score f i z P + 2 ∧
      fees u v b i z < score f i z Q + 2 ∧
      fees (if t then v else u) v c i z < score f i z X + 2 ∧
      fees u v d i z < score f i z Y + 2 := by
    have le := ub z
    unfold B bill at le
    unfold TightAt at h
    rw [eq] at h
    have := bounds z
    omega
  have oa' : Safe i a (B u) (B (if t then u else v)) := by
    rw [apply_ite B,bu,bv]
    exact oa
  have ob' : Safe i b (B u) (B v) := by rw [bu,bv]; exact ob
  have oc' : Safe i c (B (if t then v else u)) (B v) := by
    rw [apply_ite B,bu,bv]
    exact oc
  have od' : Safe i d (B u) (B v) := by rw [bu,bv]; exact od
  refine ⟨fun z => Int.le_trans (upper z) (ub z),?_⟩
  intro e he
  have m := r.perm.mem_iff.mp he
  simp only [List.mem_append] at m
  rcases m with ((m|m)|m)|m
  · exact p.force r.p r.np ka oa' upper (fun z h => (allfull z h).1) e m
  · exact q.force r.q r.nq kb ob' upper (fun z h => (allfull z h).2.1) e m
  · exact x.force r.x r.nx kc oc' upper (fun z h => (allfull z h).2.2.1) e m
  · exact y.force r.y r.ny kd od' upper (fun z h => (allfull z h).2.2.2) e m

theorem paintRouting (r : Routing G u v t P Q X Y) (n : G.Nodup)
    (m : Match t P Q X Y) :
    ∃ f a b c d, Test t a b c d ∧ Painted f a P ∧ Painted f b Q ∧
      Painted f c X ∧ Painted f d Y ∧ BalancedStrong G f := by
  obtain ⟨a,b,c,d,h,i,j,k,l⟩ := m
  obtain ⟨f,p,q,x,y⟩ := paintFour (r.perm.nodup_iff.mp n) i j k l
  exact ⟨f,a,b,c,d,h,p,q,x,y,combineFour r h p q x y⟩

#print axioms paintRouting
end Splitting
