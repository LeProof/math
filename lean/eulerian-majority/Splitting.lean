import Std

/-!
A cut-preserving split for an arbitrary edge list. Use a list W of the other
free neighbors and a list P of protected neighbors, counting multiplicity.
The fixed free edge goes from z to x. The graph consists of this star and
an edge list F avoiding z. No finiteness assumption on the vertex type.

The conclusion writes the new cut as old cut + crossing(x,y) minus
crossing(z,x) and crossing(z,y), moving subtractions to the right.
A loop contributes zero, so loop deletion needs no special convention.
-/
namespace Splitting
variable {V : Type}
abbrev Shore (V : Type) := V → Bool
abbrev Edges (V : Type) := List (V × V)

def Sep (T S : Shore V) : Prop :=
  (∃ a, T a = true ∧ S a = true) ∧ (∃ b, T b = true ∧ S b = false)

def inter (A B : Shore V) : Shore V := fun u => A u && B u
def union (A B : Shore V) : Shore V := fun u => A u || B u
def diff (A B : Shore V) : Shore V := fun u => A u && !B u

def cross (S : Shore V) (a b : V) : Nat := if S a = S b then 0 else 1

def cut (S : Shore V) : Edges V → Nat
  | [] => 0
  | (a,b)::l => cross S a b + cut S l

def star (z : V) (W : List V) : Edges V := W.map (fun u => (z,u))

theorem cut_add (S : Shore V) (l m : Edges V) :
    cut S (l ++ m) = cut S l + cut S m := by
  induction l with
  | nil => simp [cut]
  | cons ab l ih => cases ab; simp [cut, ih, Nat.add_assoc]

theorem submod (A B : Shore V) (E : Edges V) :
    cut (inter A B) E + cut (union A B) E ≤ cut A E + cut B E := by
  induction E with
  | nil => simp [cut]
  | cons ab E ih =>
    obtain ⟨a,b⟩ := ab
    have hh : cross (inter A B) a b + cross (union A B) a b ≤
        cross A a b + cross B a b := by
      cases h : A a <;> cases k : A b <;> cases m : B a <;> cases n : B b <;>
        simp [cross, inter, union, h, k, m, n]
    simp only [cut]
    omega

theorem posimod (A B : Shore V) (E : Edges V) :
    cut (diff A B) E + cut (diff B A) E ≤ cut A E + cut B E := by
  induction E with
  | nil => simp [cut]
  | cons ab E ih =>
    obtain ⟨a,b⟩ := ab
    have hh : cross (diff A B) a b + cross (diff B A) a b ≤
        cross A a b + cross B a b := by
      cases h : A a <;> cases k : A b <;> cases m : B a <;> cases n : B b <;>
        simp [cross, diff, h, k, m, n]
    simp only [cut]
    omega

theorem sep_crossing {A B T : Shore V} (p : Sep T A) (q : Sep T B) :
    (Sep T (inter A B) ∧ Sep T (union A B)) ∨
    (Sep T (diff A B) ∧ Sep T (diff B A)) := by
  obtain ⟨⟨a,ta,aa⟩,⟨b,tb,ab⟩⟩ := p
  obtain ⟨⟨c,tc,bc⟩,⟨d,td,bd⟩⟩ := q
  by_cases hi : ∃ u, T u = true ∧ inter A B u = true
  · by_cases ho : ∃ u, T u = true ∧ union A B u = false
    · exact .inl ⟨⟨hi,b,tb,by simp [inter,ab]⟩,⟨⟨a,ta,by simp [union,aa]⟩,ho⟩⟩
    · right
      have ad : A d = true := by
        cases h : A d
        · exact False.elim (ho ⟨d,td,by simp [union,h,bd]⟩)
        · rfl
      have bb : B b = true := by
        cases h : B b
        · exact False.elim (ho ⟨b,tb,by simp [union,ab,h]⟩)
        · rfl
      exact ⟨⟨⟨d,td,by simp [diff,ad,bd]⟩,b,tb,by simp [diff,ab]⟩,
             ⟨⟨b,tb,by simp [diff,ab,bb]⟩,d,td,by simp [diff,bd]⟩⟩
  · right
    have ba : B a = false := by
      cases h : B a
      · rfl
      · exact False.elim (hi ⟨a,ta,by simp [inter,aa,h]⟩)
    have ac : A c = false := by
      cases h : A c
      · rfl
      · exact False.elim (hi ⟨c,tc,by simp [inter,h,bc]⟩)
    exact ⟨⟨⟨a,ta,by simp [diff,aa,ba]⟩,b,tb,by simp [diff,ab]⟩,
           ⟨⟨c,tc,by simp [diff,ac,bc]⟩,d,td,by simp [diff,bd]⟩⟩

def Tight (T : Shore V) (z x : V) (E : Edges V) (S : Shore V) : Prop :=
  S z = false ∧ S x = true ∧ Sep T S ∧ cut S E = 4

theorem combine {A B T : Shore V} {z x : V} {L : Edges V}
    (large : ∀ S, Sep T S → 4 ≤ cut S ((z,x)::L))
    (p : Tight T z x ((z,x)::L) A) (q : Tight T z x ((z,x)::L) B) :
    Tight T z x ((z,x)::L) (union A B) := by
  obtain ⟨az,ax,pa,ca⟩ := p
  obtain ⟨bz,bx,pb,cb⟩ := q
  rcases sep_crossing pa pb with ⟨hi,hu⟩|⟨hab,hba⟩
  · have := submod A B ((z,x)::L)
    refine ⟨by simp [union,az,bz], by simp [union,ax], hu, ?_⟩
    have := large (inter A B) hi
    have := large (union A B) hu
    omega
  · have ia := large (diff A B) hab
    have ib := large (diff B A) hba
    simp only [cut, cross, diff, az, ax, bz, bx] at ca cb ia ib
    have := posimod A B L
    simp at ca cb ia ib
    omega

theorem cover {T : Shore V} {z x : V} {E : Edges V}
    (large : ∀ S, Sep T S → 4 ≤ cut S ((z,x)::E)) (W : List V)
    (one : ∀ y ∈ W, ∃ S, Tight T z x ((z,x)::E) S ∧ S y = true)
    (init : ∃ S, Tight T z x ((z,x)::E) S) :
    ∃ S, Tight T z x ((z,x)::E) S ∧ ∀ y ∈ W, S y = true := by
  induction W with
  | nil => exact ⟨init.choose,init.choose_spec,by simp⟩
  | cons y W ih =>
    obtain ⟨A,ha,ay⟩ := one y (by simp)
    obtain ⟨B,hb,bs⟩ := ih (fun u h => one u (List.mem_cons_of_mem y h))
    refine ⟨union A B,combine large ha hb,?_⟩
    intro u h
    rcases List.mem_cons.mp h with h|h
    · simp [union,h,ay]
    · simp [union,bs u h]

theorem star_out {S : Shore V} {z : V} {W : List V}
    (sz : S z = false) (inW : ∀ w ∈ W, S w = true) :
    cut S (star z W) = W.length := by
  induction W with
  | nil => rfl
  | cons a W ih =>
    have tail := ih (fun w h => inW w (List.mem_cons_of_mem a h))
    have ha := inW a (by simp)
    change cross S z a + cut S (star z W) = _
    simp [cross,sz,ha,tail,Nat.add_comm]

theorem star_in {S : Shore V} {z : V} {W : List V}
    (sz : S z = true) (inW : ∀ w ∈ W, S w = true) :
    cut S (star z W) = 0 := by
  induction W with
  | nil => rfl
  | cons a W ih =>
    have tail := ih (fun w h => inW w (List.mem_cons_of_mem a h))
    have ha := inW a (by simp)
    change cross S z a + cut S (star z W) = _
    simp [cross,sz,ha,tail]

theorem cut_eq {S R : Shore V} {E : Edges V}
    (eq : ∀ ab ∈ E, S ab.1 = R ab.1 ∧ S ab.2 = R ab.2) :
    cut S E = cut R E := by
  induction E with
  | nil => rfl
  | cons ab E ih =>
    obtain ⟨a,b⟩ := ab
    have tail := ih (fun p h => eq p (List.mem_cons_of_mem _ h))
    have hh := eq (a,b) (by simp)
    simp only at hh
    simp [cut,cross,tail,hh.1,hh.2]

def flip (S : Shore V) : Shore V := fun a => !S a

theorem cut_flip (S : Shore V) (E : Edges V) : cut (flip S) E = cut S E := by
  induction E with
  | nil => rfl
  | cons ab E ih =>
    obtain ⟨a,b⟩ := ab
    simp [cut,ih,cross,flip]

theorem loss {S T : Shore V} {z x y : V} {E : Edges V}
    (sep : Sep T S) (large : 4 ≤ cut S E) (even : cut S E % 2 = 0)
    (bad : ¬ (4 + cross S z x + cross S z y ≤ cut S E + cross S x y)) :
    ∃ R, Tight T z x E R ∧ R y = true := by
  have h : cut S E = 4 ∧ S x = !S z ∧ S y = !S z := by
    cases a : S z <;> cases b : S x <;> cases c : S y <;>
      simp [cross,a,b,c] at bad ⊢ <;> omega
  obtain ⟨size,hx,hy⟩ := h
  cases az : S z with
  | false =>
    exact ⟨S,⟨az,by simp [hx,az],sep,size⟩,by simp [hy,az]⟩
  | true =>
    obtain ⟨⟨a,ta,sa⟩,⟨b,tb,sb⟩⟩ := sep
    have s : Sep T (flip S) :=
      ⟨⟨b,tb,by simp [flip,sb]⟩,⟨a,ta,by simp [flip,sa]⟩⟩
    exact ⟨flip S,⟨by simp [flip,az],by simp [flip,hx,az],s,
      by rw [cut_flip,size]⟩,by simp [flip,hy,az]⟩

/-- E has the fixed edge, a list of free incidences, at most one protected
incidence, and all remaining edges avoiding z. The alternatives in regime
are D ≥ 6 with ≤ 1 protected or D ≥ 2 at a nonterminal with none protected. -/
theorem partner {T : Shore V} {z x : V} (W P : List V) (F : Edges V)
    (away : ∀ e ∈ F, e.1 ≠ z ∧ e.2 ≠ z)
    (regime : (6 ≤ 1 + W.length + P.length ∧ P.length ≤ 1) ∨
              (T z = false ∧ P = [] ∧ 2 ≤ 1 + W.length))
    (even : ∀ S, cut S ((z,x)::(star z W ++ star z P ++ F)) % 2 = 0)
    (large : ∀ S, Sep T S → 4 ≤ cut S ((z,x)::(star z W ++ star z P ++ F))) :
    ∃ y ∈ W, ∀ S, Sep T S →
      4 + cross S z x + cross S z y ≤
        cut S ((z,x)::(star z W ++ star z P ++ F)) + cross S x y := by
  classical
  let E := (z,x)::(star z W ++ star z P ++ F)
  apply Classical.byContradiction
  intro no
  have one : ∀ y ∈ W, ∃ S, Tight T z x E S ∧ S y = true := by
    intro y hy
    apply Classical.byContradiction
    intro noSet
    apply no
    refine ⟨y,hy,?_⟩
    intro S hS
    apply Classical.byContradiction
    intro bad
    exact noSet (loss hS (large S hS) (even S) bad)
  have nonempty : ∃ y, y ∈ W := by
    cases W with
    | nil => simp at regime
             omega
    | cons a l => exact ⟨a,by simp⟩
  obtain ⟨y,hy⟩ := nonempty
  obtain ⟨S0,h0,_⟩ := one y hy
  obtain ⟨S,⟨sz,sx,sp,bound⟩,inside⟩ := cover large W one ⟨S0,h0⟩
  change cut S E = 4 at bound
  have cw := star_out sz inside
  simp [E,cut,cut_add,cross,sz,sx,cw] at bound
  rcases regime with h|⟨tz,hp,_⟩
  · omega
  · let R : Shore V := fun u => if u = z then true else S u
    have rz : R z = true := by simp [R]
    have rx : R x = true := by simp [R,sx]
    have rwc : cut R (star z W) = 0 := by
      apply star_in rz
      intro w hw
      simp [R,inside w hw]
    have rf : cut R F = cut S F := by
      apply cut_eq
      intro e he
      obtain ⟨a,b⟩ := away e he
      simp [R,a,b]
    obtain ⟨⟨a,ta,sa⟩,⟨b,tb,sb⟩⟩ := sp
    have bz : b ≠ z := by
      intro he
      simp [he,tz] at tb
    have sepR : Sep T R :=
      ⟨⟨a,ta,by simp [R,sa]⟩,⟨b,tb,by simp [R,bz,sb]⟩⟩
    have size := large R sepR
    have nil : star z P = [] := by simp [hp,star]
    simp [nil,cut,cut_add,cross,rz,rx,rwc,rf] at size
    omega

#print axioms partner
end Splitting
