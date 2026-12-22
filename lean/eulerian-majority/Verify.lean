import Root

/-!
Independent statement check for Splitting.equitable_majority.
All numbers in the conclusion of adjacency_equity are determined by
adjacency and one symmetric coloring. Failures are computed from all
three counts at every vertex. We also deduce their independence.
-/
namespace Splitting

#print axioms match_tone
#print axioms open_size
#print axioms equitable_two
#print axioms three_visits
#print axioms equitable_majority

variable {V : Type} {U : List V} {G : Edges V}

private theorem sum_degrees [DecidableEq V] (u : Universe U) (o : Opened G) :
    (U.map fun x => deg x G).sum = 2 * G.length := by
  rw [← handshake u o, total]
  congr 1
  apply List.map_congr_left
  intro x _
  unfold exits
  rw [List.filter_eq_self.mpr (by simp [noneIn]),neighbors_length o]

private theorem sum_hits [DecidableEq V] (u : Universe U) (o : Opened G)
    (f : Paint V) (i : Fin 3) :
    (U.map fun x => ((G.filter (incident x)).map f).count i).sum =
    2 * (G.map f).count i := by
  let p : V × V → Bool := (fun j => j == i) ∘ f
  have op : Opened (G.filter p) := fun e he => o e (List.mem_filter.mp he).1
  rw [List.count_eq_countP (l := G.map f),List.countP_map,List.countP_eq_length_filter,
      ← sum_degrees u op]
  congr 1
  apply List.map_congr_left
  intro x _
  rw [← star_size op, List.count_eq_countP, List.countP_map, List.countP_eq_length_filter,
      List.filter_filter, List.filter_filter]
  simp only [p,Bool.and_comm]

/-- Number of classes strictly larger than the floor. -/
def larger (m : Nat) (C : Fin 3 → Nat) :=
  ([0,1,2] : List (Fin 3)).countP fun i => decide (m / 3 < C i)

private theorem count_larger (m : Nat) (C : Fin 3 → Nat)
    (sumC : C 0 + C 1 + C 2 = m)
    (eq : ∀ i, C i = m / 3 ∨ C i = m / 3 + 1) : larger m C = m % 3 := by
  have a := eq 0
  have b := eq 1
  have c := eq 2
  simp only [larger,List.countP_cons,List.countP_nil,decide_eq_true_eq]
  split <;> split <;> split <;> omega

def valency (U : List V) (A : V → V → Bool) (x : V) :=
  (U.filter (A x)).length

def hits (U : List V) (A : V → V → Bool) (g : V → V → Fin 3) (x : V) (i : Fin 3) :=
  ((U.filter (A x)).map (g x)).count i

def failures (U : List V) (A : V → V → Bool) (g : V → V → Fin 3) :=
  U.filter fun x => decide (∃ i : Fin 3, valency U A x < 2 * hits U A g x i)

def lowCount (U : List V) (A : V → V → Bool) :=
  (U.filter fun x => decide (valency U A x = 2)).length

variable {A : V → V → Bool} {g : V → V → Fin 3}

/-- For a failing vertex of degree two, the color seen on any one of
its edges occurs twice. This argument uses only the adjacency counts. -/
private theorem doubled {x y : V} (full : ∀ z, z ∈ U)
    (hx : x ∈ failures U A g) (d : valency U A x = 2) (xy : A x y = true) :
    hits U A g x (g x y) = 2 := by
  obtain ⟨i,hi⟩ := of_decide_eq_true (List.mem_filter.mp hx).2
  let L := (U.filter (A x)).map (g x)
  have len : L.length = 2 := by rw [List.length_map]; exact d
  have bound : L.count i ≤ L.length := List.count_le_length
  change valency U A x < 2 * L.count i at hi
  have same : L.count i = L.length := by omega
  have mem : g x y ∈ L := List.mem_map.mpr ⟨y,List.mem_filter.mpr ⟨full y,xy⟩,rfl⟩
  have eq := List.count_eq_length.mp same _ mem
  rw [← eq]
  exact same.trans len

/-- The target after clearing the factor two and moving all subtractions
to the other side. -/
def edgeBound (U : List V) (A : V → V → Bool) (g : V → V → Fin 3) :=
  ∀ x y, A x y = true → ∀ i : Fin 3,
    2 * (hits U A g x i + hits U A g y i) + 2 ≤
      valency U A x + valency U A y + 4 * (if g x y = i then 1 else 0)

theorem failures_independent (full : ∀ z, z ∈ U) (sym : ∀ x y, A x y = A y x)
    (sg : ∀ x y, g x y = g y x) (p : edgeBound U A g)
    (low : ∀ x ∈ failures U A g, valency U A x = 2) :
    ∀ x ∈ failures U A g, ∀ y ∈ failures U A g, A x y = false := by
  intro x hx y hy
  cases a : A x y with
  | false => rfl
  | true =>
    have left := doubled full hx (low x hx) a
    have right := doubled full hy (low y hy) ((sym y x).trans a)
    rw [sg y x] at right
    have := p x y a (g x y)
    rw [if_pos rfl,low x hx,low y hy,left,right] at this
    omega

/-- Transfer the doubled open-neighborhood conclusion on an arbitrary ID. -/
private theorem stars [DecidableEq V] (s : Simple G) (f : Paint V) {e : V × V}
    (he : e ∈ G) (i : Fin 3)
    (p : 2 * ((others G e).map f).count i ≤ (others G e).length) :
    2 * (((G.filter (incident e.1)).map f).count i +
         ((G.filter (incident e.2)).map f).count i) + 2 ≤
      deg e.1 G + deg e.2 G + 4 * (if f e = i then 1 else 0) := by
  have len := open_size s he
  have k := ((separate s he).map f).count_eq i
  simp only [List.map_cons,List.map_append,List.count_append,List.count_cons,beq_iff_eq] at k
  omega

/-- The conclusion mentions no oriented IDs, choice of edge representative,
auxiliary covering list or supplied edge count. The two sums count both
directions for every undirected edge. The last clause includes the case m=0. -/
theorem adjacency_equity (U : List V) (A : V → V → Bool)
    (n : U.Nodup) (full : ∀ x, x ∈ U) (loop : ∀ x, A x x = false)
    (sym : ∀ x y, A x y = A y x) (conn : ∀ x y, Reach A x y)
    (even : ∀ x, (U.filter (A x)).length % 2 = 0) :
    ∃ (g : V → V → Fin 3) (m : Nat) (C : Fin 3 → Nat),
      (∀ x y, g x y = g y x) ∧ edgeBound U A g ∧
      (U.map (valency U A)).sum = 2 * m ∧
      (∀ i, (U.map fun x => hits U A g x i).sum = 2 * C i) ∧
      C 0 + C 1 + C 2 = m ∧
      (∀ i, C i = m / 3 ∨ C i = m / 3 + 1) ∧
      larger m C = m % 3 ∧
      (failures U A g).Nodup ∧ (failures U A g).length ≤ m % 3 ∧
      (∀ x ∈ failures U A g, valency U A x = 2) ∧
      (∀ x ∈ failures U A g, ∀ y ∈ failures U A g, A x y = false) ∧
      (lowCount U A ≤ 3 → (m ≠ 7 ∨ lowCount U A ≠ 3) → failures U A g = []) := by
  classical
  have u : Universe U := ⟨n,full⟩
  obtain ⟨G,s,rep⟩ := represent n loop sym
  have edge (x y) : ((x,y) ∈ G ∨ (y,x) ∈ G) ↔ A x y = true := by
    simpa only [full,true_and] using rep x y
  have c := conn_reach conn (fun x y => (edge x y).mpr)
  have perm (x) : (U.filter (A x)).Perm (neighbors x G) := by
    rw [List.perm_iff_count]
    intro y
    rw [(n.sublist List.filter_sublist).count,
        (List.nodup_cons.mp (distinct_neighbors s x)).2.count]
    simp [full,mem_neighbors,edge]
  have degree (x) : valency U A x = deg x G :=
    (perm x).length_eq.trans (neighbors_length s.op x)
  have numLow : lowCount U A = size U (twos G) := by
    unfold lowCount size twos
    simp only [degree]
  obtain ⟨f,op,classes,L,len,empty,low,bal⟩ :=
    equitable_majority u s c (fun x => by rw [← degree]; exact even x)
  let g := colorOf G f
  have sg : ∀ x y, g x y = g y x := color_symm s f
  have agree : ∀ e ∈ G, g e.1 e.2 = f e := by
    rintro ⟨a,b⟩ h
    simp [g,colorOf,h]
  have count (x i) : hits U A g x i = ((G.filter (incident x)).map f).count i := by
    unfold hits
    rw [((perm x).map (g x)).count_eq,neighbor_colors sg agree]
  have strong : edgeBound U A g := by
    intro x y xy i
    rw [count,count,degree,degree]
    rcases (edge x y).mpr xy with h|h
    · rw [show g x y = f (x,y) from agree _ h]
      exact stars s f h i (op _ h i)
    · rw [sg x y,show g y x = f (y,x) from agree _ h]
      rw [Nat.add_comm _ (((G.filter (incident y)).map f).count i),Nat.add_comm (deg x G)]
      exact stars s f h i (op _ h i)
  let C := fun i : Fin 3 => (G.map f).count i
  have sumC : C 0 + C 1 + C 2 = G.length :=
    (class_counts (G.map f)).trans (List.length_map f)
  have nd : (failures U A g).Nodup := n.sublist List.filter_sublist
  have sub : ∀ x ∈ failures U A g, x ∈ L := by
    intro x hx
    obtain ⟨i,hi⟩ := of_decide_eq_true (List.mem_filter.mp hx).2
    rw [degree,count] at hi
    exact Classical.byContradiction fun k => Nat.not_le_of_gt hi (bal x k i)
  have short := length_mono nd sub
  have two : ∀ x ∈ failures U A g, valency U A x = 2 :=
    fun x hx => (degree x).trans (low x (sub x hx))
  refine ⟨g,G.length,C,sg,strong,?_,?_,sumC,classes,count_larger _ C sumC classes,
    nd,Nat.le_trans short len,two,failures_independent full sym sg strong two,?_⟩
  · rw [show valency U A = fun x => deg x G from funext degree]
    exact sum_degrees u s.op
  · intro i
    simp only [count]
    exact sum_hits u s.op f i
  · rw [numLow]
    intro few ex
    rw [empty few ex] at short
    exact List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero short)

#print axioms failures_independent
#print axioms adjacency_equity
end Splitting
