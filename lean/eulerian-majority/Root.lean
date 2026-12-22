import Exceptions

namespace Splitting
variable {V : Type} [DecidableEq V] {G : Edges V} {U : List V}

theorem low_witness (few : 0 < size U (twos G)) : ∃ x, deg x G = 2 := by
  obtain ⟨x,m⟩ := List.exists_mem_of_ne_nil _ (List.length_pos_iff.mp few)
  have := (List.mem_filter.mp m).2
  exact ⟨x,by simpa [twos] using this⟩

theorem low_pair (u : Universe U) (h : Simple G) (many : 4 ≤ size U (twos G)) :
    ∃ x y, deg x G = 2 ∧ deg y G = 2 ∧ Apart G x y := by
  obtain ⟨x,d⟩ := low_witness (show 0 < size U (twos G) by omega)
  apply Classical.byContradiction
  intro no
  have sub : ∀ y ∈ U.filter (twos G), y ∈ x::neighbors x G := by
    intro y my
    have t := (List.mem_filter.mp my).2
    simp [twos] at t
    have k : ¬ Apart G x y := fun a => no ⟨x,y,d,t,a⟩
    simp only [List.mem_cons,mem_neighbors]
    unfold Apart at k
    grind
  have le := length_mono (u.nod.sublist List.filter_sublist) sub
  rw [List.length_cons,neighbors_length h.op,d] at le
  unfold size at many
  omega

theorem positive (h : Simple G) (c : Connected G) (ev : AllEven G) (n : G ≠ []) (x : V) :
    2 ≤ deg x G := by
  obtain ⟨e,m⟩ := List.exists_mem_of_ne_nil G n
  have k := h.op e m
  by_cases a : e.1 = x
  · have b : e.2 ≠ x := by grind
    exact cut_min c ev (A := point x) (x := x) (y := e.2) (by simp [point]) (by simp [point,b])
  · exact cut_min c ev (A := point x) (x := x) (y := e.1) (by simp [point]) (by simp [point,a])

theorem size_all (u : Universe U) (h : Simple G) (x : V) : deg x G + 1 ≤ U.length := by
  have le := length_mono (distinct_neighbors h x) (U := U) (fun y _ => u.full y)
  rwa [List.length_cons,neighbors_length h.op] at le

theorem handshake (u : Universe U) (h : Opened G) :
    total U (noneIn V) G = 2 * G.length := by
  induction G with
  | nil => rw [total_empty]; rfl
  | cons e G ih =>
    obtain ⟨a,b⟩ := e
    obtain ⟨n,k⟩ := opened_cons.mp h
    rw [total_edge _ _ n,ih k,u.nod.count,u.nod.count]
    simp [noneIn,u.full]
    omega

theorem count_two_four (h : Opened G) (d : ∀ x, deg x G = 2 ∨ deg x G = 4) (U : List V) :
    total U (noneIn V) G = 4 * size U (high G) + 2 * size U (twos G) := by
  induction U with
  | nil => rfl
  | cons x U ih =>
    change exits (noneIn V) (neighbors x G) + total U (noneIn V) G = _
    have eq : exits (noneIn V) (neighbors x G) = deg x G := by
      unfold exits
      rw [List.filter_eq_self.mpr (by simp [noneIn])]
      exact neighbors_length h x
    rw [eq,ih]
    unfold size
    rw [List.filter_cons,List.filter_cons (p := twos G)]
    rcases d x with k|k <;> simp [high,twos,k] <;> omega

/-- If the graph is small on both counts and its edge count is not
divisible by three, the counts force 2 high and 3 low, hence seven edges. -/
theorem small (u : Universe U) (h : Simple G) (c : Connected G) (ev : AllEven G)
    (m : G.length % 3 ≠ 0) (s : size U (high G) ≤ 3) (l : size U (twos G) ≤ 3) :
    G.length = 7 ∧ size U (twos G) = 3 := by
  have n : G ≠ [] := by intro e; simp [e] at m
  have pos := positive h c ev n
  have flip_eq : flip (high G) = twos G := by
    funext x
    have := pos x
    have : deg x G % 2 = 0 := ev _
    apply Bool.eq_iff_iff.mpr
    simp [flip,high,twos]
    omega
  have len : size U (high G) + size U (twos G) = U.length := by
    rw [← flip_eq]
    exact exits_split _ _
  have d (x : V) : deg x G = 2 ∨ deg x G = 4 := by
    have := size_all u h x
    have := pos x
    have : deg x G % 2 = 0 := ev _
    omega
  have eq := count_two_four h.op d U
  rw [handshake u h.op] at eq
  have low : 2 * size U (high G) ≤ cut (high G) G := lower u h.op 2 (by
    intro x k
    have := inside_le u h k
    have := is_high.mp k
    have g := exits_split (high G) (neighbors x G)
    rw [neighbors_length h.op] at g
    omega)
  have le : cut (high G) G ≤ 2 * size U (twos G) := by
    rw [← flip_eq,← cut_flip (high G) G]
    exact upper u h.op 2 (fun _ => low_bound ev)
  by_cases empty : size U (high G) = 0
  · obtain ⟨e,_⟩ := List.exists_mem_of_ne_nil G n
    have := pos e.1
    have := size_all u h e.1
    omega
  have nonempty : U.filter (high G) ≠ [] := fun a => empty (List.length_eq_zero_iff.mpr a)
  obtain ⟨x,k⟩ := List.exists_mem_of_ne_nil _ nonempty
  have := is_high.mp (List.mem_filter.mp k).2
  have := size_all u h x
  omega

/-- The three-color strong majority theorem on arbitrary finite connected
simple undirected graphs of even degree, including the edgeless case.
A palette value i : Fin 3 represents the requested color i.val + 1. -/
theorem strong_majority (u : Universe U) (h : Simple G) (c : Connected G)
    (even : ∀ x, deg x G % 2 = 0) : ∃ f : Paint V, Strong G f := by
  have ev : AllEven G := even_cuts u h.op even
  by_cases zero : G.length % 3 = 0
  · exact zero_case h c ev zero
  by_cases l : size U (twos G) ≤ 3
  · by_cases s : size U (high G) ≤ 3
    · obtain ⟨m,k⟩ := small u h c ev zero s l
      obtain ⟨x,dx⟩ := low_witness (show 0 < size U (twos G) by omega)
      exact one_case h c ev (by omega) dx
    obtain ⟨f,p,_⟩ := few_twos u h c even (by omega) l zero
    exact ⟨f,p⟩
  obtain ⟨x,y,dx,dy,ap⟩ := low_pair u h (by omega)
  by_cases r : G.length % 3 = 1
  · exact one_case h c ev r dx
  · exact two_case h c ev (by omega) dx dy ap

#print axioms small
#print axioms strong_majority
end Splitting

/-! A second statement for a graph given just by symmetric adjacency. -/
namespace Splitting
open TrailResidues
variable {V : Type} {U W : List V} {G : Edges V} {A : V → V → Bool}
  {x y z : V}

inductive Reach (A : V → V → Bool) (x : V) : V → Prop
| refl : Reach A x x
| step {y z : V} : Reach A x y → A y z = true → Reach A x z

theorem addStar (s : Simple G) (k : Away x G)
    (n : W.Nodup) (m : x ∉ W) : Simple (star x W ++ G) := by
  have uniq : (star x W).Nodup := by
    clear m
    induction W with
    | nil => simp [star]
    | cons y W ih =>
      obtain ⟨q,t⟩ := List.nodup_cons.mp n
      change ((x,y)::star x W).Nodup
      exact List.nodup_cons.mpr ⟨by simp [star,q],ih t⟩
  refine ⟨opened_app.mpr ⟨opened_star.mpr m,s.op⟩,
    List.nodup_append.mpr ⟨uniq,s.ids,?_⟩,?_⟩
  · intro a ha b hb e
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp ha
    subst b
    exact (k _ hb).1 rfl
  · intro a ha hb
    rcases List.mem_append.mp ha with ha|ha
    · obtain ⟨u,hu,rfl⟩ := List.mem_map.mp ha
      rcases List.mem_append.mp hb with q|q
      · obtain ⟨b,r,e⟩ := List.mem_map.mp q
        simp at e
        exact m (e.2 ▸ r)
      · exact (k _ q).2 rfl
    · rcases List.mem_append.mp hb with q|q
      · obtain ⟨b,r,e⟩ := List.mem_map.mp q
        exact (k _ ha).2 (congrArg Prod.fst e.symm)
      · exact s.anti _ ha q

theorem represent (n : U.Nodup) (loop : ∀ u, A u u = false)
    (sym : ∀ u v, A u v = A v u) :
    ∃ G : Edges V, Simple G ∧ ∀ u v, ((u,v) ∈ G ∨ (v,u) ∈ G) ↔
      u ∈ U ∧ v ∈ U ∧ A u v = true := by
  induction U with
  | nil =>
    exact ⟨[],⟨by simp [Opened],by simp,by simp⟩,by simp⟩
  | cons x U ih =>
    obtain ⟨m,r⟩ := List.nodup_cons.mp n
    obtain ⟨G,s,h⟩ := ih r
    have k : Away x G := by
      rintro ⟨a,b⟩ p
      have q := (h a b).mp (.inl p)
      simp only
      grind
    refine ⟨_,addStar (W := U.filter (A x)) s k (r.sublist List.filter_sublist)
      (by simp [m]),?_⟩
    intro a b
    have mm (i j : V) : (i,j) ∈ star x (U.filter (A x)) ↔
        i = x ∧ j ∈ U ∧ A x j = true := by simp [star]; grind
    simp only [List.mem_append,mm,List.mem_cons]
    have := h a b
    have := sym a b
    have := loop x
    grind

theorem zero_across (S : Shore V) (h : cut S G = 0) (m : (x,y) ∈ G) : S x = S y := by
  induction G with
  | nil => simp at m
  | cons e G ih =>
    obtain ⟨a,b⟩ := e
    rw [cut] at h
    rcases List.mem_cons.mp m with k|k
    · cases k
      unfold cross at h
      split at h <;> first | assumption | omega
    · exact ih (by omega) k

theorem conn_reach (r : ∀ x y, Reach A x y)
    (h : ∀ x y, A x y = true → (x,y) ∈ G ∨ (y,x) ∈ G) : Connected G := by
  intro S k a b
  induction r a b with
  | refl => rfl
  | @step u v _ e ih =>
    apply ih.trans
    rcases h u v e with m|m
    · exact zero_across S k m
    · exact (zero_across S k m).symm

variable [DecidableEq V] {f : Paint V}

def colorOf (G : Edges V) (f : Paint V) (x y : V) : Fin 3 :=
  if (x,y) ∈ G then f (x,y) else if (y,x) ∈ G then f (y,x) else 0

theorem color_symm (h : Simple G) (f : Paint V) (x y : V) :
    colorOf G f x y = colorOf G f y x := by
  by_cases e : (x,y) ∈ G
  · have m : (y,x) ∉ G := h.anti _ e
    simp [colorOf,e,m]
  · simp [colorOf,e]

theorem neighbor_colors {g : V → V → Fin 3} (sym : ∀ a b, g a b = g b a)
    (agree : ∀ e ∈ G, g e.1 e.2 = f e) (z : V) :
    (neighbors z G).map (g z) = (G.filter (incident z)).map f := by
  induction G with
  | nil => rfl
  | cons e G ih =>
    obtain ⟨a,b⟩ := e
    have hh : g a b = f (a,b) := agree (a,b) (by simp)
    have t := ih (fun e he => agree e (by simp [he]))
    by_cases e : a = z
    · subst a
      simp [neighbors,incident,t,hh]
    by_cases k : b = z
    · subst b
      simp [neighbors,incident,e,t,sym z a,hh]
    simp [neighbors,incident,e,k,t]

theorem incidence_form (h : Simple G) (p : Strong G f) (e : V × V) (m : e ∈ G) (i : Fin 3) :
    ((G.filter (incident e.1)).map f).count i + ((G.filter (incident e.2)).map f).count i -
      2 * (if f e = i then 1 else 0) ≤ (deg e.1 G + deg e.2 G - 2) / 2 := by
  have q := ((separate h m).map f).count_eq i
  simp only [List.map_cons,List.map_append,List.count_append,List.count_cons,beq_iff_eq] at q
  have := p e m i
  omega

omit [DecidableEq V] in
/-- Target in the adjacency formulation. The vertex type has an explicit
finite enumeration. Each neighbor contributes one entry. -/
theorem conjecture (U : List V) (A : V → V → Bool)
    (n : U.Nodup) (full : ∀ x, x ∈ U) (loop : ∀ x, A x x = false)
    (sym : ∀ x y, A x y = A y x) (conn : ∀ x y, Reach A x y)
    (even : ∀ x, (U.filter (A x)).length % 2 = 0) :
    ∃ g : V → V → Fin 3, (∀ x y, g x y = g y x) ∧
      ∀ x y, A x y = true → ∀ i : Fin 3,
        ((U.filter (A x)).map (g x)).count i + ((U.filter (A y)).map (g y)).count i -
          2 * (if g x y = i then 1 else 0) ≤
            ((U.filter (A x)).length + (U.filter (A y)).length - 2) / 2 := by
  classical
  obtain ⟨G,h,b⟩ := represent n loop sym
  have rep (x y) : (x,y) ∈ G ∨ (y,x) ∈ G ↔ A x y = true := by
    simpa only [full,true_and] using b x y
  have c := conn_reach conn (fun x y => (rep x y).mpr)
  have perms (x) : (U.filter (A x)).Perm (neighbors x G) := by
    rw [List.perm_iff_count]
    intro y
    rw [(n.sublist List.filter_sublist).count,(List.nodup_cons.mp
      (distinct_neighbors h x)).2.count]
    simp [full,mem_neighbors,rep]
  have lengths (x) := (perms x).length_eq.trans (neighbors_length h.op x)
  obtain ⟨f,p⟩ := strong_majority ⟨n,full⟩ h c (fun x => by rw [← lengths]; exact even x)
  let g := colorOf G f
  have gs := color_symm h f
  have agree : ∀ e ∈ G, g e.1 e.2 = f e := by
    rintro ⟨x,y⟩ m
    simp [g,colorOf,m]
  have counts (x i) : ((U.filter (A x)).map (g x)).count i =
      ((G.filter (incident x)).map f).count i := by
    rw [((perms x).map _).count_eq,neighbor_colors gs agree]
  refine ⟨g,gs,?_⟩
  intro x y a i
  rw [counts,counts,lengths,lengths]
  rcases (rep x y).mpr a with e|e
  · rw [show g x y = f (x,y) from agree _ e]
    exact incidence_form h p _ e i
  · rw [show g x y = f (y,x) from (gs x y).trans (agree _ e)]
    rw [Nat.add_comm _ (((G.filter (incident y)).map f).count i),Nat.add_comm (deg x G)]
    exact incidence_form h p _ e i

#print axioms conjecture
end Splitting

/-! Equitable color classes and few exceptions to vertex balance.
This supplement adapts zero_case, one_case and two_case from Euler and Exceptions.
The selection of the two endpoints and the proof of their independence are new here.
-/
namespace Splitting
open TrailResidues

variable {V : Type} [DecidableEq V] {G P Q D : Edges V} {U : List V}
  {x y z : V} {f : Paint V} {b : Nat}

/-- A list of at most b degree-two vertices covers all failures of vertex balance. -/
def Outcome (G : Edges V) (b : Nat) :=
  ∃ f : Paint V, Strong G f ∧ Spread G f ∧
    ∃ L : List V, L.length ≤ b ∧ (∀ x ∈ L, deg x G = 2) ∧
      ∀ z, z ∉ L → ∀ i : R, 2 * ((G.filter (incident z)).map f).count i ≤ deg z G

theorem done_balanced (p : Strong G f) (q : Spread G f) (d : Balanced G f) :
    Outcome G b :=
  ⟨f,p,q,[],Nat.zero_le _,by simp,fun z _ => d z⟩

theorem balanced_at (h : Opened G) (z : V) (caps : ∀ i, score f i z G ≤ 0) :
    ∀ i, 2 * ((G.filter (incident z)).map f).count i ≤ deg z G := by
  intro i
  have k := caps i
  rw [score_eq h] at k
  omega

omit [DecidableEq V] in
theorem single_spread (p : G.Perm P) (r : Run f 1 0 P) : Spread G f := by
  obtain ⟨_,counts⟩ := run_count r (by decide)
  intro i j
  simp only [(p.map f).count_eq,counts]
  have := (show ∀ a i j : R, (extra ⟨a,0,1⟩).count i ≤ (extra ⟨a,0,1⟩).count j + 1
      by decide) (res P) i j
  omega

omit [DecidableEq V] in
theorem double_spread (p : G.Perm (P ++ Q)) (r : Run f 1 0 P)
    (s : Run f 1 (lastC 0 1 (res P)) Q)
    (m : res P + res Q = 2) (gap : res P ≠ 1) : Spread G f := by
  obtain ⟨_,a⟩ := run_count r (by decide)
  obtain ⟨_,b⟩ := run_count s (by decide)
  have little : ∀ u v i j : R, u + v = 2 → u ≠ 1 →
      (extra ⟨u,0,1⟩).count i + (extra ⟨v,lastC 0 1 u,1⟩).count i ≤
      (extra ⟨u,0,1⟩).count j + (extra ⟨v,lastC 0 1 u,1⟩).count j + 1 := by decide
  intro i j
  have := little _ _ i j m gap
  simp only [(p.map f).count_eq,List.map_append,List.count_append,a,b]
  omega

theorem equitable_zero (h : Simple G) (c : Connected G) (ev : AllEven G)
    (m : G.length % 3 = 0) : Outcome G b := by
  by_cases nil : G = []
  · subst G
    exact done_balanced (f := fun _ => 0) (by simp [Strong]) (by simp [Spread]) (by simp [Balanced,deg,cut])
  obtain ⟨e,he⟩ := List.exists_mem_of_ne_nil G nil
  let x := e.1
  obtain ⟨P,p,w⟩ := tour h.op c ev (x := x) ⟨e,he,.inl rfl⟩
  have n : P ≠ [] := fun eq => nil (p.trans (by rw [eq])).eq_nil
  have k : (1 : R) ≠ 0 := by decide
  obtain ⟨f,r,_⟩ := paintMore (P := P) (Q := []) (by simpa using p.nodup_iff.mp h.ids)
    (fun _ => 0) 0 1
  suffices ok : BalancedStrong G f from
    done_balanced (actual h ok).1 (single_spread p r) (actual h ok).2
  intro i
  have len : P.length % 3 = 0 := p.length_eq ▸ m
  have last : lastC 0 1 (res P) = 2 := by
    have e : res P = 0 := Fin.ext len
    rw [e]; rfl
  have bound (z : V) : pay z x i 0 + pay z x i 2 ≤ 0 := by
    unfold pay
    split
    · exact (show ∀ i : R, wt i 0 + wt i 2 ≤ 0 by decide) i
    · decide
  have le (z : V) : score f i z G ≤ pay z x i 0 + pay z x i 2 := by
    rw [score_perm _ _ _ p,← last]
    exact run_bound w r n k z i
  have ex : TightAt G f i x → i ≠ 1 := by
    intro t a
    subst i
    have q := le x
    simp [pay,wt] at q
    unfold TightAt at t
    omega
  refine ⟨fun z => Int.le_trans (le z) (bound z),?_⟩
  have forced := tight_run (TightAt G f i) i w r n k (by
    intro z ht
    unfold TightAt at ht
    rw [last,← score_perm f i z p]
    have := bound z
    omega) ex (by rw [last]; exact ex) (by intro a; omega)
  exact fun a ha => forced a (p.mem_iff.mp ha)

theorem equitable_one (h : Simple G) (c : Connected G) (ev : AllEven G)
    (m : G.length % 3 = 1) (dx : deg x G = 2) : Outcome G 1 := by
  obtain ⟨P,p,w⟩ := tour h.op c ev (touch_degree (x := x) (by omega))
  have len : P.length % 3 = 1 := p.length_eq ▸ m
  have n : P ≠ [] := by intro e; simp [e] at len
  obtain ⟨f,r,_⟩ := paintMore (P := P) (Q := []) (by simpa using p.nodup_iff.mp h.ids)
    (fun _ => 0) 0 1
  refine ⟨f,?_,single_spread p r,[x],by simp,by simp [dx],?_⟩
  case refine_2 =>
    intro z hz
    simp at hz
    apply balanced_at h.op
    intro i
    rw [score_perm _ _ _ p]
    have le := run_bound w r n (by decide) z i
    simpa [pay,hz] using le
  refine skip_rule h (fun z => z = x) (fun _ => 0) f (by simp [dx]) ?_ ?_ ?_
  · intro e he l b
    exact h.op e he (l.trans b.symm)
  · intro i z
    have b := run_bound w r n (by decide) z i
    have eq : res P = 1 := Fin.ext len
    rw [← score_perm f i z p,eq,show lastC 0 1 1 = 0 from rfl] at b
    by_cases k : z = x <;> simp [pay,k] at b ⊢ <;> omega
  · intro i e he
    apply regular_run (M := fun z => z = x) w n r rfl rfl _ e (p.mem_iff.mp he)
    intro z _
    rw [score_perm f i z p]
    exact Int.le_refl _


/-- At a marked endpoint the cap of -2 for other colors forces the color of
every incident edge. This also detects adjacency of two proposed marks. -/
theorem match_tone (o : Opened G) {e : V × V} (he : e ∈ G)
    (hz : e.1 = z ∨ e.2 = z) (d : deg z G = 2) {c : R}
    (cap : ∀ i, score f i z G ≤ 2 * wt i c) : f e = c := by
  have pos : 0 < ((G.filter (incident z)).map f).count (f e) := by
    apply List.count_pos_iff.mpr
    exact List.mem_map.mpr ⟨e,List.mem_filter.mpr ⟨he,by simp [incident,hz]⟩,rfl⟩
  have h := cap (f e)
  rw [score_eq o] at h
  apply Classical.byContradiction
  intro neq
  simp [wt,Ne.symm neq] at h
  omega

theorem equitable_two (h : Simple G) (t : G.Perm (P ++ Q))
    (m : G.length % 3 = 2) (dx : deg x G = 2) (dy : deg y G = 2)
    (xy : x ≠ y) (a : Walk x y P) (b : Walk y x Q) (gap : res P ≠ 1) :
    Outcome G 2 := by
  let j := lastC 0 1 (res P)
  have eq : res P + res Q = 2 := by
    rw [← res_app]
    exact Fin.ext (by rw [res,Fin.val_ofNat,← t.length_eq]; exact m)
  have la : lastC j 1 (res Q) = 0 :=
    (show ∀ r s : R, r + s = 2 → lastC (lastC 0 1 r) 1 s = 0 by decide) _ _ eq
  have n := t.nodup_iff.mp h.ids
  obtain ⟨g,q,_⟩ := paintMore (P := Q) (Q := []) (by simpa using
    (List.nodup_append.mp n).2.1) (fun _ => 0) j 1
  obtain ⟨f,p,hf⟩ := paintMore n g 0 1
  have q' := q.agree hf
  let M := fun z => z = x ∨ z = y
  have mx : M x := .inl rfl
  have my : M y := .inr rfl
  have eqs (i : R) (z : V) :
      score f i z G = score f i z P + score f i z Q := by
    rw [score_perm _ _ _ t,score_app]
  have bp (i z) : score f i z P ≤ pay z x i 0 + pay z y i j :=
    run_bound a p (a.nonempty xy) (by decide) z i
  have bq (i z) : score f i z Q ≤ pay z y i j + pay z x i 0 := by
    have := run_bound b q' (b.nonempty (Ne.symm xy)) (by decide) z i
    rwa [la] at this
  let tone := fun z => if z = x then (0 : R) else j
  have cap (i z) : (M z → score f i z G ≤ 2 * wt i (tone z)) ∧
      (¬ M z → score f i z G ≤ 0) := by
    unfold tone
    rw [eqs]
    have ap := bp i z
    have aq := bq i z
    by_cases e : z = x
    · subst z
      simp [pay,M,xy] at ap aq ⊢
      omega
    by_cases g : z = y
    · subst z
      simp [pay,M,e] at ap aq ⊢
      omega
    simp [pay,M,e,g] at ap aq ⊢
    omega
  have low (z) (mz : M z) : deg z G = 2 := by
    rcases mz with rfl|rfl <;> assumption
  have diff : tone x ≠ tone y := by
    have key : ∀ r : R, r ≠ 1 → (0 : R) ≠ lastC 0 1 r := by decide
    simpa [tone,j,Ne.symm xy] using key _ gap
  refine ⟨f,skip_rule h M tone f low ?_ cap ?_,double_spread t p q' eq gap,
    [x,y],by simp,by simpa [M] using low,?_⟩
  · intro e he l r
    have k := h.op e he
    have cl := match_tone (f := f) (c := tone e.1) h.op he (.inl rfl) (low _ l)
      (fun i => (cap i _).1 l)
    have cr := match_tone (f := f) (c := tone e.2) h.op he (.inr rfl) (low _ r)
      (fun i => (cap i _).1 r)
    have same := cl.symm.trans cr
    unfold M at l r
    grind
  · intro i e he
    rcases List.mem_append.mp (t.mem_iff.mp he) with k|k
    · apply regular_run (M := M) a (a.nonempty xy) p mx my _ e k
      intro z hz
      have := bq i z
      simp [M] at hz
      rw [eqs]
      simp [pay,hz] at this
      omega
    · apply regular_run (M := M) b (b.nonempty (Ne.symm xy)) q' my mx _ e k
      intro z hz
      have := bp i z
      simp [M] at hz
      rw [eqs]
      simp [pay,hz] at this
      omega


  · intro z hz
    exact balanced_at h.op _ (fun i => (cap i z).2 (by simpa [M] using hz))


/-- Three cyclic gaps sum to residue two, so at least one is not one. -/
theorem choose_gap (h : Simple G) (t : G.Perm (P ++ Q ++ D))
    (m : G.length % 3 = 2) (dx : deg x G = 2) (dy : deg y G = 2) (dz : deg z G = 2)
    (xy : x ≠ y) (yz : y ≠ z) (zx : z ≠ x)
    (a : Walk x y P) (b : Walk y z Q) (c : Walk z x D) :
    Outcome G 2 := by
  by_cases i : res P = 1
  · by_cases j : res Q = 1
    · have k : res D ≠ 1 := by
        intro l
        have mm : res (P ++ Q ++ D) = 2 :=
          Fin.ext (by rw [res,Fin.val_ofNat,← t.length_eq]; exact m)
        rw [res_app,res_app,i,j,l] at mm
        contradiction
      exact equitable_two h (t.trans List.perm_append_comm) m dz dx zx c (a.append b) k
    have rot : G.Perm (Q ++ (D ++ P)) := by
      rw [← List.append_assoc]
      rw [List.append_assoc] at t
      exact t.trans List.perm_append_comm
    exact equitable_two h rot m dy dz yz b (c.append a) j
  rw [List.append_assoc] at t
  exact equitable_two h t m dx dy xy a (b.append c) i

theorem three_visits (h : Simple G) (c : Connected G) (ev : AllEven G)
    (m : G.length % 3 = 2) (dx : deg x G = 2) (dy : deg y G = 2) (dz : deg z G = 2)
    (xy : x ≠ y) (yz : y ≠ z) (zx : z ≠ x) : Outcome G 2 := by
  obtain ⟨E,t,w⟩ := tour h.op c ev (touch_degree (x := x) (by omega))
  obtain ⟨P,Q,rfl,a,b⟩ := w.split ((touch_perm t).mp (touch_degree (x := y) (by omega)))
  rcases touch_app.mp ((touch_perm t).mp (touch_degree (x := z) (by omega))) with hz|hz
  · obtain ⟨I,J,rfl,u,v⟩ := a.split hz
    exact choose_gap h t m dx dz dy (Ne.symm zx) (Ne.symm yz) (Ne.symm xy) u v b
  · obtain ⟨I,J,rfl,u,v⟩ := b.split hz
    rw [← List.append_assoc] at t
    exact choose_gap h t m dx dy dz xy yz zx a u v

theorem many_twos (u : Universe U) (h : Simple G) (c : Connected G) (ev : AllEven G)
    (m : G.length % 3 = 2) (many : 3 ≤ size U (twos G)) : Outcome G 2 := by
  have nd := u.nod.sublist (List.filter_sublist (p := twos G))
  have deg2 : ∀ x ∈ U.filter (twos G), deg x G = 2 := by simp [twos]
  unfold size at many
  generalize U.filter (twos G) = L at *
  match L with
  | [] | [_] | [_,_] => simp at many
  | x::y::z::_ =>
    simp at nd
    exact three_visits h c ev m (deg2 x (by simp)) (deg2 y (by simp))
      (deg2 z (by simp)) (by grind) (by grind) (by grind)


/-- The allowed number of exceptions. -/
def allowance (U : List V) (G : Edges V) :=
  if size U (twos G) ≤ 3 ∧ (G.length ≠ 7 ∨ size U (twos G) ≠ 3)
  then 0 else G.length % 3

theorem equitable (u : Universe U) (h : Simple G) (c : Connected G)
    (even : ∀ x, deg x G % 2 = 0) : Outcome G (allowance U G) := by
  have ev : AllEven G := even_cuts u h.op even
  by_cases zero : G.length % 3 = 0
  · exact equitable_zero h c ev zero
  by_cases few : size U (twos G) ≤ 3
  · by_cases s : size U (high G) ≤ 3
    · obtain ⟨m,k⟩ := small u h c ev zero s few
      obtain ⟨x,dx⟩ := low_witness (show 0 < size U (twos G) by omega)
      rw [show allowance U G = 1 by simp [allowance,m,k]]
      exact equitable_one h c ev (by omega) dx
    obtain ⟨f,p,q,r⟩ := few_twos u h c even (by omega) few zero
    exact done_balanced p r q
  have eq : allowance U G = G.length % 3 := by simp [allowance,few]
  by_cases r : G.length % 3 = 1
  · obtain ⟨x,dx⟩ := low_witness (show 0 < size U (twos G) by omega)
    rw [eq,r]
    exact equitable_one h c ev r dx
  have two : G.length % 3 = 2 := by omega
  rw [eq,two]
  exact many_twos u h c ev two (by omega)

theorem star_size (h : Opened G) (x : V) : (G.filter (incident x)).length = deg x G := by
  induction G with
  | nil => rfl
  | cons e G ih =>
    obtain ⟨a,b⟩ := e
    obtain ⟨n,k⟩ := opened_cons.mp h
    by_cases ha : a = x
    · subst a
      simp [incident,deg_cons,cross,point,Ne.symm n,ih k,Nat.add_comm]
    by_cases hb : b = x
    · subst b
      simp [incident,deg_cons,cross,point,n,ih k,Nat.add_comm]
    simp [incident,deg_cons,cross,point,ha,hb,ih k]

theorem open_size (h : Simple G) {e : V × V} (he : e ∈ G) :
    (others G e).length + 2 = deg e.1 G + deg e.2 G := by
  have eq := (separate h he).length_eq
  rw [List.length_cons,List.length_cons,List.length_append,star_size h.op,star_size h.op] at eq
  omega

omit [DecidableEq V] in
theorem class_counts (L : List R) :
    L.count 0 + L.count 1 + L.count 2 = L.length := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    have : a = 0 ∨ a = 1 ∨ a = 2 := (show ∀ i : R, i = 0 ∨ i = 1 ∨ i = 2 by decide) a
    rcases this with rfl|rfl|rfl <;> simp <;> omega

omit [DecidableEq V] in
theorem exact_class (p : Spread G f) (i : R) :
    (G.map f).count i = G.length / 3 ∨ (G.map f).count i = G.length / 3 + 1 := by
  have eq := class_counts (G.map f)
  rw [List.length_map] at eq
  have a := p i 0
  have b := p i 1
  have c := p i 2
  have d := p 0 i
  have e := p 1 i
  have g := p 2 i
  have : i = 0 ∨ i = 1 ∨ i = 2 := (show ∀ i : R, i = 0 ∨ i = 1 ∨ i = 2 by decide) i
  rcases this with rfl|rfl|rfl <;> omega

/-- Count the other adjacent edges directly, without subtraction or division
in the majority condition. The list of possible exceptions has length at most
the remainder, and is empty in the specified branch. -/
theorem equitable_majority (u : Universe U) (h : Simple G) (c : Connected G)
    (even : ∀ x, deg x G % 2 = 0) :
    ∃ f : V × V → Fin 3,
      (∀ e ∈ G, ∀ i : Fin 3,
        2 * ((others G e).map f).count i ≤ (others G e).length) ∧
      (∀ i : Fin 3, (G.map f).count i = G.length / 3 ∨
        (G.map f).count i = G.length / 3 + 1) ∧
      ∃ L : List V, L.length ≤ G.length % 3 ∧
        (size U (twos G) ≤ 3 → (G.length ≠ 7 ∨ size U (twos G) ≠ 3) → L = []) ∧
        (∀ z ∈ L, deg z G = 2) ∧
        ∀ z, z ∉ L → ∀ i : Fin 3,
          2 * ((G.filter (incident z)).map f).count i ≤ deg z G := by
  obtain ⟨f,p,q,L,k,d,b⟩ := equitable u h c even
  refine ⟨f,?_,exact_class q,L,?_,?_,d,b⟩
  · intro e he i
    have := p e he i
    have := open_size h he
    omega
  · unfold allowance at k
    split at k <;> omega
  · intro a t
    rw [allowance,if_pos ⟨a,t⟩] at k
    exact List.length_eq_zero_iff.mp (by omega)

#print axioms choose_gap
#print axioms equitable
#print axioms equitable_majority
end Splitting
