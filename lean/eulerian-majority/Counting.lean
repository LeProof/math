import Graph

namespace Splitting
variable {V : Type} {v a b c x y z : V} {L F G E : Edges V}
  {T A B : Shore V} {U W : List V}

structure Universe (U : List V) : Prop where
  nod : U.Nodup
  full : ∀ x, x ∈ U

def size (U : List V) (S : Shore V) := (U.filter S).length

theorem size_mono (U : List V) (h : ∀ x, A x = true → B x = true) :
    size U A ≤ size U B := by
  induction U with
  | nil => exact Nat.le_refl _
  | cons x U ih =>
    unfold size at *
    specialize h x
    cases a : A x <;> cases b : B x <;> simp [a,b] at h ⊢ <;> omega

theorem size_pos (u : Universe U) (h : A x = true) : 0 < size U A := by
  apply List.length_pos_iff.mpr
  have m := List.mem_filter.mpr ⟨u.full x,h⟩
  intro k
  simp [k] at m

theorem size_inter_lt (u : Universe U) (a : A x = true) (b : B x = false) :
    size U (inter A B) < size U A := by
  have sub : (U.filter (inter A B)).Sublist (U.filter A) := by
    have eq : U.filter (inter A B) = (U.filter A).filter B := by
      unfold inter
      simp [List.filter_filter,Bool.and_comm]
    rw [eq]
    exact List.filter_sublist
  have le := sub.length_le
  have ne : (U.filter (inter A B)).length ≠ (U.filter A).length := by
    intro e
    have h : x ∈ U.filter A := List.mem_filter.mpr ⟨u.full x,a⟩
    rw [← sub.eq_of_length e] at h
    simp [inter,b] at h
  unfold size
  omega

theorem size_split (U : List V) (A B : Shore V) :
    size U (inter A B) + size U (inter (flip A) B) = size U B := by
  unfold size inter flip
  simpa [List.filter_filter] using (List.filter_append_perm A (U.filter B)).length_eq

theorem exits_split (A : Shore V) (W : List V) :
    size W A + exits A W = W.length := by
  simpa [size,exits] using (List.filter_append_perm A W).length_eq

variable [DecidableEq V]

theorem length_mono (n : W.Nodup) (h : ∀ x ∈ W, x ∈ U) : W.length ≤ U.length := by
  induction W generalizing U with
  | nil => simp
  | cons x W ih =>
    obtain ⟨nx,nw⟩ := List.nodup_cons.mp n
    have hx := h x (by simp)
    have q := ih (U := U.erase x) nw (by
      intro y hy
      have n : y ≠ x := fun e => nx (e ▸ hy)
      exact (List.mem_erase_of_ne n).mpr (h y (by simp [hy])))
    rw [List.length_erase_of_mem hx] at q
    have r := (List.perm_cons_erase hx).length_eq
    rw [List.length_cons] at r ⊢
    rw [List.length_erase_of_mem hx] at r
    omega

theorem inside_le (u : Universe U) (h : Simple G) (s : A x = true) :
    1 + size (neighbors x G) A ≤ size U A := by
  obtain ⟨n,k⟩ := List.nodup_cons.mp (distinct_neighbors h x)
  have nod : (x::(neighbors x G).filter A).Nodup :=
    List.nodup_cons.mpr ⟨fun m => n (List.mem_filter.mp m).1,k.sublist List.filter_sublist⟩
  have le := length_mono (U := U.filter A) nod (by
    intro y hy
    apply List.mem_filter.mpr
    exact ⟨u.full _,(List.mem_cons.mp hy).elim (fun e => e ▸ s)
      (fun m => (List.mem_filter.mp m).2)⟩)
  simpa [size,Nat.add_comm] using le

theorem neighbors_length (o : Opened G) (z : V) : (neighbors z G).length = deg z G := by
  induction G with
  | nil => rfl
  | cons e l ih =>
    obtain ⟨a,b⟩ := e
    obtain ⟨n,k⟩ := opened_cons.mp o
    by_cases ha : a = z <;> by_cases hb : b = z <;>
      simp [neighbors,ha,hb,ih k,deg_cons,cross,point,Nat.add_comm] <;> grind

def total (U : List V) (T : Shore V) (G : Edges V) :=
  (U.map fun z => exits T (neighbors z G)).sum

theorem total_edge (U : List V) (T : Shore V) (n : a ≠ b) :
    total U T ((a,b)::G) = (if T b then 0 else U.count a) +
      (if T a then 0 else U.count b) + total U T G := by
  induction U with
  | nil => simp [total]
  | cons x U ih =>
    unfold total at *
    simp only [List.count_cons,beq_iff_eq,List.map_cons,List.sum_cons,ih]
    by_cases ha : a = x
    · subst x
      simp [neighbors,exits_cons,n]
      cases T a <;> cases T b <;> simp <;> omega
    by_cases hb : b = x
    · subst x
      simp [neighbors,exits_cons,ha,Ne.symm n]
      cases T a <;> cases T b <;> simp <;> omega
    simp [neighbors,ha,hb,Ne.symm ha,Ne.symm hb]
    omega

theorem total_empty (U : List V) (T : Shore V) : total U T [] = 0 := by
  induction U with
  | nil => rfl
  | cons a U ih =>
    unfold total at *
    simp [neighbors,exits] at ih ⊢
    exact ih

theorem hit_count (u : Universe U) (A : Shore V) (x : V) :
    (U.filter A).count x = if A x then 1 else 0 := by
  rw [(u.nod.sublist List.filter_sublist).count]
  simp [u.full]

/-- Double count the boundary by its ends inside A. -/
theorem boundary (u : Universe U) (o : Opened G) (A : Shore V) :
    total (U.filter A) A G = cut A G := by
  induction G with
  | nil => exact total_empty _ _
  | cons e G ih =>
    obtain ⟨a,b⟩ := e
    obtain ⟨n,k⟩ := opened_cons.mp o
    rw [total_edge _ _ n,hit_count u,hit_count u,ih k,cut]
    cases p : A a <;> cases q : A b <;> simp [cross,p,q]

def noneIn (V : Type) : Shore V := fun _ => false

theorem parity (u : Universe U) (o : Opened G) (A : Shore V) :
    total (U.filter A) (noneIn V) G % 2 = cut A G % 2 := by
  induction G with
  | nil => rw [total_empty]; rfl
  | cons e G ih =>
    obtain ⟨a,b⟩ := e
    obtain ⟨n,k⟩ := opened_cons.mp o
    rw [total_edge _ _ n,hit_count u,hit_count u,cut]
    specialize ih k
    cases p : A a <;> cases q : A b <;> simp [noneIn,cross,p,q] at * <;> omega

theorem even_cuts (u : Universe U) (o : Opened G) (ev : ∀ x, deg x G % 2 = 0)
    (A : Shore V) : cut A G % 2 = 0 := by
  rw [← parity u o]
  generalize U.filter A = W
  induction W with
  | nil => rfl
  | cons x W ih =>
    change (exits (noneIn V) (neighbors x G) + total W (noneIn V) G) % 2 = 0
    have h : exits (noneIn V) (neighbors x G) = deg x G := by
      unfold exits
      rw [List.filter_eq_self.mpr (by simp [noneIn])]
      exact neighbors_length o x
    rw [h]
    have := ev x
    omega

theorem lower (u : Universe U) (o : Opened G) (m : Nat)
    (h : ∀ x, A x = true → m ≤ exits A (neighbors x G)) :
    m * size U A ≤ cut A G := by
  rw [← boundary u o]
  unfold size
  have k : ∀ x ∈ U.filter A, m ≤ exits A (neighbors x G) :=
    fun x p => h x (List.mem_filter.mp p).2
  generalize U.filter A = W at *
  induction W with
  | nil => simp
  | cons x W ih =>
    rw [List.length_cons,Nat.mul_succ]
    change _ ≤ exits A (neighbors x G) + total W A G
    have := k x (by simp)
    have := ih (fun y p => k y (by simp [p]))
    omega

theorem upper (u : Universe U) (o : Opened G) (m : Nat)
    (h : ∀ x, A x = true → deg x G ≤ m) : cut A G ≤ m * size U A := by
  rw [← boundary u o]
  unfold size
  have k : ∀ x ∈ U.filter A, exits A (neighbors x G) ≤ m := by
    intro x p
    have := h x (List.mem_filter.mp p).2
    have e := exits_split A (neighbors x G)
    rw [neighbors_length o] at e
    omega
  generalize U.filter A = W at *
  induction W with
  | nil => simp [total]
  | cons x W ih =>
    rw [List.length_cons,Nat.mul_succ]
    change exits A (neighbors x G) + total W A G ≤ _
    have := k x (by simp)
    have := ih (fun y p => k y (by simp [p]))
    omega

#print axioms boundary
#print axioms even_cuts
end Splitting
