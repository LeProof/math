import Euler

namespace Splitting
open TrailResidues
variable {V : Type} [DecidableEq V] {u v x y z : V} {G P Q : Edges V}
  {f : Paint V} {M : V → Prop} {tone : Paint V} {i a : R}

def Regular (G : Edges V) (f : Paint V) (M : V → Prop) (i : R) (z : V) :=
  TightAt G f i z ∧ ¬ M z

theorem skip_rule (h : Simple G) (M : V → Prop) (tone : V → R) (f : Paint V)
    (low : ∀ x, M x → deg x G = 2)
    (ind : ∀ e ∈ G, M e.1 → ¬ M e.2)
    (cap : ∀ i z, (M z → score f i z G ≤ 2 * wt i (tone z)) ∧ (¬ M z → score f i z G ≤ 0))
    (force : ∀ i, ∀ e ∈ G, Regular G f M i e.1 → Regular G f M i e.2 → f e = i) :
    Strong G f := by
  intro e m i
  have l := cap i e.1
  have r := cap i e.2
  have q := ((separate h m).map f).count_eq i
  simp only [List.map_cons,List.map_append,List.count_append,List.count_cons,beq_iff_eq] at q
  have eq1 := score_eq h.op f e.1 i
  have eq2 := score_eq h.op f e.2 i
  by_cases ci : f e = i
  · rw [if_pos ci] at q
    have kk := ind e m
    unfold wt at l r
    by_cases a : M e.1
    · have := l.1 a
      have := r.2 (kk a)
      split at * <;> omega
    · have := l.2 a
      by_cases b : M e.2
      · have := r.1 b
        split at * <;> omega
      · have := r.2 b
        omega
  rw [if_neg ci] at q
  have neg (z : V) (t : e.1 = z ∨ e.2 = z) (k : M z) : score f i z G ≤ -2 := by
    have pos : 0 < ((G.filter (incident z)).map f).count (f e) := by
      apply List.count_pos_iff.mpr
      exact List.mem_map.mpr ⟨e,List.mem_filter.mpr ⟨m,by simp [incident,t]⟩,rfl⟩
    have d := low z k
    have b := (cap (f e) z).1 k
    rw [score_eq h.op] at b
    have same : tone z = f e := by
      unfold wt at b
      split at b <;> first | assumption | omega
    have le := (cap i z).1 k
    simp [wt,same,ci] at le
    exact le
  have bl := neg e.1 (.inl rfl)
  have br := neg e.2 (.inr rfl)
  by_cases a : M e.1
  · have := bl a
    by_cases b : M e.2
    · have := br b; omega
    · have := r.2 b; omega
  have := l.2 a
  by_cases b : M e.2
  · have := br b; omega
  have := r.2 b
  have bad : ¬ (TightAt G f i e.1 ∧ TightAt G f i e.2) :=
    fun t => ci (force i e m ⟨t.1,a⟩ ⟨t.2,b⟩)
  unfold TightAt at bad
  omega

theorem regular_run (p : Walk u v P) (n : P ≠ []) (r : Run f 1 a P)
    (l : M u) (k : M v) (rest : ∀ z, ¬ M z → score f i z G ≤ score f i z P) :
    ∀ e ∈ P, Regular G f M i e.1 → Regular G f M i e.2 → f e = i := by
  apply tight_run (Regular G f M i) i p r n (by decide)
  · rintro z ⟨t,m⟩
    have a : z ≠ u := fun e => m (e ▸ l)
    have b : z ≠ v := fun e => m (e ▸ k)
    simp [pay,a,b]
    unfold TightAt at t
    have := rest z m
    omega
  · exact fun h => (h.2 l).elim
  · exact fun h => (h.2 k).elim
  · exact fun _ h => (h.2 l).elim

theorem one_case (h : Simple G) (c : Connected G) (ev : AllEven G)
    (m : G.length % 3 = 1) (dx : deg x G = 2) : ∃ f : Paint V, Strong G f := by
  obtain ⟨P,p,w⟩ := tour h.op c ev (touch_degree (x := x) (by omega))
  have len : P.length % 3 = 1 := p.length_eq ▸ m
  have n : P ≠ [] := by intro e; simp [e] at len
  obtain ⟨f,r,_⟩ := paintMore (P := P) (Q := []) (by simpa using p.nodup_iff.mp h.ids)
    (fun _ => 0) 0 1
  refine ⟨f,skip_rule h (fun z => z = x) (fun _ => 0) f (by simp [dx]) ?_ ?_ ?_⟩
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

def Apart (G : Edges V) (x y : V) := x ≠ y ∧ (x,y) ∉ G ∧ (y,x) ∉ G

theorem two_case (h : Simple G) (c : Connected G) (ev : AllEven G)
    (m : G.length % 3 = 2) (dx : deg x G = 2) (dy : deg y G = 2)
    (ap : Apart G x y) : ∃ f : Paint V, Strong G f := by
  obtain ⟨E,t,w⟩ := tour h.op c ev (touch_degree (x := x) (by omega))
  obtain ⟨P,Q,rfl,a,b⟩ := w.split ((touch_perm t).mp (touch_degree (x := y) (by omega)))
  obtain ⟨xy,nx,ny⟩ := ap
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
  refine ⟨f,skip_rule h M (fun z => if z = x then 0 else j) f ?_ ?_ ?_ ?_⟩
  · intro z mz
    rcases mz with rfl|rfl <;> assumption
  · rintro ⟨u,v⟩ he l r
    have k : u ≠ v := h.op (u,v) he
    simp [M] at l r
    grind
  · intro i z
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

#print axioms skip_rule
#print axioms one_case
#print axioms two_case
end Splitting
