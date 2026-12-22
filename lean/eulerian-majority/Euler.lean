import Majority

namespace Splitting
open TrailResidues
variable {V : Type} {u v x y : V} {G P Q U R' : Edges V}

theorem merge {U R' : Edges V} (p : Walk x x U) (b : Bin R') (s : Touch x U)
    (c : Connected (U ++ R')) : ∃ E, (U ++ R').Perm E ∧ Walk x x E := by
  by_cases r : R' = []
  · exact ⟨U,by simp [r],p⟩
  obtain ⟨z,t,h⟩ := meeting (P := []) c (by simp) s r
  obtain ⟨i,j,k,n,w,l⟩ := b.pick h
  obtain ⟨a,d,eq,f,g⟩ := p.split t
  let M := a ++ i ++ d
  have perm : (U ++ R').Perm (M ++ j) := by
    apply (k.append_left _).trans
    rw [eq]
    simp only [M,List.append_assoc]
    exact (List.perm_append_comm_assoc _ _ _).append_left _
  have touch : Touch x M := by
    rw [eq,touch_app] at s
    simp only [M,touch_app]
    grind
  have lt : j.length < R'.length := by
    have := k.length_eq
    have : i.length ≠ 0 := by simpa using n
    rw [List.length_append] at *
    omega
  obtain ⟨E,hp,run⟩ := merge (U := M) ((f.append w).append g) l touch (conn_perm perm c)
  exact ⟨_,perm.trans hp,run⟩
termination_by R'.length

variable [DecidableEq V]

/-- Exhaust with no terminals. Everything goes to storage. -/
theorem tour (o : Opened G) (c : Connected G) (ev : AllEven G) (m : Touch x G) :
    ∃ E, G.Perm E ∧ Walk x x E := by
  have good : Good (noneIn V) (G ++ []) := by
    rw [List.append_nil]
    exact ⟨ev,fun S h => by simp [Sep,noneIn] at h⟩
  obtain ⟨M,k,_,s,stop⟩ := exhaust o (by simp [Opened]) good (stock_start G)
    (by simp [Allowed])
  have nil : M = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro e he
    have pos := touch_pos (z := e.1) k ⟨e,he,.inl rfl⟩
    exact stop e.1 (.inr ⟨rfl,by simpa using pos⟩)
  subst M
  obtain ⟨U,R,h,p,b⟩ := s
  rw [Pack] at p
  subst U
  simp only [List.nil_append] at h
  obtain ⟨i,j,l,n,w,q⟩ := b.pick ((touch_perm h).mp m)
  have ti : Touch x i := by
    cases w with
    | nil => contradiction
    | step e _ => rcases e with rfl|rfl <;> simp
  obtain ⟨_,t,f⟩ := merge w q ti (conn_perm (h.trans l) c)
  exact ⟨_,(h.trans l).trans t,f⟩

theorem touch_degree (p : 0 < deg x G) : Touch x G := by
  apply Classical.byContradiction
  intro no
  have k : Away x G :=
    fun e h => ⟨fun a => no ⟨e,h,.inl a⟩,fun b => no ⟨e,h,.inr b⟩⟩
  rw [deg_away k] at p
  omega

theorem zero_case (h : Simple G) (c : Connected G) (ev : AllEven G)
    (m : G.length % 3 = 0) : ∃ f : Paint V, Strong G f := by
  by_cases nil : G = []
  · subst G
    exact ⟨fun _ => 0,by simp [Strong]⟩
  obtain ⟨e,he⟩ := List.exists_mem_of_ne_nil G nil
  let x := e.1
  obtain ⟨P,p,w⟩ := tour h.op c ev (x := x) ⟨e,he,.inl rfl⟩
  have n : P ≠ [] := fun eq => nil (p.trans (by rw [eq])).eq_nil
  have k : (1 : R) ≠ 0 := by decide
  obtain ⟨f,r,_⟩ := paintMore (P := P) (Q := []) (by simpa using p.nodup_iff.mp h.ids)
    (fun _ => 0) 0 1
  refine ⟨f,(actual h ?_).1⟩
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

#print axioms tour
#print axioms zero_case
end Splitting
