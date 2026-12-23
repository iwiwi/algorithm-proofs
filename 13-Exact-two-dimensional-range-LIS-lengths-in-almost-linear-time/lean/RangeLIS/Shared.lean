module

public import RangeLIS.Source

@[expose] public section

/-!
The calls completed by preprocessing and how a query can use them.
-/

/-! Charge every fresh call in the body of one activation. -/

namespace RangeLIS

variable {p : Code} {b : Budget} {x y : V} {u i j n : Nat}
  {A : List Nat} {Q : List Rect} {Y Z : List V} {m m' m'' : Cache} {K : List Key}

theorem Work.activation (h : Work b p p x y u) (v : Valid b.cap m) :
    ∃ M t, Run b.cap p p x m y M t ∧ Valid b.cap M ∧
      t + uncached b.shared M * p.nodes ≤ (u+1) * p.nodes + uncached b.shared m * p.nodes := by
  obtain ⟨J,len,i,trace⟩ := h
  have r : Trace b.cap (· ∈ b.shared++J) p p x y i := trace.mono fun _ h => List.mem_append.mpr h
  obtain ⟨M,t,run,gr,cost⟩ := r.replay (Nat.le_refl _) (Nat.le_refl _) v
  have a : uncached J m ≤ u := Nat.le_trans (List.length_filter_le ..) len
  have add : ∀ M, uncached (b.shared++J) M = uncached b.shared M + uncached J M :=
    fun _ => by rw [uncached,List.filter_append,List.length_append]; rfl
  rw [add,add,Nat.add_mul,Nat.add_mul] at cost
  refine ⟨M,t,run,gr.valid v,?_⟩
  rw [Nat.succ_mul]
  have := Nat.mul_le_mul_right p.nodes a
  omega

end RangeLIS

/-! An invocation has the same result regardless of the chosen budget. -/

namespace RangeLIS

variable {cap t u : Nat} {K L : List Key} {a c p : Code} {x y z : V}

theorem Work.unique (h : Work ⟨cap,K⟩ p a x y t) (k : Work ⟨cap,L⟩ p a x z u) : y = z := by
  obtain ⟨_,_,_,r⟩ := h
  obtain ⟨_,_,_,s⟩ := k
  exact (r.unique s).1

end RangeLIS

/-! A real warm-up execution leaves every completed invocation in the
cache, including the dependencies of a previously memoized result.
Only these calls can be free in a subsequent single query. -/

namespace RangeLIS
open Code

def CompleteCache (cap : Nat) (K : List Key) (m : Cache) :=
  (∀ k ∈ K, ∃ y, m k = some y) ∧
  ∀ k y, m k = some y → k ∈ K ∧ Wire ⟨cap,K⟩ k.1 k.1 k.2 y

variable {cap i : Nat} {f p r : Code} {x y : V} {m t : Cache} {K L : List Key}

theorem CompleteCache.empty (cap : Nat) : CompleteCache cap [] blank := by simp [CompleteCache,blank]

theorem CompleteCache.valid (a : CompleteCache cap K m) : Valid cap m := by
  intro k y e
  obtain ⟨_,_,n,w⟩ := (a.2 k y e).2
  exact ⟨n,w.mono (fun _ _ => trivial)⟩

theorem CompleteCache.zero (a : CompleteCache cap K m) : uncached K m = 0 := by
  unfold uncached
  suffices ∀ k ∈ K, (m k).isNone = false by
    rw [List.filter_eq_nil_iff.mpr (by intro k mem; rw [this _ mem]; decide)]
    rfl
  intro k mem
  obtain ⟨y,h⟩ := a.1 k mem
  rw [h]
  rfl

theorem CompleteCache.put {k : Key} (a : CompleteCache cap K m) (w : Wire ⟨cap,K⟩ k.1 k.1 k.2 y)
    (up : Updated m k y t) : CompleteCache cap (k::K) t := by
  constructor
  · intro j hj
    by_cases eq : j = k
    · subst j; exact ⟨_,up.1⟩
    · rw [up.2 j eq]
      exact a.1 _ ((List.mem_cons.mp hj).resolve_left eq)
  · intro j z e
    by_cases eq : j = k
    · subst j
      obtain rfl := Option.some.inj (up.1.symm.trans e)
      exact ⟨List.mem_cons_self ..,w.change rfl (fun _ h => List.mem_cons_of_mem _ h)⟩
    · rw [up.2 j eq] at e
      obtain ⟨mem,h⟩ := a.2 _ _ e
      exact ⟨List.mem_cons_of_mem _ mem,h.change rfl (fun _ u => List.mem_cons_of_mem _ u)⟩

theorem Wire.call {g : Code} (c : Calls f p g)
    (w : Wire ⟨cap,K⟩ g g x y) (k : (g,x) ∈ K) : Wire ⟨cap,K⟩ f p x y := by
  cases c with
  | enter => exact w.free k
  | «repeat» => exact (w.free (f := arg) k).again

theorem Run.filled (run : Run cap f p x m y t i) (u : CompleteCache cap K m) :
    ∃ L, K ⊆ L ∧ CompleteCache cap L t ∧ Wire ⟨cap,L⟩ f p x y := by
  induction run generalizing K with
  | op => exact ⟨K,List.Subset.refl _,u,.op _⟩
  | seq _ _ a b | fork _ _ a b | yes _ _ _ a b | no _ _ _ a b =>
    obtain ⟨J,inc,h,w⟩ := a u
    obtain ⟨L,more,e,z⟩ := b h
    refine ⟨L,List.Subset.trans inc more,e,?_⟩
    have t := w.change (c := ⟨cap,L⟩) rfl (fun _ k => more k)
    first | exact t.seq z | exact t.fork z | exact t.yes (by assumption) z |
      exact t.no (by assumption) z
  | hit c val =>
    obtain ⟨mem,h⟩ := u.2 _ _ val
    exact ⟨K,List.Subset.refl _,u,Wire.call c h mem⟩
  | @miss f p g m x y m' i m'' c _ _ up ih =>
    obtain ⟨J,inc,h,w⟩ := ih u
    refine ⟨(g,x)::J,List.subset_cons_of_subset _ inc,h.put w up,?_⟩
    exact Wire.call c (w.change rfl (fun _ k => List.mem_cons_of_mem _ k)) (List.mem_cons_self ..)

theorem CompleteCache.run (h : CompleteCache cap K m) (w : Work ⟨cap,K⟩ p p x y i) :
    ∃ t j, Run cap p p x m y t j ∧ j ≤ (i+1)*p.nodes := by
  obtain ⟨t,j,r,_,k⟩ := w.activation h.valid
  change j+uncached K t * p.nodes ≤ (i+1)*p.nodes+uncached K m * p.nodes at k
  rw [h.zero,Nat.zero_mul] at k
  exact ⟨t,j,r,by omega⟩

end RangeLIS

/-! Invert zero-cost proof judgments. The inversions below identify
the precise arguments reached by an initialization program. -/

namespace RangeLIS
open Code

def Cached (b : Budget) (f p : Code) (x : V) := ∃ y, Wire b f p x y

variable {b a : Budget} {f p q r g : Code} {x y z : V} {i j : Nat}

theorem Wire.trace (w : Wire b f p x y) : ∃ i, Trace b.cap (· ∈ b.shared) f p x y i := by
  obtain ⟨J,len,i,t⟩ := w
  have e := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero len)
  subst J
  exact ⟨i,t.mono fun _ h => h.resolve_right (by simp)⟩

theorem Trace.cached (t : Trace b.cap (· ∈ b.shared) f p x y i) : Cached b f p x :=
  ⟨y,[],Nat.le_refl _,i,t.mono fun _ m => .inl m⟩

theorem Work.cached (w : Wire b f p x y) : Cached b f p x := ⟨y,w⟩

theorem Cached.result (h : Cached b f p x) (w : Work a f p x y i) (eq : b.cap = a.cap) :
    Wire b f p x y := by
  obtain ⟨z,d⟩ := h
  have e := d.unique (w.change (c := ⟨b.cap,a.shared⟩) eq.symm (fun _ m => m))
  exact d.out e

theorem Cached.fork (h : Cached b f (.fork p q) x) : Cached b f p x ∧ Cached b f q x := by
  obtain ⟨y,w⟩ := h
  obtain ⟨_,t⟩ := Wire.trace w
  cases t with
  | fork u v => exact ⟨u.cached,v.cached⟩
  | call c => cases c

theorem Cached.parts (h : Cached b f (.seq p q) x) :
    ∃ v, Wire b f p x v ∧ Cached b f q v := by
  obtain ⟨y,w⟩ := h
  obtain ⟨_,t⟩ := Wire.trace w
  cases t with
  | seq u v => exact ⟨_,⟨[],Nat.le_refl _,_,u.mono fun _ m => .inl m⟩,v.cached⟩
  | call c => cases c

theorem Cached.before (h : Cached b f (.seq p q) x) : Cached b f p x := by
  obtain ⟨_,u,_⟩ := h.parts
  exact u.cached

theorem Cached.after (h : Cached b f (.seq p q) x) (w : Work b f p x y i) :
    Cached b f q y := by
  obtain ⟨_,u,v⟩ := h.parts
  rwa [←u.unique w]

theorem Cached.test (h : Cached b f (.test p q r) x) :
    ∃ v, Wire b f p x v ∧ (v.read ≠ 0 → Cached b f q x) ∧ (v.read = 0 → Cached b f r x) := by
  obtain ⟨y,w⟩ := h
  obtain ⟨_,t⟩ := Wire.trace w
  cases t with
  | yes u ne v => exact ⟨_,⟨[],Nat.le_refl _,_,u.mono fun _ m => .inl m⟩,
      fun _ => v.cached,fun e => False.elim (ne e)⟩
  | no u e v => exact ⟨_,⟨[],Nat.le_refl _,_,u.mono fun _ m => .inl m⟩,
      fun ne => False.elim (ne e),fun _ => v.cached⟩
  | call c => cases c

theorem Cached.yes (h : Cached b f (.test p q r) x) (w : Work b f p x y i) (ne : y.read ≠ 0) :
    Cached b f q x := by
  obtain ⟨_,u,v,_⟩ := h.test
  exact v (by rwa [u.unique w])

theorem Cached.no (h : Cached b f (.test p q r) x) (w : Work b f p x y i) (e : y.read = 0) :
    Cached b f r x := by
  obtain ⟨_,u,_,v⟩ := h.test
  exact v (by rwa [u.unique w])

theorem Cached.node (h : Cached b f (.test p.tag q r) x) (w : Wire b f p x (.pair y z)) :
    Cached b f q x := h.yes (w.seq (Work.op .isPair)) (by exact Nat.one_ne_zero)

theorem Cached.call (h : Cached b f p x) (c : Calls f p g) :
    Cached b g g x ∧ Cached b arg (.fn g) x := by
  obtain ⟨y,w⟩ := h
  obtain ⟨_,t⟩ := Wire.trace w
  cases c <;> cases t with
  | call a mem d =>
    cases a
    exact ⟨d.cached,(Trace.call (.enter _) mem d).cached⟩

theorem Cached.body (h : Cached b f (.fn g) x) : Cached b g g x := (h.call (.enter _)).1

theorem Cached.unroll (h : Cached b g .again x) : Cached b arg (.fn g) x :=
  (h.call .repeat).2

end RangeLIS
