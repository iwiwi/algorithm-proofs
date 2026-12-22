module
public import Reach.Rows

@[expose] public section

/-! Cross-list extraction directly into range-compressed blocks. -/
namespace Reach.Contours
open Gap Signs Extract Same Publish Linear

variable {V : Type} {E H : Net V} {T : PredV V}
    {c : Frame V} {u : Bool} {x y : V} {v : List Nat} {i : Nat}
    {z : Slice V} {L M : List (Slice V)}

noncomputable def limits (D : Row) (n : Nat) (small : ∀ i, D i → i < n) : Range :=
  Classical.choose (range_exists D small)

theorem spec_limits (D : Row) (n : Nat) (s : ∀ i, D i → i < n) :
    Bounds D (limits D n s) := Classical.choose_spec (range_exists D s)

def samples (c : Frame V) (H : Net V) (u : Bool) (v : List Nat) (x : V) (b : Bool) :=
  hits H (x,false) (localPos (c.port u) v) v.length b

noncomputable def limitsOf (c : Frame V) (H : Net V) (u : Bool)
    (v : List Nat) (x : V) (b : Bool) :=
  limits (samples c H u v x b) v.length (fun _ r => r.1)

theorem bound_spec (c : Frame V) (H : Net V) (u : Bool)
    (v : List Nat) (x : V) (b : Bool) :
    Bounds (samples c H u v x b) (limitsOf c H u v x b) :=
  spec_limits _ _ _

noncomputable def spanList (c : Frame V) (H : Net V) (u : Bool) (v : List Nat) (x : V) :=
  [Bands.spanBounds (limitsOf c H u v x false),Bands.spanBounds (limitsOf c H u v x true)]

noncomputable def bridge (c : Frame V) (T : PredV V) (H : Net V) (u : Bool)
    (v : List Nat) : Slice V :=
  open Classical in
    ⟨u,v,fun x => if on c T (!u) x then spanList c H u v x else []⟩

theorem span_entry (c : Frame V) (H : Net V) (u : Bool) (v : List Nat) (x : V)
    (a b : Nat) :
    (a,b) ∈ spanList c H u v x ↔ ∃ d, (a,b) = Bands.spanBounds (limitsOf c H u v x d) := by
  simp [spanList,Bool.exists_bool]

theorem in_span (c : Frame V) (H : Net V) (u : Bool) (v : List Nat) (x : V) (i : Nat) :
    used (spanList c H u v x) i ↔ ∃ d, span (samples c H u v x d) i := by
  constructor
  · rintro ⟨a,b,m,l,r⟩
    obtain ⟨d,e⟩ := (span_entry _ _ _ _ _ _ _).mp m
    refine ⟨d,(contains_span (bound_spec _ _ _ _ _ _) _).mp ((Bands.span_ok _ _).2.mpr ?_)⟩
    rw [← e]
    exact ⟨l,r⟩
  · rintro ⟨d,h⟩
    have k := (Bands.span_ok _ _).2.mp ((contains_span (bound_spec _ _ _ _ _ d) _).mpr h)
    exact ⟨_,_,(span_entry _ _ _ _ _ _ _).mpr ⟨d,rfl⟩,k⟩

theorem bridge_good (o : Ordered (c.len u) v) : Fine c T (bridge c T H u v) := by
  classical
  refine ⟨o,?_,?_⟩
  · intro x a b m
    by_cases h : on c T (!u) x
    · simp only [bridge,ite_eq_left h] at m
      obtain ⟨d,e⟩ := (span_entry _ _ _ _ _ _ _).mp m
      have s := bound_spec c H u v x d
      change a ≤ b ∧ b ≤ v.length
      cases k : limitsOf c H u v x d with
      | none =>
        simp [k,Bands.spanBounds] at e
        omega
      | some p =>
        rw [k] at s
        have q : p.1 < v.length := s.1.1
        have t : p.2 < v.length := s.2.1.1
        simp [k,Bands.spanBounds] at e
        omega
    · simp [bridge,h] at m
  · intro x a b m
    by_cases h : on c T (!u) x
    · exact h.1
    · simp [bridge,h] at m

theorem bridge_reads (g : Drawn c T E) (h : Cert E H T) (u : Bool) :
    hit c (bridge c T H u (active c T H u)) x y ↔ betweenSides c T E (!u) u x y := by
  classical
  let v := active c T H u
  have o := chosen c T H u
  constructor
  · rintro ⟨i,l,t,rfl⟩
    have k : i < v.length := l
    obtain ⟨a,b,_⟩ := g.inside _ _ (o.valid _ (point_mem k))
    by_cases f : on c T (!u) x
    · refine ⟨f,⟨a,b⟩,(between g h u f k).mpr ?_⟩
      apply (in_span c H u v x i).mp
      simpa only [bridge,ite_eq_left f] using t
    · simp [bridge,f,used] at t
  · rintro ⟨a,b,r⟩
    obtain ⟨l,eq⟩ := reverse_index g.toFitted b
    have m : c.rank y ∈ v :=
      (mem_active g.toFitted h u _).mpr ⟨l,x,a,by rw [eq]; exact r⟩
    obtain ⟨i,il,e⟩ := locate m
    have q : localPos (c.port u) v i = y := by rw [localPos,e,eq]
    refine ⟨i,il,?_,q⟩
    simp only [bridge,ite_eq_left a]
    apply (in_span c H u v x i).mpr
    exact (between g h u a il).mp (by change Path _ x (localPos (c.port u) v i); rw [q]; exact r)

theorem across (g : Drawn c T E) (h : Cert E H T) (u : Bool) :
    ∃ L, Plan c T L (c.len u) 2 (betweenSides c T E (!u) u) := by
  classical
  refine ⟨[bridge c T H u (active c T H u)],?_,?_,?_,?_⟩
  · intro z m
    obtain rfl := List.mem_singleton.mp m
    exact bridge_good (chosen _ _ _ _)
  · have k := no_more (List.range (c.len u)) (fun i => ∃ x, on c T (!u) x ∧
        Path (plain H) x (c.port u i))
    simpa [width,bridge,active] using k
  · intro x
    by_cases f : on c T (!u) x <;> simp [load,bridge,f,spanList]
  · intro x y
    simpa [read] using (bridge_reads (x := x) (y := y) g h u)

theorem lg_mono {a b : Nat} (e : a ≤ b) : a.log2 ≤ b.log2 := by
  by_cases h : a = 0
  · subst a; simp
  · exact (Nat.le_log2 (n := b) (by omega)).mpr (Nat.le_trans (Nat.log2_self_le h) e)

theorem complete_rows (g : Drawn c T E) (h : Cert E H T) :
    ∃ L, Plan c T L (3*total c) (64*(total c).log2+136)
      (fun x y => T x ∧ T y ∧ Path (plain E) x y) := by
  obtain ⟨p,s⟩ := diagonal g h false
  obtain ⟨q,t⟩ := diagonal g h true
  obtain ⟨r,a⟩ := across g h false
  obtain ⟨w,b⟩ := across g h true
  have m := union_plan (union_plan s t) (union_plan a b)
  refine ⟨_,m.slices,?_,?_,?_⟩
  · have := m.targets
    unfold total; omega
  · intro x
    have := m.requests x
    have := lg_mono (each_part c true)
    have := lg_mono (each_part c false)
    omega
  · intro x y
    rw [m.exact]
    unfold betweenSides on
    cases c.side x <;> cases c.side y <;> simp

end Reach.Contours
