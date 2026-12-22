module
public import Reach.Bundles

@[expose] public section

/-! A complete recursion on the terminal relation. No family condition
is imposed on any vertex other than the actual input terminals. -/
namespace Reach.Same
open Gap Prune Publish

variable {V : Type} {n a b x y : Nat} {v : List Nat}
  {H : Rel V} {pos : Nat → V} {P Q : Row} {t w : Table}

theorem short (o : Ordered n v) (small : v.length < 4) (H : Rel V) (pos : Nat → V) :
    ∃ t, Represents n H pos v t := by
  classical
  let emit (z : Nat) := (⟨[z],z,fun s =>
    if s ∈ v ∧ Path H (pos s) (pos z) then some (0,0) else none⟩ : Block)
  refine ⟨v.map emit,?_,?_,?_,?_⟩
  · intro b k
    obtain ⟨z,m,rfl⟩ := List.mem_map.mp k
    refine ⟨⟨?_,by simp [emit]⟩,?_,?_⟩
    · intro i h
      simp only [emit,List.mem_singleton] at h
      exact h.symm ▸ o.valid z m
    · simpa [emit] using m
    · intro i h
      by_cases h' : i ∈ v
      · exact h'
      · simp [emit,h'] at h
  · suffices ∀ l : List Nat, volume (l.map emit) = l.length by rw [this]; omega
    intro l
    induction l with
    | nil => rfl
    | cons z l ih =>
      simp only [volume,List.map_cons,emit,List.sum_cons,List.length_nil,
        List.length_cons] at ih ⊢
      omega
  · intro i
    apply Nat.le_trans List.countP_le_length
    rw [List.length_map]
    unfold rows
    omega
  · intro i j
    constructor
    · rintro ⟨b,m,hit⟩
      obtain ⟨z,mz,rfl⟩ := List.mem_map.mp m
      have eq : j = z := List.mem_singleton.mp hit.1
      subst j
      by_cases yes : i ∈ v ∧ Path H (pos i) (pos z)
      · exact ⟨yes.1,mz,yes.2⟩
      · simp [serves,emit,yes,contains] at hit
    · rintro ⟨im,jm,r⟩
      exact ⟨emit j,List.mem_map.mpr ⟨j,jm,rfl⟩,by simp [serves,emit,im,r,contains,offset]⟩

theorem never_called {part : Row} (o : Ordered n v) (x : Nat)
    (m : via v P Q part x) : ¬called v P x ∧ ¬called v Q x := by
  obtain ⟨i,il,rfl,hp,hq,_⟩ := m
  exact ⟨fun ⟨j,jl,e,p⟩ => hp ((o.inj j i jl il e) ▸ p),
         fun ⟨j,jl,e,q⟩ => hq ((o.inj j i jl il e) ▸ q)⟩

theorem size_budget (o : Ordered n v) (P Q : Row) (a b : Nat) :
    (pick v (called v P)).length + (pick v (called v Q)).length +
    2*(pick v (via v P Q (Inside a b))).length +
    2*(pick v (via v P Q (Outside a b))).length ≤ 2*v.length := by
  have sub (M : Row) (drop : ∀ x D, via v P Q D x → ¬M x) :=
    count_exclusive v M (via v P Q (Inside a b)) (via v P Q (Outside a b))
      (fun i h m => drop _ _ m h) (fun i h m => drop _ _ m h) (no_both o)
  have p := sub (called v P) (fun x _ m => (never_called o x m).1)
  have q := sub (called v Q) (fun x _ m => (never_called o x m).2)
  omega

theorem locality {q : Nat} (s : Split (Real H (localPos pos v) v.length)
      v.length q a b P Q) (mx : x ∈ v) (my : y ∈ v)
    (r : Path H (pos x) (pos y)) (p : ¬called v P y) (u : ¬called v Q y) :
    let l := pick v (via v P Q (Inside a b))
    let z := pick v (via v P Q (Outside a b))
    (x ∈ l ∧ y ∈ l) ∨ (x ∈ z ∧ y ∈ z) := by
  obtain ⟨i,il,rfl⟩ := locate mx
  obtain ⟨j,jl,rfl⟩ := locate my
  have jp : ¬P j := fun e => p ⟨j,jl,rfl,e⟩
  have jq : ¬Q j := fun e => u ⟨j,jl,rfl,e⟩
  have ip : ¬P i := fun e => jp (closed s.pivot₁ e jl r)
  have iq : ¬Q i := fun e => jq (closed s.pivot₂ e jl r)
  have pair (D : Row) (all : ∀ k, k < v.length →
      Residue (Real H (localPos pos v) v.length ⟨i,il⟩) P Q k → D k) :
      point v i ∈ pick v (via v P Q D) ∧ point v j ∈ pick v (via v P Q D) :=
    ⟨(picked _ _).mpr ⟨mx,i,il,rfl,ip,iq,all _ il ⟨⟨il,.nil⟩,ip,iq⟩⟩,
     (picked _ _).mpr ⟨my,j,jl,rfl,jp,jq,all _ jl ⟨⟨jl,r⟩,jp,jq⟩⟩⟩
  exact (one_child s ⟨i,il⟩).imp (pair _) (pair _)

theorem step {c d : Block} (o : Ordered n v) (big : 4 ≤ v.length)
    (s : Split (Real H (localPos pos v) v.length) v.length (v.length/4) a b P Q)
    (first : Printed H pos n v P c) (second : Printed H pos n v Q d)
    (left : Represents n H pos (pick v (via v P Q (Inside a b))) t)
    (right : Represents n H pos (pick v (via v P Q (Outside a b))) w) :
    Represents n H pos v ([c,d]++t++w) := by
  have sub (R : Row) : pick v R ⊆ v := fun _ e => ((picked _ _).mp e).1
  have l := s.lower
  have u := s.upper
  have lim := s.within
  have tl := inside_size (P := P) (Q := Q) (a := a) (b := b) o
  have wl := outside_size (P := P) (Q := Q) (a := a) (b := b) o
  refine ⟨?_,?_,?_,?_⟩
  · intro z m
    simp only [List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with ((rfl|rfl)|m)|m
    · exact first.quality
    · exact second.quality
    · exact (left.good _ m).extend (sub _)
    · exact (right.good _ m).extend (sub _)
  · rw [volume_append,volume_append]
    have eq : volume [c,d] =
        (pick v (called v P)).length+(pick v (called v Q)).length := by
      simp [volume,first.members,second.members]
    rw [eq]
    have k := size_budget o P Q a b
    have i := left.cells
    have j := right.cells
    omega
  · intro x
    rw [count_append,count_append]
    have two : count [c,d] x ≤ 2 := List.countP_le_length
    have tlow := decrease big (Nat.le_trans tl (show b-a ≤ v.length-v.length/4 by omega))
    have wlow := decrease big (Nat.le_trans wl (show a+(v.length-b) ≤ v.length-v.length/4 by omega))
    have p := left.sparse x
    have q := right.sparse x
    by_cases e : x ∈ pick v (via v P Q (Inside a b))
    · have miss : x ∉ pick v (via v P Q (Outside a b)) :=
        fun m => no_both o x ((picked _ _).mp e).2 ((picked _ _).mp m).2
      rw [zero_outside right miss]
      unfold rows at *
      omega
    · rw [zero_outside left e]
      unfold rows at *
      omega
  · intro x y
    rw [covers_append,covers_append,left.pairs,right.pairs]
    have localHead : covers n [c,d] x y ↔ serves n c x y ∨ serves n d x y := by
      simp [covers]
    rw [localHead,first.report,second.report]
    constructor
    · rintro (((⟨h,k,r,_⟩|⟨h,k,r,_⟩)|⟨h,k,r⟩)|⟨h,k,r⟩)
      · exact ⟨h,k,r⟩
      · exact ⟨h,k,r⟩
      · exact ⟨sub _ h,sub _ k,r⟩
      · exact ⟨sub _ h,sub _ k,r⟩
    · rintro ⟨h,k,r⟩
      by_cases e : called v P y
      · exact .inl (.inl (.inl ⟨h,k,r,e⟩))
      by_cases f : called v Q y
      · exact .inl (.inl (.inr ⟨h,k,r,f⟩))
      rcases locality s h k r e f with ⟨i,j⟩|⟨i,j⟩
      · exact .inl (.inr ⟨i,j,r⟩)
      · exact .inr ⟨i,j,r⟩

theorem construct (h : Family (Real H pos n)) (o : Ordered n v) :
    ∃ t, Represents n H pos v t := by
  suffices ∀ k, ∀ v : List Nat, v.length = k → Ordered n v → ∃ t, Represents n H pos v t from
    this v.length v rfl o
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro l size ord
    by_cases small : l.length < 4
    · exact short ord small H pos
    obtain ⟨a,b,P,Q,s⟩ := balanced_split (hereditary h ord) l.length
    obtain ⟨c,first⟩ := print_pivot h ord s.pivot₁
    obtain ⟨d,second⟩ := print_pivot h ord s.pivot₂
    have lo := s.lower
    have hi := s.upper
    have lim := s.within
    have tl := inside_size (P := P) (Q := Q) (a := a) (b := b) ord
    have wl := outside_size (P := P) (Q := Q) (a := a) (b := b) ord
    have less : b-a < k := by omega
    have other : a+(l.length-b) < k := by omega
    obtain ⟨t,left⟩ := ih _ (Nat.lt_of_le_of_lt tl less) _ rfl (ord.pick _)
    obtain ⟨w,right⟩ := ih _ (Nat.lt_of_le_of_lt wl other) _ rfl (ord.pick _)
    exact ⟨_,step ord (by omega) s first second left right⟩

theorem explicit_bounds {W : Type} {G : Rel W} {orig : Nat → W}
    (face : Facial G orig n)
    (matchRows : ∀ i j, i < n → j < n → (Path G (orig i) (orig j) ↔ Path H (pos i) (pos j))) :
    ∃ t : Table, (∀ b, b ∈ t → Ordered n b.cells) ∧ volume t ≤ 2*n ∧
      (∀ x, count t x ≤ 16*n.log2+33) ∧
      ∀ i j, covers n t i j ↔ i < n ∧ j < n ∧ Path G (orig i) (orig j) := by
  have o : Ordered n (List.range n) := ⟨fun _ m => List.mem_range.mp m,List.pairwise_lt_range⟩
  obtain ⟨t,r⟩ := construct (true_family face matchRows) o
  refine ⟨t,fun b m => (r.good _ m).ordered,by simpa using r.cells,?_,?_⟩
  · intro x
    have e := r.sparse x
    rw [List.length_range] at e
    exact Nat.le_trans e (rows_log n)
  · intro i j
    rw [r.pairs,List.mem_range,List.mem_range]
    exact and_congr_right (fun a => and_congr_right (fun b => (matchRows i j a b).symm))

end Reach.Same
