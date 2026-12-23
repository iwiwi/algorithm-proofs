module

public import RangeLIS.Source

@[expose] public section

/-!
From points to word scores. Append recurrences, separation, and continuation below the floor.
-/

/-!
The mathematical score of a word with values in the half-open range (a, b].
This recurrence specifies lengths. The fast program never enumerates sublists.
-/

namespace RangeLIS

def Chain (w : List Nat) (a b : Nat) (v : List Nat) : Prop :=
  v.Sublist w ∧ v.Pairwise (· < ·) ∧ ∀ x ∈ v, a < x ∧ x ≤ b

def score : List Nat → Nat → Nat → Nat
  | [], _, _ => 0
  | x :: w, a, b =>
    max (score w a b) (if a < x ∧ x ≤ b then score w x b + 1 else 0)

variable {u v w z : List Nat} {a b c d p q x : Nat}

@[simp] theorem score_nil (a b) : score [] a b = 0 := rfl

theorem Chain.le (h : Chain w a b v) : v.length ≤ score w a b := by
  induction w generalizing a v with
  | nil =>
    have e := List.sublist_nil.mp h.1
    simp [e]
  | cons x w ih =>
    obtain ⟨hs,hi,hr⟩ := h
    rw [score]
    rcases List.sublist_cons_iff.mp hs with hs|⟨t,rfl,hsub⟩
    · exact Nat.le_trans (ih ⟨hs, hi, hr⟩) (Nat.le_max_left _ _)
    · apply Nat.le_trans _ (Nat.le_max_right _ _)
      rw [ite_eq_left (hr _ (by simp)), List.length_cons]
      obtain ⟨hx,ht⟩ := List.pairwise_cons.mp hi
      exact Nat.succ_le_succ (ih ⟨hsub,ht,fun y hy =>
        ⟨hx y hy, (hr _ (List.mem_cons_of_mem _ hy)).2⟩⟩)

theorem attain (w : List Nat) (a b) : ∃ v, Chain w a b v ∧ v.length = score w a b := by
  induction w generalizing a with
  | nil => exact ⟨[], by simp [Chain], rfl⟩
  | cons x w ih =>
    rw [score]
    obtain ⟨v,⟨hs,hi,hr⟩,hv⟩ := ih a
    by_cases h : a < x ∧ x ≤ b ∧ score w a b < score w x b + 1
    · obtain ⟨t,⟨ht,hi',hr'⟩,h'⟩ := ih x
      refine ⟨x::t,⟨ht.cons_cons _,List.pairwise_cons.mpr ⟨fun y hy => (hr' y hy).1,hi'⟩,
        ?_⟩,?_⟩
      · intro y hy
        rcases List.mem_cons.mp hy with rfl|hm
        · exact ⟨h.1,h.2.1⟩
        · exact ⟨Nat.lt_trans h.1 (hr' _ hm).1, (hr' _ hm).2⟩
      · rw [ite_eq_left ⟨h.1,h.2.1⟩, Nat.max_eq_right (Nat.le_of_lt h.2.2), List.length_cons,h']
    · refine ⟨v,⟨hs.cons _,hi,hr⟩,?_⟩
      split <;> omega

theorem score_length (w : List Nat) (a b) : score w a b ≤ w.length := by
  obtain ⟨v,h,e⟩ := attain w a b
  exact e ▸ h.1.length_le

theorem Chain.emb (h : Chain w a b v) (hw : w.Sublist z)
    (ha : c ≤ a) (hb : b ≤ d) : Chain z c d v :=
  ⟨h.1.trans hw,h.2.1, fun i hi => ⟨Nat.lt_of_le_of_lt ha (h.2.2 i hi).1,
    Nat.le_trans (h.2.2 i hi).2 hb⟩⟩

theorem score_mono (hw : w.Sublist z) (ha : c ≤ a) (hb : b ≤ d) :
    score w a b ≤ score z c d := by
  obtain ⟨v,h,e⟩ := attain w a b
  exact e ▸ (h.emb hw ha hb).le

theorem cap_mono (w : List Nat) (a : Nat) (h : p ≤ q) :
    score w a p ≤ score w a q := score_mono (.refl _) (Nat.le_refl _) h

theorem cap_zero (w : List Nat) (h : b ≤ a) : score w a b = 0 := by
  obtain ⟨_|⟨x,v⟩,hc,e⟩ := attain w a b
  · exact e.symm
  · have := hc.2.2 x (by simp)
    omega

theorem cap_one (w : List Nat) (a b : Nat) :
    score w a (b+1) ≤ score w a b + 1 := by
  induction w generalizing a with
  | nil => simp
  | cons x w ih =>
    rw [score,score]
    have h := ih a
    have h' := ih x
    by_cases hx : b+1 ≤ x
    · rw [cap_zero w hx]
      split <;> omega
    · split <;> split <;> omega

theorem Chain.append (h : Chain w a b v) (k : Chain z b c u)
    (ha : a ≤ b) (hb : b ≤ c) : Chain (w ++ z) a c (v ++ u) := by
  refine ⟨h.1.append k.1, List.pairwise_append.mpr ⟨h.2.1,k.2.1,?_⟩,?_⟩
  · intro x hx y hy
    exact Nat.lt_of_le_of_lt (h.2.2 x hx).2 (k.2.2 y hy).1
  · intro x hx
    rcases List.mem_append.mp hx with h'|h'
    · have := h.2.2 _ h'
      omega
    · have := k.2.2 _ h'
      omega

theorem score_join (w z : List Nat) (ha : a ≤ b) (hb : b ≤ c) :
    score w a b + score z b c ≤ score (w ++ z) a c := by
  obtain ⟨v,hv,e⟩ := attain w a b
  obtain ⟨u,hu,f⟩ := attain z b c
  have := (hv.append hu ha hb).le
  rwa [List.length_append,e,f] at this

theorem score_append (w : List Nat) (x a b : Nat) :
    score (w ++ [x]) a b = max (score w a b)
      (if a < x ∧ x ≤ b then score w a (x-1) + 1 else 0) := by
  apply Nat.le_antisymm
  · obtain ⟨v,⟨hv,hi,hr⟩,e⟩ := attain (w ++ [x]) a b
    rw [← e]
    obtain ⟨u,t,rfl,hu,ht⟩ := List.sublist_append_iff.mp hv
    rcases List.sublist_cons_iff.mp ht with h|⟨z,rfl,h⟩
    · rw [List.sublist_nil.mp h,List.append_nil] at hi hr ⊢
      exact Nat.le_trans (Chain.le ⟨hu,hi,hr⟩) (Nat.le_max_left _ _)
    · rw [List.sublist_nil.mp h] at hi hr ⊢
      rw [ite_eq_left (hr x (by simp)),List.length_append]
      obtain ⟨hi,_,hc⟩ := List.pairwise_append.mp hi
      apply Nat.le_trans _ (Nat.le_max_right _ _)
      apply Nat.succ_le_succ
      apply Chain.le
      refine ⟨hu,hi, fun y hy => ⟨(hr y (by simp [hy])).1,?_⟩⟩
      have := hc y hy x (by simp)
      omega
  · apply Nat.max_le.mpr
    refine ⟨score_mono (List.sublist_append_left _ _) (Nat.le_refl _) (Nat.le_refl _),?_⟩
    split
    · rename_i hx
      have j := score_join w [x] (a := a) (b := x-1) (c := b) (by omega) (by omega)
      have : score [x] (x-1) b = 1 := by
        rw [score,ite_eq_left (by omega)]
        rfl
      rwa [this] at j
    · exact Nat.zero_le _

theorem snoc_induction {P : List Nat → Prop} (base : P [])
    (step : ∀ w x, P w → P (w ++ [x])) (v : List Nat) : P v := by
  suffices ∀ z : List Nat, P z.reverse by simpa using this v.reverse
  intro z
  induction z with
  | nil => exact base
  | cons x z ih => simpa using step z.reverse x ih

end RangeLIS

/-!
All internal windows use cuts. The pair (l,r) selects the positions
strictly after l and at most r. Reversing both orders preserves chains.
-/

namespace RangeLIS

def part {α : Type} (A : List α) (l r : Nat) := (A.take r).drop l
def box (A : List Nat) (l r a b : Nat) := score (part A l r) a b
def Bounded (N : Nat) (A : List Nat) := ∀ x ∈ A, 0 < x ∧ x ≤ N
def reflect (N : Nat) (A : List Nat) := A.reverse.map (fun x => N+1-x)

variable {α : Type} {n N l r X a b : Nat} {w u : List α} {A v : List Nat}

theorem part_sub (A : List α) (l r : Nat) : (part A l r).Sublist A :=
  (List.drop_sublist _ _).trans (List.take_sublist _ _)

@[simp] theorem part_self (w : List α) (l : Nat) : part w l l = [] := by
  rw [part,List.drop_take,Nat.sub_self,List.take_zero]

theorem part_length (h : r ≤ w.length) (l : Nat) : (part w l r).length = r-l := by
  simp [part,Nat.min_eq_left h]

theorem part_cons {x : α} (hit : w[l]? = some x) (h : l < r) :
    part w l r = x :: part w (l+1) r := by
  have k : (w.take r)[l]? = some x := by rw [List.getElem?_take,ite_eq_left h,hit]
  obtain ⟨i,e⟩ := List.getElem?_eq_some_iff.mp k
  unfold part
  rw [List.drop_eq_getElem_cons i,e]

theorem part_split (w : List α) (lx : l ≤ X) (xr : X ≤ r) :
    part w l X ++ part w X r = part w l r := by
  unfold part
  have e : (w.take r).take X = w.take X := by rw [List.take_take,Nat.min_eq_left xr]
  rw [← e,List.drop_take]
  rw [show X = l + (X-l) from (Nat.add_sub_of_le lx).symm] at *
  rw [show l + (X-l) - l = X-l by omega,← List.drop_drop,List.take_append_drop]

theorem Bounded.part (h : Bounded N A) (l r : Nat) : Bounded N (part A l r) :=
  fun i hi => h i ((part_sub A l r).subset hi)

@[simp] theorem reflect_length (N A) : (reflect N A).length = A.length := by simp [reflect]

theorem Bounded.reflect (h : Bounded N A) : Bounded N (RangeLIS.reflect N A) := by
  intro i hi
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hi
  have := h x (List.mem_reverse.mp hx)
  omega

theorem reflect_twice (h : Bounded N A) : reflect N (reflect N A) = A := by
  unfold reflect
  rw [← List.map_reverse,List.reverse_reverse,List.map_map]
  calc
    _ = A.map (fun x => x) := List.map_congr_left fun x hx => by
      have := h x hx
      simp only [Function.comp_apply]
      omega
    _ = A := List.map_id' _

theorem reflect_part (hl : l ≤ A.length) (hr : r ≤ A.length) (N : Nat) :
    part (reflect N A) (A.length-r) (A.length-l) = reflect N (part A l r) := by
  unfold part reflect
  rw [← List.map_take,← List.map_drop,List.take_reverse, List.drop_reverse,
    show A.length-(A.length-l) = l by omega, List.length_drop]
  by_cases lr : l ≤ r
  · rw [show A.length-l-(A.length-r) = r-l by omega,List.drop_take]
  · rw [show A.length-l-(A.length-r) = 0 by omega,List.drop_take,
      show r-l = 0 by omega]

theorem Chain.reflect (h : Chain A a b v) (hb : b ≤ N) :
    Chain (RangeLIS.reflect N A) (N-b) (N-a) (RangeLIS.reflect N v) := by
  refine ⟨h.1.reverse.map _,?_,?_⟩
  · rw [RangeLIS.reflect,List.pairwise_map,List.pairwise_reverse]
    apply List.pairwise_of_forall_sublist
    intro x y xy
    have t := List.pairwise_iff_forall_sublist.mp h.2.1 xy
    have := h.2.2 y (xy.subset (by simp))
    omega
  · intro i hi
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hi
    have := h.2.2 x (List.mem_reverse.mp hx)
    omega

theorem reflect_le (A : List Nat) (a : Nat) (hb : b ≤ N) :
    score A a b ≤ score (reflect N A) (N-b) (N-a) := by
  obtain ⟨v,h,e⟩ := attain A a b
  simpa only [reflect_length,e] using (h.reflect hb).le

theorem score_reflect (h : Bounded N A) (ab : a ≤ b) (hb : b ≤ N) :
    score (reflect N A) (N-b) (N-a) = score A a b := by
  apply Nat.le_antisymm _ (reflect_le A _ hb)
  have k := reflect_le (reflect N A) (N-b) (by omega : N-a ≤ N)
  rwa [reflect_twice h,show N-(N-a) = a by omega,show N-(N-b) = b by omega] at k

theorem box_reflect (h : Bounded N A) (lr : l ≤ r) (hr : r ≤ A.length)
    (ab : a ≤ b) (hb : b ≤ N) :
    box (reflect N A) (A.length-r) (A.length-l) (N-b) (N-a) = box A l r a b := by
  rw [box,reflect_part (by omega) hr,score_reflect (h.part l r) ab hb]
  rfl

end RangeLIS

/-! Lifting witnesses from a word to points, and projecting them back. -/

namespace RangeLIS

def before (p q : Point) := p.x < q.x ∧ p.y < q.y

def Path (A : List Nat) (l r a b : Nat) (T : List Point) :=
  T.Pairwise before ∧ ∀ p ∈ T, p ∈ points A ∧ l < p.x ∧ p.x ≤ r ∧ a < p.y ∧ p.y ≤ b

variable {A C : List Nat} {p q : Point} {n l r a b : Nat} {T S : List Point}

theorem points_values (A : List Nat) : (points A).map Point.y = A := by
  rw [points,List.map_map]
  exact List.zipIdx_map_fst 1 A

theorem points_at (A : List Nat) (i : Nat) :
    (points A)[i]? = A[i]?.map (fun y => ⟨i+1,y⟩) := by
  simp [points,List.getElem?_zipIdx,Option.map_map,Nat.add_comm,Function.comp_def]

theorem points_mem : p ∈ points A ↔ ∃ i, p.x = i+1 ∧ A[i]? = some p.y := by
  rw [List.mem_iff_getElem?]
  constructor
  · rintro ⟨i,h⟩
    rw [points_at] at h
    obtain ⟨y,he,rfl⟩ := Option.map_eq_some_iff.mp h
    exact ⟨i,rfl,he⟩
  · rintro ⟨i,h,e⟩
    exact ⟨i,by rw [points_at,e,Option.map_some,←h]⟩

theorem points_sorted (A : List Nat) : (points A).Pairwise (fun x y => x.x < y.x) := by
  rw [List.pairwise_iff_getElem]
  intro i j hi hj e
  simp only [points,List.getElem_map,List.getElem_zipIdx]
  omega

theorem part_points (p : Point) (A : List Nat) (l r : Nat) :
    p ∈ part (points A) l r ↔ p ∈ points A ∧ l < p.x ∧ p.x ≤ r := by
  rw [part,List.mem_iff_getElem?,points_mem]
  constructor
  · rintro ⟨i,e⟩
    rw [List.getElem?_drop,List.getElem?_take] at e
    split at e
    · rw [points_at] at e
      obtain ⟨y,ey,rfl⟩ := Option.map_eq_some_iff.mp e
      exact ⟨⟨l+i,rfl,ey⟩,by dsimp; omega,by dsimp; omega⟩
    · contradiction
  · rintro ⟨⟨i,ex,ey⟩,lo,hi⟩
    refine ⟨i-l,?_⟩
    rw [List.getElem?_drop,show l+(i-l) = i by omega,List.getElem?_take,
      ite_eq_left (by omega),points_at,ey,Option.map_some,←ex]

theorem ordered_sublist (ht : T.Pairwise (fun x y => x.x < y.x))
    (hs : S.Pairwise (fun x y => x.x < y.x)) (sub : T ⊆ S) : T.Sublist S := by
  induction T generalizing S with
  | nil => exact List.nil_sublist _
  | cons p T ih =>
    obtain ⟨u,v,rfl⟩ := List.mem_iff_append.mp (sub (List.mem_cons_self ..))
    obtain ⟨beforeP,afterP⟩ := List.pairwise_cons.mp ht
    obtain ⟨_,ord,cmp⟩ := List.pairwise_append.mp hs
    apply List.Sublist.trans _ (List.sublist_append_right u (p::v))
    apply List.Sublist.cons_cons
    apply ih afterP (List.pairwise_cons.mp ord).2
    intro q hq
    have px := beforeP _ hq
    rcases List.mem_append.mp (sub (List.mem_cons_of_mem _ hq)) with h|h
    · have := cmp _ h p (by simp)
      omega
    · exact (List.mem_cons.mp h).resolve_left (fun e => by subst q; omega)

theorem Path.of_sublist (sub : T.Sublist (part (points A) l r))
    (ys : T.Pairwise (fun x y => x.y < y.y)) (cap : ∀ p ∈ T, a < p.y ∧ p.y ≤ b) :
    Path A l r a b T := by
  have xs := (points_sorted A).sublist (sub.trans (part_sub ..))
  constructor
  · apply List.pairwise_of_forall_sublist
    intro p q pq
    exact ⟨List.pairwise_iff_forall_sublist.mp xs pq,List.pairwise_iff_forall_sublist.mp ys pq⟩
  · intro p hp
    obtain ⟨h,lo,hi⟩ := (part_points ..).mp (sub.subset hp)
    exact ⟨h,lo,hi,cap _ hp⟩

theorem Path.in_part (h : Path A l r a b T) : T.Sublist (part (points A) l r) := by
  apply ordered_sublist (h.1.imp (fun e => e.1)) ((points_sorted A).sublist (part_sub ..))
  intro p hp
  have := h.2 _ hp
  exact (part_points ..).mpr ⟨this.1,this.2.1,this.2.2.1⟩

theorem Path.le (h : Path A l r a b T) : T.length ≤ box A l r a b := by
  have s := h.in_part.map Point.y
  simp only [part,List.map_drop,List.map_take,points_values] at s
  have j : Chain (part A l r) a b (T.map Point.y) := by
    refine ⟨s,List.pairwise_map.mpr (h.1.imp fun i => i.2),?_⟩
    intro y hy
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hy
    exact (h.2 p hp).2.2.2
  simpa only [List.length_map,box] using j.le

theorem box_attain (A : List Nat) (l r a b : Nat) :
    ∃ T, Path A l r a b T ∧ T.length = box A l r a b := by
  obtain ⟨v,⟨sub,inc,rem⟩,e⟩ := attain (part A l r) a b
  have aux : v.Sublist ((part (points A) l r).map Point.y) := by
    simpa only [part,List.map_drop,List.map_take,points_values] using sub
  obtain ⟨T,hT,rfl⟩ := List.sublist_map_iff.mp aux
  refine ⟨T,Path.of_sublist hT (List.pairwise_map.mp inc) ?_,by simpa only [List.length_map,box] using e⟩
  exact fun p hp => rem _ (List.mem_map.mpr ⟨p,hp,rfl⟩)

theorem exact_box {q : Rect} (leg : Legal n q) (A : List Nat) :
    Exact (points A) q (box A (q.l-1) q.r (q.a-1) q.b) := by
  unfold Legal at leg
  obtain ⟨T,h,e⟩ := box_attain A (q.l-1) q.r (q.a-1) q.b
  constructor
  · refine ⟨T,⟨h.in_part.trans (part_sub ..),?_,h.1.imp (fun i => i.2)⟩,e⟩
    intro p hp
    have := h.2 p hp
    unfold Rect.contains
    omega
  · rintro S ⟨sub,cap,ys⟩
    have path : Path A (q.l-1) q.r (q.a-1) q.b S := by
      apply Path.of_sublist _ ys
      · intro p hp
        have := cap _ hp
        unfold Rect.contains at this
        omega
      apply ordered_sublist ((points_sorted _).sublist sub) ((points_sorted A).sublist (part_sub ..))
      intro p hp
      have := cap p hp
      unfold Rect.contains at this
      exact (part_points ..).mpr ⟨sub.subset hp,by omega,by omega⟩
    exact path.le

end RangeLIS

/-! The permutation hypothesis supplies the size and the value range. -/

namespace RangeLIS

variable {n i y : Nat} {A : List Nat}

theorem Permutation.size (h : Permutation n A) : A.length = n := by
  simpa only [List.length_map,List.length_range] using List.Perm.length_eq h

theorem Permutation.mem (h : Permutation n A) : y ∈ A ↔ 0 < y ∧ y ≤ n := by
  rw [List.Perm.mem_iff h,List.mem_map]
  constructor
  · rintro ⟨j,hj,rfl⟩
    rw [List.mem_range] at hj
    omega
  · rintro ⟨lo,hi⟩
    exact ⟨y-1,List.mem_range.mpr (by omega),by omega⟩

theorem Permutation.bounded (h : Permutation n A) : Bounded n A := fun _ h' => h.mem.mp h'

end RangeLIS

/-!
Compare two sources whose index intervals end at the same boundary.
The floor is exclusive. Above both floors, every sublevel set of
the earlier score minus the later score is an interval.
-/

namespace RangeLIS

abbrev Curve := Nat → Nat

def Rising (s : Nat) (f g : Curve) : Prop :=
  ∀ p q, s ≤ p → p ≤ q → f p + g q ≤ f q + g p

def Valley (s : Nat) (f g : Curve) : Prop :=
  ∀ u v p q r, s ≤ p → p ≤ q → q ≤ r →
    f p + u ≤ g p + v → f r + u ≤ g r + v → f q + u ≤ g q + v

def Up (f : Curve) : Prop := ∀ p q, p ≤ q → f p ≤ f q

def insertLast (f : Curve) (x : Nat) : Curve :=
  fun y => if x ≤ y then max (f y) (f (x-1) + 1) else f y

variable {s x a b : Nat} {f g : Curve}

theorem score_up (w a) : Up (score w a) := fun _ _ => cap_mono _ _

theorem score_step (w x a) :
    score (w ++ [x]) a = if a < x then insertLast (score w a) x else score w a := by
  funext y
  rw [score_append]
  by_cases h : a < x
  · by_cases k : x ≤ y <;> simp [h,k,insertLast]
  · simp [h]

theorem Rising.valley (h : Rising s f g) : Valley s f g := by
  intro u v p q r hp _ _ _ _
  have := h q r (by omega) (by omega)
  omega

theorem Rising.both (h : Rising s f g) (hf : Up f) (hg : Up g) (hx : s < x) :
    Rising s (insertLast f x) (insertLast g x) := by
  intro p q hp pq
  unfold insertLast
  by_cases xp : x ≤ p
  · have i := h (x-1) p (by omega) (by omega)
    have j := h p q hp pq
    have k := hf p q pq
    have m := hg p q pq
    simp only [xp, Nat.le_trans xp pq, ite_true]
    omega
  · by_cases xq : x ≤ q
    · have := h p (x-1) hp (by omega)
      have := h p q hp pq
      simp only [xp, xq, ite_true, ite_false]
      omega
    · simpa only [xp,xq,ite_false] using h p q hp pq

theorem Valley.both (h : Valley s f g) (hf : Up f) (hg : Up g) (hx : s < x) :
    Valley s (insertLast f x) (insertLast g x) := by
  intro u v p q r sp pq qr hp hr
  unfold insertLast at hp hr ⊢
  have fr := hf q r qr
  by_cases xr : x ≤ r
  · rw [ite_eq_left xr,ite_eq_left xr] at hr
    by_cases xp : x ≤ p
    · have xq := Nat.le_trans xp pq
      rw [ite_eq_left xp,ite_eq_left xp] at hp
      rw [ite_eq_left xq,ite_eq_left xq]
      have gp := hg p q pq
      by_cases endok : f r + u ≤ g r + v
      · by_cases startok : f p + u ≤ g p + v
        · have := h u v p q r sp pq qr startok endok
          omega
        · have := h u v (x-1) q r (by omega) (by omega) qr (by omega) endok
          omega
      · omega
    · rw [ite_eq_right xp,ite_eq_right xp] at hp
      by_cases xq : x ≤ q
      · rw [ite_eq_left xq,ite_eq_left xq]
        have gp := hg (x-1) q (by omega)
        have fq := hf (x-1) q (by omega)
        by_cases endok : f r + u ≤ g r + v
        · have := h u v p q r sp pq qr hp endok
          by_cases w : f (x-1) + u ≤ g (x-1) + v
          · omega
          · have hh := h u v p (x-1) r sp (by omega) (by omega) hp endok
            omega
        · omega
      · rw [ite_eq_right xq,ite_eq_right xq]
        by_cases endok : f r + u ≤ g r + v
        · exact h u v p q r sp pq qr hp endok
        · exact h u v p q (x-1) sp pq (by omega) hp (by omega)
  · have xp : ¬ x ≤ p := by omega
    have xq : ¬ x ≤ q := by omega
    simp only [xp,xq,xr,ite_false] at hp hr ⊢
    exact h u v p q r sp pq qr hp hr

/-- Moving the start earlier and the floor higher can only add high jumps. -/
theorem score_rising (u w : List Nat) (hab : a ≤ b) :
    Rising b (score (u ++ w) b) (score w a) := by
  induction w using snoc_induction with
  | base =>
    rw [List.append_nil]
    intro p q _ pq
    simpa using cap_mono u b pq
  | step w x ih =>
    rw [← List.append_assoc,score_step,score_step]
    by_cases bx : b < x
    · simp only [bx,Nat.lt_of_le_of_lt hab bx,ite_true]
      exact ih.both (score_up _ _) (score_up _ _) bx
    · rw [ite_eq_right bx]
      split
      · intro p q hp pq
        have := ih p q hp pq
        have := cap_mono (u ++ w) b pq
        simp only [insertLast, show x ≤ p by omega, show x ≤ q by omega, ite_true]
        omega
      · exact ih

/-- Strong separation of jumps follows even for incomparable conditions on the floor. -/
theorem score_valley (u w : List Nat) (a b : Nat) :
    Valley (max a b) (score (u ++ w) a) (score w b) := by
  rcases Nat.le_total b a with ba|ab
  · rw [Nat.max_eq_left ba]
    exact (score_rising u w ba).valley
  rw [Nat.max_eq_right ab]
  induction w using snoc_induction with
  | base =>
    rw [List.append_nil]
    intro _ _ _ q r _ _ qr _ _
    have := cap_mono u a qr
    simp only [score_nil] at *
    omega
  | step w x ih =>
    rw [← List.append_assoc,score_step,score_step]
    by_cases bx : b < x
    · simp only [bx,Nat.lt_of_le_of_lt ab bx,ite_true]
      exact ih.both (score_up _ _) (score_up _ _) bx
    · rw [ite_eq_right bx]
      split
      · intro i j p q r sp pq qr hp hr
        simp only [insertLast,show x ≤ p by omega,show x ≤ q by omega,show x ≤ r by omega,
          ite_true] at hp hr ⊢
        have := ih i j p q r sp pq qr (by omega) (by omega)
        have := cap_mono w b pq
        omega
      · exact ih

end RangeLIS

/-!
Ordered groups of possible first values. The persistent construction
uses only the splice lemma and one new jump per inserted point.
-/

namespace RangeLIS

def start (x : Nat) (w : List Nat) : Curve :=
  fun t => if x ≤ t then score w x t + 1 else 0

def env : List Nat → Nat → Nat → Curve
  | [], _, _, _ => 0
  | x::w, a, b, t =>
    if a < x ∧ x ≤ b then max (start x w t) (env w a b t) else env w a b t

def CutWins (f g : Curve) : Prop := ∀ p q, p ≤ q → f p < g p → f q < g q

variable {w z u v : List Nat} {x y a b c d t p q : Nat}

theorem start_here (hx : a < x) (w : List Nat) (b : Nat) :
    score (x::w) a b = max (score w a b) (start x w b) := by
  simp [score,start,hx]

theorem start_le_score (w : List Nat) (h : a < x) (t) :
    start x w t ≤ score (x::w) a t := by
  rw [start_here h]
  exact Nat.le_max_right _ _

theorem start_up (x w) : Up (start x w) := by
  intro p q pq
  have := cap_mono w x pq
  unfold start
  split <;> split <;> omega

theorem env_up (w a b) : Up (env w a b) := by
  intro p q pq
  induction w with
  | nil => exact Nat.le_refl _
  | cons x w ih =>
    simp only [env]
    have := start_up x w p q pq
    split <;> omega

@[simp] theorem env_zero (w a b) : env w a b 0 = 0 := by
  induction w with
  | nil => rfl
  | cons x w ih =>
    simp only [env, start, ih]
    split
    · rw [ite_eq_right (by omega), Nat.max_self]
    · rfl

theorem env_upper (h : w = u ++ x::v) (hx : a < x) (xb : x ≤ b) (t : Nat) :
    start x v t ≤ env w a b t := by
  subst w
  induction u with
  | nil => simp [env,hx,xb]; omega
  | cons y u ih =>
    rw [List.cons_append,env]
    split <;> omega

theorem env_pick (h : 0 < env w a b t) :
    ∃ u x v, w = u ++ x::v ∧ a < x ∧ x ≤ b ∧ env w a b t = start x v t := by
  induction w with
  | nil => exact False.elim (Nat.lt_irrefl _ h)
  | cons x w ih =>
    by_cases eq : env (x::w) a b t = env w a b t
    · obtain ⟨u,y,v,hv,r,s,e⟩ := ih (by omega)
      exact ⟨x::u,y,v,by simp only [List.cons_append,hv],r,s,eq.trans e⟩
    · rw [env] at eq h ⊢
      split at eq
      · rename_i hx
        exact ⟨[],x,w,rfl,hx.1,hx.2,by rw [ite_eq_left hx]; omega⟩
      · exact False.elim (eq rfl)

theorem env_split (w : List Nat) (ab : a ≤ b) (bc : b ≤ c) (t : Nat) :
    env w a c t = max (env w a b t) (env w b c t) := by
  induction w with
  | nil => rfl
  | cons x w ih =>
    simp only [env, ih]
    split <;> split <;> split <;> omega

theorem env_empty (w : List Nat) (h : b ≤ a) (t : Nat) : env w a b t = 0 := by
  induction w with
  | nil => rfl
  | cons x w ih =>
    rw [env, ite_eq_right (by omega),ih]

theorem env_score (h : ∀ x ∈ w, x ≤ b) (a t : Nat) :
    env w a b t = score w a t := by
  induction w with
  | nil => rfl
  | cons x w ih =>
    have hx := h x (by simp)
    rw [env,ih (fun y hy => h _ (by simp [hy]))]
    by_cases ax : a < x
    · rw [ite_eq_left ⟨ax,hx⟩,start_here ax,Nat.max_comm]
    · simp [ax,score]

theorem env_le_score (w : List Nat) (a b t : Nat) :
    env w a b t ≤ score w a t := by
  induction w with
  | nil => exact Nat.le_refl _
  | cons x w ih =>
    rw [env]
    have := score_mono (List.sublist_cons_self x w) (Nat.le_refl a) (Nat.le_refl t)
    split
    · rename_i hx
      exact Nat.max_le.mpr ⟨start_le_score w hx.1 t, Nat.le_trans ih this⟩
    · exact Nat.le_trans ih this

theorem env_leaf (w : List Nat) (a t : Nat) :
    env ((a+1)::w) a (a+1) t = start (a+1) w t := by
  rw [env,ite_eq_left ⟨by omega,Nat.le_refl _⟩]
  apply Nat.max_eq_left
  by_cases h : env w a (a+1) t = 0
  · simp [h]
  obtain ⟨u,x,v,hw,ax,xa,e⟩ := env_pick (by omega : 0 < env w a (a+1) t)
  have ex : x = a+1 := by omega
  subst x
  rw [e,hw]
  have := score_mono ((List.sublist_cons_self (a+1) v).trans (List.sublist_append_right u _))
    (Nat.le_refl (a+1)) (Nat.le_refl t)
  unfold start
  split <;> omega

theorem start_cross (eq : u ++ x::w = v ++ y::z) (xy : x < y) :
    CutWins (start x w) (start y z) := by
  intro p q pq h
  have yp : y ≤ p := by
    by_cases yp : y ≤ p
    · exact yp
    · simp [start,yp] at h
  have suf : ∃ r, z = r ++ w := by
    rcases List.append_eq_append_iff.mp eq with ⟨r,_,e⟩|⟨r,_,e⟩
    · cases r with
      | nil => simp at e; omega
      | cons a r =>
        simp only [List.cons_append,List.cons.injEq] at e
        have k := score_mono (List.sublist_append_right r (y::z))
          (Nat.le_refl x) (Nat.le_refl p)
        have j := start_le_score z xy p
        rw [e.2,start,ite_eq_left (by omega)] at h
        omega
    · cases r with
      | nil => simp at e; omega
      | cons a r =>
        simp only [List.cons_append,List.cons.injEq] at e
        exact ⟨r++[x],by simpa using e.2⟩
  obtain ⟨r,rfl⟩ := suf
  have k := score_rising r w (Nat.le_of_lt xy) p q yp pq
  simp only [start,show x ≤ p by omega,yp,show x ≤ q by omega,show y ≤ q by omega,ite_true] at h ⊢
  omega

theorem env_cross (w : List Nat) (a b c : Nat) :
    CutWins (env w a b) (env w b c) := by
  intro p q pq h
  obtain ⟨u,y,v,hy,by',yc,e⟩ := env_pick (by omega : 0 < env w b c p)
  by_cases lo : env w a b q = 0
  · have := env_up w b c p q pq
    omega
  obtain ⟨s,x,t,hx,ax,xb,f⟩ := env_pick (by omega : 0 < env w a b q)
  have j := env_upper hx ax xb p
  have k := env_upper hy by' yc q
  have := start_cross (hx.symm.trans hy) (Nat.lt_of_le_of_lt xb by') p q pq (by omega)
  omega

end RangeLIS

/-!
Continue every score linearly below its floor. A disagreement above
both floors has the usual valley property. Below the higher floor
the padded curve for that floor has every possible jump.
-/

namespace RangeLIS

def padded (w : List Nat) (a : Nat) : Curve :=
  fun i => min i a + score w a i

variable {u w : List Nat} {a b c p q : Nat}

theorem score_lipschitz (w : List Nat) (a : Nat) (pq : p ≤ q) :
    score w a q + p ≤ score w a p + q := by
  induction pq with
  | refl => exact Nat.le_refl _
  | @step q _ ih =>
    change score w a (q+1) + p ≤ _
    have := cap_one w a q
    omega

theorem padded_up (w a) : Up (padded w a) := by
  intro p q pq
  have := cap_mono w a pq
  unfold padded
  omega

theorem padded_low (w : List Nat) (h : p ≤ a) : padded w a p = p := by
  rw [padded,cap_zero w h,Nat.min_eq_left h,Nat.add_zero]

theorem padded_high (w : List Nat) (h : a ≤ p) : padded w a p = a + score w a p := by
  rw [padded,Nat.min_eq_right h]

theorem padded_le (w : List Nat) (a p : Nat) : padded w a p ≤ p := by
  rcases Nat.le_total p a with le|le
  · exact Nat.le_of_eq (padded_low w le)
  · have := score_lipschitz w a le
    rw [cap_zero w (Nat.le_refl a)] at this
    rw [padded_high w le]
    omega

theorem padded_slope (w : List Nat) (a : Nat) (pq : p ≤ q) :
    padded w a q + p ≤ padded w a p + q := by
  rcases Nat.le_total p a with le|le
  · rw [padded_low w le]
    have := padded_le w a q
    omega
  · rw [padded_high w le,padded_high w (Nat.le_trans le pq)]
    have := score_lipschitz w a pq
    omega

theorem unit_floor (A : List Nat) (a b : Nat) :
    score A a b ≤ score A (a+1) b + 1 := by
  obtain ⟨v,h,e⟩ := attain A a b
  cases v with
  | nil => simp only [List.length_nil] at e; omega
  | cons x v =>
    have ax := (h.2.2 x (List.mem_cons_self ..)).1
    obtain ⟨lt,inc⟩ := List.pairwise_cons.mp h.2.1
    have t : Chain A (a+1) b v :=
      ⟨(List.sublist_cons_self ..).trans h.1,inc,
        fun i hi => ⟨by have := lt _ hi; omega,(h.2.2 _ (List.mem_cons_of_mem _ hi)).2⟩⟩
    rw [List.length_cons] at e
    have := t.le
    omega

theorem padded_step (w : List Nat) (a p : Nat) :
    padded w a p ≤ padded w (a+1) p ∧ padded w (a+1) p ≤ padded w a p + 1 := by
  rcases Nat.lt_or_ge a p with gt|le
  · have := unit_floor w a p
    have := score_mono (List.Sublist.refl w) (by omega : a ≤ a+1) (Nat.le_refl p)
    unfold padded
    omega
  · rw [padded_low w le,padded_low w (Nat.le_succ_of_le le)]
    omega

theorem padded_rising (u w : List Nat) (ab : a ≤ b) :
    Rising 0 (padded (u++w) b) (padded w a) := by
  intro p q _ pq
  rcases Nat.le_total b p with le|le
  · have := score_rising u w ab p q le pq
    unfold padded
    omega
  · rw [padded_low (u++w) le]
    rcases Nat.le_total q b with hi|hi
    · rw [padded_low (u++w) hi]
      have := padded_slope w a pq
      omega
    · have h := score_rising u w ab b q (Nat.le_refl _) hi
      have s := padded_slope w a le
      rw [cap_zero (u++w) (Nat.le_refl b)] at h
      unfold padded at s ⊢
      omega

theorem padded_valley (u w : List Nat) (a b : Nat) :
    Valley 0 (padded (u++w) a) (padded w b) := by
  rcases Nat.le_total b a with le|le
  · exact (padded_rising u w le).valley
  intro i j p q r _ pq qr left right
  rcases Nat.le_total q b with qb|bq
  · have h := padded_slope (u++w) a pq
    rw [padded_low w (Nat.le_trans pq qb)] at left
    rw [padded_low w qb]
    omega
  have t : padded (u++w) a (max b p) + i ≤ padded w b (max b p) + j := by
    rcases Nat.le_total b p with bp|pb
    · rwa [Nat.max_eq_right bp]
    · rw [Nat.max_eq_left pb,padded_low w (Nat.le_refl b)]
      have := padded_slope (u++w) a pb
      rw [padded_low w pb] at left
      omega
  have h := score_valley u w a b (a+i) (b+j) (max b p) q r (by omega) (by omega) qr
  unfold padded at t right ⊢
  exact by have := h (by omega) (by omega); omega

end RangeLIS
