module
public import Reach.Assembly
public import Reach.Recursive

@[expose] public section

/-! Two lower-bound searches per monotone piece. In a cyclic pivot
block the original targets before and after the pole are two such pieces,
even when the pivot is the first or last surviving target. -/
namespace Reach.Linear
open Same Publish Prune

abbrev Band := Nat × Nat
def used (L : List Band) (i : Nat) := ∃ a b, (a,b) ∈ L ∧ a ≤ i ∧ i < b
def inside (n : Nat) (L : List Band) := ∀ a b, (a,b) ∈ L → a ≤ b ∧ b ≤ n

def channel (f : Nat → Nat) (n l r : Nat) (R : Range) : Band :=
  let t := Bands.spanBounds R
  (Bands.lower f t.1 (n.log2+1) l r,Bands.lower f t.2 (n.log2+1) l r)

variable {l r n p i j : Nat} {f : Nat → Nat} {v : List Nat}

theorem channel_spec (o : Bands.Ordered f n) (lr : l ≤ r) (rn : r ≤ n)
    (R : Range) :
    let (a,b) := channel f n l r R
    l ≤ a ∧ a ≤ b ∧ b ≤ r ∧ ∀ i, a ≤ i ∧ i < b ↔
      l ≤ i ∧ i < r ∧ contains R (f i) = true := by
  let t := Bands.spanBounds R
  have wide : r < l + 2^(n.log2+1) := by
    have h := Nat.lt_log2_self (n := n)
    omega
  have ord : t.1 ≤ t.2 := (Bands.span_ok R 0).1
  obtain ⟨a,b,lo⟩ := Bands.boundary o t.1 lr rn wide
  obtain ⟨c,d,hi⟩ := Bands.boundary o t.2 lr rn wide
  have cross : Bands.lower f t.1 (n.log2+1) l r ≤ Bands.lower f t.2 (n.log2+1) l r := by
    by_cases h : Bands.lower f t.2 (n.log2+1) l r < r
    · have e := lo _ c h
      have g := hi _ c h
      omega
    · omega
  refine ⟨a,cross,d,?_⟩
  intro k
  rw [(Bands.span_ok R _).2]
  change _ ↔ l ≤ k ∧ k < r ∧ t.1 ≤ f k ∧ f k < t.2
  constructor
  · rintro ⟨x,y⟩
    have q := Nat.le_trans a x
    have u := Nat.lt_of_lt_of_le y d
    exact ⟨q,u,Nat.le_of_not_gt (fun h => (Nat.not_lt.mpr x) ((lo k q u).mp h)),
      (hi k q u).mpr y⟩
  · rintro ⟨q,u,x,y⟩
    exact ⟨Nat.le_of_not_gt (fun h => (Nat.not_lt.mpr x) ((lo k q u).mpr h)),
      (hi k q u).mp y⟩

def splitAtPole (v : List Nat) (p : Nat) :=
  Bands.lower (point v) p (v.length.log2+1) 0 v.length

def linearize (n p : Nat) (v : List Nat) (R : Range) : List Band :=
  let m := splitAtPole v p
  if R.isSome then
    [channel (fun j => n+point v j-p) v.length 0 m R,
     channel (fun j => point v j-p) v.length m v.length R]
  else []

theorem monotone (o : Ordered n v) : Bands.Ordered (point v) v.length := by
  intro a b h k
  rcases Nat.eq_or_lt_of_le h with rfl|u
  · exact Nat.le_refl _
  · exact Nat.le_of_lt (o.inc a b u k)

theorem cyclic (o : Ordered n v) (p : Nat) (R : Range) :
    inside v.length (linearize n p v R) ∧
    ∀ i, i < v.length →
      (used (linearize n p v R) i ↔ contains R (offset n p (point v i)) = true) := by
  have ord := monotone o
  have w : v.length < 0 + 2^(v.length.log2+1) := by
    rw [Nat.zero_add]
    exact Nat.lt_log2_self
  obtain ⟨lo,hi,pos⟩ := Bands.boundary ord p (Nat.zero_le v.length) (Nat.le_refl _) w
  let k := splitAtPole v p
  have pre : Bands.Ordered (fun i => n+point v i-p) v.length :=
    fun a b h z => Nat.sub_le_sub_right (Nat.add_le_add_left (ord _ _ h z) _) _
  have post : Bands.Ordered (fun i => point v i-p) v.length :=
    fun a b h z => Nat.sub_le_sub_right (ord _ _ h z) _
  obtain ⟨_,a,b,first⟩ := channel_spec pre (l := 0) (r := k) (Nat.zero_le _) hi R
  obtain ⟨_,c,d,last⟩ := channel_spec post (l := k) (r := v.length) hi (Nat.le_refl _) R
  by_cases some : R.isSome = true
  · let A := channel (fun j => n+point v j-p) v.length 0 k R
    let B := channel (fun j => point v j-p) v.length k v.length R
    have eq : linearize n p v R = [A,B] := by simp [linearize,some,A,B,k]
    rw [eq]
    constructor
    · intro x y h
      simp only [List.mem_cons,List.not_mem_nil,or_false] at h
      rcases h with h|h
      · rw [show x = A.1 from congrArg Prod.fst h,show y = A.2 from congrArg Prod.snd h]
        exact ⟨a,Nat.le_trans b hi⟩
      · have h1 := congrArg Prod.fst h
        have h2 := congrArg Prod.snd h
        rw [show x = B.1 from h1,show y = B.2 from h2]
        exact ⟨c,d⟩
    · intro x xl
      have char : used [A,B] x ↔ (A.1 ≤ x ∧ x < A.2) ∨ (B.1 ≤ x ∧ x < B.2) := by
        constructor
        · rintro ⟨u,w,m,a1,b1⟩
          simp only [List.mem_cons,List.not_mem_nil,or_false] at m
          rcases m with h|h
          · exact .inl (h ▸ (show (u,w).1 ≤ x ∧ x < (u,w).2 from ⟨a1,b1⟩))
          · exact .inr (h ▸ (show (u,w).1 ≤ x ∧ x < (u,w).2 from ⟨a1,b1⟩))
        · rintro (h|h)
          · exact ⟨_,_,List.mem_cons_self,h⟩
          · exact ⟨_,_,List.mem_cons_of_mem _ List.mem_cons_self,h⟩
      rw [char]
      dsimp only [A,B,channel]
      rw [first,last]
      have cmp : point v x < p ↔ x < k := pos x (Nat.zero_le _) xl
      by_cases front : p ≤ point v x
      · have t : k ≤ x := Nat.le_of_not_gt (mt cmp.mpr (Nat.not_lt.mpr front))
        simp [offset,front,t,xl,Nat.not_lt.mpr t]
      · have g := cmp.mp (Nat.lt_of_not_ge front)
        simp [offset,front,g,Nat.not_le.mpr g]
  · have e : R = none := by cases R <;> simp_all
    subst R
    simp [linearize,inside,used,contains]

theorem size (n p : Nat) (v : List Nat) (R : Range) :
    (linearize n p v R).length = if R.isSome then 2 else 0 := by
  cases R <;> rfl

end Reach.Linear
