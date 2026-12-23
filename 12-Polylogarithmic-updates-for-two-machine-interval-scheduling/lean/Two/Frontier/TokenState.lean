module
public import Two.Frontier.Token

@[expose] public section
namespace Two.Token
open Agenda Keys Duo

def blank : Token := ⟨fun _ => [],fun _ => empty,fun _ => 0⟩

/-- The job in each view is the current one or has been erased. -/
structure Live (P : Int) (H : Nat) (d : Agenda) (s : List Job) (t : Token) : Prop where
  zero : t.job 0 = []
  empty : t.key 0 = Keys.empty
  latest : t.job d.len = s
  sub : ∀ i, i ≤ d.len → t.job i=[] ∨ t.job i=s
  start : ∀ i, 1 ≤ i → i ≤ d.len → t.job (i-1)=t.job i ∨
    (t.job (i-1)=[] ∧ t.key i=peg P (t.job i))
  ok : ∀ i, i ≤ d.len → Inside P (t.key i)
  amount : ∀ i, 1 ≤ i → i ≤ d.len → (t.key i).size ≤ t.width i
  copy : ∀ i, 1 ≤ i → i ≤ d.len → t.width i=0 → t.key i=Keys.empty
  wide : ∀ i, 1 < i → i ≤ d.len → H*(t.key i).size ≤ t.width i ∧
    (t.width i=0 ∨ H ≤ t.width i)

def initial (P : Int) (s : List Job) (n : Nat) : Token :=
  ⟨fun i => if i=0 then [] else s,
    fun i => if i=0 then empty else peg P s,fun i => if i=1 then n else 0⟩

variable {P : Int} {s : List Job} {t : Token} {d : Agenda} {H n i : Nat}

theorem vacant (P : Int) (d : Agenda) : blank.Live P H d [] :=
  ⟨rfl,rfl,rfl,fun _ _ => .inl rfl,fun _ _ _ => .inl rfl,fun _ _ _ m => (not_mem _ m).elim,
    fun _ _ _ => Nat.le_refl _,fun _ _ _ _ => rfl,fun _ _ _ => ⟨by change H*0≤0; simp,.inl rfl⟩⟩

theorem begin (hp : 0<P) (s : List Job) (m : 0<n) : (initial P s n).Live P H Agenda.initial s := by
  have q (k : Nat) (u : 1 ≤ k) (h : k ≤ Agenda.initial.len) : k=1 := Nat.le_antisymm h u
  refine ⟨rfl,rfl,rfl,?_,?_,?_,?_,?_,fun _ h k => False.elim (Nat.not_lt_of_le k h)⟩
  · intro i _; by_cases e : i=0
    · exact .inl (ite_eq_left e)
    exact .inr (ite_eq_right e)
  · intro i h e; rw [q _ h e]; exact .inr ⟨rfl,rfl⟩
  · intro i _; by_cases e : i=0
    · rw [e]; exact fun _ z => (not_mem _ z).elim
    simp only [initial,ite_eq_right e]; exact peg_ok hp _
  · intro i h e; rw [q _ h e]; exact Nat.le_trans (size P s) m
  · intro i h e a; rw [q _ h e] at a; exact (Nat.ne_of_gt m a).elim

theorem Live.each (v : t.Live P H d s) (m : Two.Valid s) (l : s.length ≤ 1)
    (e : i ≤ d.len) : Two.Valid (t.job i) ∧ (t.job i).length ≤ 1 := by
  rcases v.sub i e with k|k
  · rw [k]; simp [Two.Valid]
  · rw [k]; exact ⟨m,l⟩

theorem Live.valid (v : t.Live P H d s) (hp : 0<P) (p : Large H)
    (m : Two.Valid s) (l : s.length ≤ 1) : (t.tape P d).Valid P H 1 0 d := by
  have u (i : Nat) (k : i ≤ d.len) :=
    nice hp (v.each m l k).1 (v.each m l k).2 (v.ok _ k)
  have z : Marks.blank.Tiny := ⟨Nat.zero_le _,Nat.zero_le _,Nat.zero_le _⟩
  refine ⟨?_,fun i k => (u i k).1,fun i k => (u i k).2,?_,?_,fun _ _ _ => z,?_,fun i k => Settled.small (u i k).1.tags (by exact Nat.zero_le _),
    fun _ _ _ _ => id,?_,fun _ _ _ _ h => (not_mem _ h).elim,fun _ _ => Nat.zero_le _,
    fun _ h k => ⟨Nat.le_refl _,Nat.le_trans (v.wide _ h k).1 (Nat.le_add_right ..)⟩,?_,?_⟩
  · simp only [tape,v.zero,v.empty]; rfl
  · intro i h k
    simp only [tape]
    rcases v.start i h k with a|⟨a,b⟩
    · rw [a]; exact linkSame _ (v.ok i k) _
    rw [a]
    exact openPeg hp (v.each m l k).1 (v.each m l k).2 (v.ok _ k) (by rw [b]; exact fun _ => id)
  · intro i h k
    have y : (t.key i).size ≤ d.span t.width i :=
      Nat.le_trans (v.amount i h k) (d.width_le ..)
    have a := Nat.le_trans y (p.minAmp 5 0 _)
    have b : (t.key i).size ≤ resource H 0 (d.after t.width i) (d.span t.width i) (decide (i=1)) :=
      Nat.le_trans y (Resource.width p)
    refine ⟨⟨?_,Nat.zero_le _,Nat.zero_le _⟩,z.modest ..,?_,p.groupMin ..,z.light ..,
      by rw [Nat.one_mul]; exact p.minAmp ..,Face.small (u i k).1 z _ _ _⟩
    · exact Nat.le_trans a (amp_mono _ _ _ (Nat.le_add_right ..))
    · exact Nat.le_trans b (p.minAmp ..)
  · intro i h k e
    have e : t.width i=0 := Nat.eq_zero_of_le_zero (Nat.le_trans (d.width_le ..) (Nat.le_of_eq e))
    have b := v.copy i h k (by omega)
    have u : t.job (i-1)=t.job i := by
      rcases v.start i h k with w|⟨w,g⟩
      · exact w
      rw [w]; rw [b] at g
      cases f : t.job i with
      | nil => rfl
      | cons j r =>
        simp [f,peg,Keys.empty,Keys.one] at g
    simp only [tape,b,u]; rfl
  · intro i h u
    refine ⟨?_,Nat.zero_le _,Nat.zero_le _⟩
    exact Nat.le_trans (v.amount i h u) (Nat.le_trans
      (Nat.le_trans (Nat.le_add_right ..) (Nat.le_add_right ..)) (p.minAmp ..))

  · intro i h k
    have j := v.each m l k
    have e := v.each m l (Nat.le_trans (Nat.sub_le i 1) k)
    refine ⟨⟨t.job (i-1),t.job i,j.1,?_,?_,?_,?_⟩,t.key i,?_,?_⟩
    · rcases v.start i h k with a|⟨a,_⟩
      · rw [a]; exact List.Sublist.refl _
      rw [a]; exact List.nil_sublist _
    · have w : (t.key i).size ≤ (t.tape P d).space d i :=
        Nat.le_trans (v.amount i h k) (d.width_le ..)
      rcases v.start i h k with a|⟨a,b⟩
      · rw [a,Nat.sub_self]; exact Nat.zero_le _
      rw [b] at w
      cases f : t.job i with
      | nil => simp
      | cons z s =>
        rw [f] at w
        have h : (z::s).length ≤ 1 := by rw [←f]; exact j.2
        exact Nat.le_trans (Nat.sub_le ..) (Nat.le_trans h w)
    · simp only [ofJobs,one hp j.1 j.2]; rfl
    · simp only [ofJobs,one hp e.1 e.2]; rfl
    · simp only [tape]
      rcases v.start i h k with a|⟨a,b⟩
      · rw [a]; exact (linkSame _ (v.ok i k) _).kept
      rw [a]
      exact (openPeg hp j.1 j.2 (v.ok _ k) (by rw [b]; exact fun _ => id)).kept
    rw [Nat.one_mul]
    exact Nat.le_trans (v.amount i h k) (Nat.le_trans (d.width_le ..) (p.minAmp ..))
  · intro i h k
    exact Nat.le_trans (v.amount i h k)
      (Nat.le_trans (d.width_le ..) (Nat.le_trans (p.groupMin ..) (Nat.le_mul_of_pos_left _ (by decide))))

theorem clean (P : Int) (d : Agenda) : blank.tape P d = Ribbon.nil := by
  have h : d.after blank.width = fun _ => 0 := funext (d.plainZero)
  rw [tape,h]
  rfl

end Two.Token
