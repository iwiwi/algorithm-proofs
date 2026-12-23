module

public import Convolution.Chunks.Gaps

@[expose] public section
set_option autoImplicit false

/-! The same offset correction is used when loading a new checkpoint
and when answering the next two equality questions. -/

namespace MSSC.Chunks

def takeAway (n d : Nat) (f a : Table) :=
  support (cube n) (fun s => f s - a s * (2:Int)^d)

def load (x : Input) (r : Data) (j d : Nat) (z : Table) : Data :=
  (takeAway x.n d (x.leftAt j) r.a, takeAway x.n d (x.rightAt j) r.b,
   takeAway x.n d z r.c, r.tags.map fun t => t * (2:Int)^d)

def atStart (x : Input) (r : Data) (i j : Nat) :=
  load x r j (j-i) (x.state j)

def atStep (x : Input) (r : Data) (i j : Nat) :=
  load x r (j+1) (j-i+1) (threshold x.n (x.state j) 0)

def Data.matchAt (r : Data) (a b s : Mask) (c : Int) :=
  ∃ t ∈ r.tags, r.a a + r.b b = r.c s + t + c

variable {x : Input} {r : Data} {i j : Nat} {s a b : Mask} {c : Int}

theorem both (hs : s ∈ cube x.n) (hc : Cut a b s) : a ∈ cube x.n ∧ b ∈ cube x.n :=
  ⟨mem_cube.mpr (hc.len.1.trans (mem_cube.mp hs)),mem_cube.mpr (hc.len.2.trans (mem_cube.mp hs))⟩

theorem load_match (hs : s ∈ cube x.n) (hc : Cut a b s) (j d : Nat) (z : Table) :
    (load x r j d z).matchAt a b s c ↔
      ∃ t ∈ r.offsets a b s d, x.sumAt j a b - z s = t + c := by
  obtain ⟨ha,hb⟩ := both hs hc
  simp only [Data.matchAt,load,Data.a,Data.b,Data.c,Data.tags,takeAway,support_on _ ha,
    support_on _ hb,support_on _ hs,Data.offsets,mapped,Input.sumAt,Int.add_mul,Int.sub_mul]
  exact exists_congr fun _ => and_congr_right fun _ => by omega

theorem Valid.load (v : Valid x i r) (h : i ≤ j) (e : j ≤ x.b+1)
    (hs : s ∈ cube x.n) (hc : Cut a b s) (hp : near c) :
    (atStart x r i j).matchAt a b s c ↔ gap x j a b s = c :=
  (load_match hs hc _ _ _).trans (v.extend h e hs hc c hp).symm

theorem Valid.hit (v : Valid x i r) (h : i ≤ j) (e : j < x.b+1)
    (hs : s ∈ cube x.n) (hc : Cut a b s) (hp : near c) :
    (atStep x r i j).matchAt a b s c ↔ x.sumAt (j+1) a b = 2*x.state j s+c := by
  have hz := Input.sum_step e a b
  have hw := v.extend h (Nat.le_of_lt e) hs hc
  have ht : 2*gap x j a b s - 2 ≤ x.sumAt (j+1) a b - 2*x.state j s ∧
      x.sumAt (j+1) a b - 2*x.state j s ≤ 2*gap x j a b s + 2 := by unfold gap; omega
  rw [atStep,load_match hs hc,threshold,support_on _ hs,Int.add_zero]
  apply Iff.trans _ ((next_test hw ht hp).symm.trans (by omega))
  simp only [Data.offsets,mapped,Int.pow_succ,Int.mul_assoc]

def Data.ask (r : Data) (n w : Nat) (t c : Int) : Query :=
  ⟨n,w+3,r.a,r.b,support (cube n) (fun s => r.c s + t + c)⟩

def Data.answer (r : Data) (n w : Nat) (c : Int) :=
  support (cube n) (fun s => total r.tags fun t => (r.ask n w t c).result s)

theorem answer_nz {n w : Nat} (hs : s ∈ cube n) :
    r.answer n w c s ≠ 0 ↔ ∃ a b, Cut a b s ∧ r.matchAt a b s c := by
  rw [Data.answer,support_on _ hs,total_nz]
  · constructor
    · rintro ⟨t,ht,he⟩
      obtain ⟨u,v,hc,hz⟩ := (Query.result_nonzero (q:=r.ask n w t c) hs).mp he
      exact ⟨u,v,hc,t,ht,by simpa only [Data.ask,support_on _ hs] using hz⟩
    · rintro ⟨u,v,hc,t,ht,he⟩
      refine ⟨t,ht,(Query.result_nonzero (q:=r.ask n w t c) hs).mpr ⟨u,v,hc,?_⟩⟩
      simpa only [Data.ask,support_on _ hs] using he
  · intro t _
    rw [Query.result_eq (q:=r.ask n w t c) hs]
    exact total_nn fun _ _ => total_nn fun _ _ => Chart.values_nn ..

theorem Valid.advance (v : Valid x i r) (h : i ≤ j) (e : j < x.b+1) (w : Nat) :
    let u := atStep x r i j
    support (cube x.n) (fun s => selectValue (x.state j s) (u.answer x.n w 0 s)
      (u.answer x.n w 1 s)) = x.state (j+1) := by
  intro u
  funext s
  by_cases hs : s ∈ cube x.n
  · have eq (c : Int) (hc : near c) : u.answer x.n w c s = 0 ↔
        (x.query j (x.state j) c).result s = 0 := by
      suffices h₁ : u.answer x.n w c s ≠ 0 ↔ (x.query j (x.state j) c).result s ≠ 0 from
        by simpa using not_congr h₁
      rw [answer_nz hs,Input.query_hit _ _ hs]
      exact exists_congr fun _ => exists_congr fun _ =>
        and_congr_right fun hcut => v.hit h e hs hcut hc
    simp only [Input.state,Input.step,support_on _ hs,selectValue,
      eq 0 (by unfold near; omega),eq 1 (by unfold near; omega)]
  · simp [Input.state,Input.step,support,hs]

end MSSC.Chunks
