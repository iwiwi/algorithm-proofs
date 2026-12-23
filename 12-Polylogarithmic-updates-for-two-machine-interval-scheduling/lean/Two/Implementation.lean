module
public import Two.Physical
public import Two.Cache
public import Two.Simulation
public import Two.Interpreter

@[expose] public section
namespace Two.RAM

open Machine

variable {n k b w i used oldUsed R S V total : Nat} {s : List Job} {u : Request}
  {A : Algorithm} {x y : Cell} {z : Value} {us : List Request}

theorem given_job (j : Job) : Represents (rawJob j) (Two.rawJob j) :=
  .pair (.sym _) (.pair (.sym _) (.sym _))

theorem given_list (s : List Job) : Represents (rawList s) (Two.rawList s) := by
  induction s with
  | nil => exact .nil
  | cons j _ ih => exact .pair (given_job j) ih

theorem given_edit (u : Request) : Represents (rawEdit u) (Two.rawEdit u) := by
  cases u with
  | erase i => exact .pair (.num _) (.sym _)
  | insert j => exact .pair (.num _) (given_job j)

theorem export_list (h : Represents z (Two.rawList s)) : z = rawList s := by
  induction s generalizing z with
  | nil => exact h.isNil.mpr rfl
  | cons j l ih =>
    obtain ⟨_,_,rfl,f,t⟩ := h.split
    obtain ⟨_,_,rfl,r,d⟩ := f.split
    obtain ⟨_,_,rfl,p,q⟩ := d.split
    cases r; cases p; cases q
    rw [ih t]
    rfl

variable {width : Nat}

theorem delivered (f : width ≤ bits (n+1)) (m : Nat) :
    width*delivery n m ≤ Two.delivery n m := by
  have t := Nat.mul_le_mul_right (16*bits (n+1)*(m+1)) f
  refine Nat.le_trans t (Nat.le_of_eq ?_)
  rw [Two.delivery,Nat.pow_two]
  ac_rfl

theorem start (f : width ≤ bits (n+1)) (h : Two.Opened A n s x b) :
    ∃ z a, Opened width A n s z a ∧ Represents z x ∧ width*a ≤ 16*b := by
  obtain ⟨_,r,rfl⟩ := h
  obtain ⟨_,_,u,t,c⟩ := simulate f (Nat.le_refl _) r (given_list s)
  refine ⟨_,_,⟨_,u,rfl⟩,t,?_⟩
  rw [Nat.mul_add]
  have := delivered f s.length
  omega

theorem listing (p : 1 ≤ width) (h : Two.Listed A s x R k) (r : Represents z x)
    (d : 16*R ≤ S) : Listed width A s z S k := by
  obtain ⟨jobs,q,t,run,u,v,f,e,c⟩ := h
  obtain ⟨_,i,y,b,w⟩ := simulate (by decide : 1 ≤ 2) p run r
  rw [Nat.one_mul] at w
  rw [export_list b] at y
  refine ⟨jobs,q,i,y,u,v,f,e,Nat.le_trans ?_ (Nat.mul_le_mul_right _ d)⟩
  rw [Nat.mul_assoc]
  omega

theorem report (p : 1 ≤ width) (f : width ≤ bits (n+1))
    (a : A.report = .right) (h : Two.Counted A n s x R b)
    (r : Represents z x) (d : 16*R ≤ S) :
    ∃ v, Counted width A n s z S v ∧ width*v ≤ b := by
  obtain ⟨k,t,run,v,e,c⟩ := h
  have u := listing p c r d
  rw [a] at run
  cases run
  obtain ⟨_,_,rfl,_,h⟩ := r.split
  rw [h.isNum] at u ⊢
  refine ⟨_,⟨k,?_,v,rfl,u⟩,?_⟩
  · rw [a]; exact .right
  rw [e,Nat.mul_add,Nat.mul_one]
  exact Nat.add_le_add (delivered f _) f

theorem edit (f : width ≤ bits (n+1)) (h : Two.Edited A n u s x oldUsed y i w)
    (r : Represents z x) (q : width*used ≤ 16*oldUsed) :
    ∃ v j g, Edited width A n u s z used v j g ∧ Represents v y ∧
      width*j ≤ 16*i ∧ width*g ≤ 16*w := by
  have := delivered f 0
  cases h with
  | keep a =>
    obtain ⟨_,_,m,c,l⟩ := simulate f (Nat.le_refl _) a (.pair r (given_edit u))
    obtain ⟨_,_,rfl,b,d⟩ := c.split
    rw [b.isNum] at m
    refine ⟨_,_,_,.keep m,d,?_⟩
    simp only [Nat.mul_add]
    omega
  | renew a b v =>
    obtain ⟨_,_,m,c,l⟩ := simulate f (Nat.le_refl _) a (.pair r (given_edit u))
    obtain ⟨_,_,rfl,bit,h⟩ := c.split
    rw [bit.isNum,export_list h] at m
    obtain ⟨_,_,w,r',k⟩ := start f v
    refine ⟨_,_,_,.renew m b w,r',k,?_⟩
    simp only [Nat.mul_add]
    omega

theorem history (p : 1 ≤ width) (f : width ≤ bits (n+1)) (a : A.report = .right)
    (h : Two.Trace A n R V s us x oldUsed total)
    (r : Represents z x) (q : width*used ≤ 16*oldUsed) {cap : Nat} (space : 16*V ≤ cap)
    (rate : 16*R ≤ S) :
    ∃ g, Trace width A n S (cap/width) s us z used g ∧ width*g ≤ 16*total := by
  induction us generalizing s x z oldUsed used total with
  | nil =>
    obtain ⟨l,t⟩ := h
    refine ⟨0,⟨(Nat.le_div_iff_mul_le p).mpr ?_,rfl⟩,by simp⟩
    rw [Nat.mul_comm]; omega
  | cons u rest ih =>
    obtain ⟨_,stored,_,d,_,b,c,e,t,h⟩ := h
    obtain ⟨_,billed,fee,m,v,j,l⟩ := edit f b r q
    obtain ⟨d',w',z'⟩ := report p f a c v rate
    have hb : width*(billed+d') ≤ 16*(stored+d) := by
      rw [Nat.mul_add]; exact Nat.le_trans (Nat.add_le_add j z') (by
        rw [Nat.mul_add]; omega)
    obtain ⟨tail,g,k⟩ := ih h v hb
    refine ⟨fee+d'+tail,⟨_,_,_,_,_,m,w',(Nat.le_div_iff_mul_le p).mpr ?_,rfl,g⟩,?_⟩
    · rw [Nat.mul_comm,Nat.mul_add width,Nat.mul_add width]; omega
    rw [Nat.mul_add width,Nat.mul_add width]; omega

theorem execute {C : Nat} (g : Two.SchedulesOnline A k C) : SchedulesOnline A (16*k) (16*C) := by
  refine ⟨g.1,?_⟩
  intro n s us c a width p f
  have scale (p m : Nat) : 16*(k*bits (n+1)^p*m) ≤ 16*k*bits (n+1)^p*m :=
    Nat.le_of_eq (by simp only [Nat.mul_assoc])
  obtain ⟨_,_,d,_,o,b,l,u,t⟩ := g.2 n s us c a
  obtain ⟨z,i,w,v,q⟩ := start f o
  have rate : 16*C ≤ 16*C := Nat.le_refl _
  obtain ⟨d',rep,b'⟩ := report p f g.1 b v rate
  obtain ⟨x,e,r⟩ := history p f g.1 u v
    (show width*(i+d') ≤ 16*_ by rw [Nat.mul_add width]; omega) (scale 9 _) rate
  have u := Nat.add_le_add (scale 6 (s.length+1)) (scale 9 us.length)
  refine ⟨z,i,d',x,w,rep,?_,e,?_⟩
  · rw [Nat.mul_add width]; have := scale 6 (s.length+1); omega
  rw [Nat.mul_add width,Nat.mul_add width]; omega

/-- The programs run on finite trees with fully counted dictionary visits. -/
theorem implemented : ∃ k C, SchedulesOnline scheduler k C := by
  obtain ⟨k,C,h⟩ := cached_schedule
  exact ⟨16*k,16*C,execute h⟩

end Two.RAM
