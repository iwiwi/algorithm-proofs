module

public import RangeMode.AgTestRun
public import RangeMode.AgRefs
public import RangeMode.AgAggregate

@[expose] public section

namespace RangeMode.AG
open RAM Machine

variable {I J : Type} {e : Env I} {g : Env J} {f : J → I}
  {n x : I → Nat} {v : I → Tape}

theorem Know.literalMod (e : Env I) (z : Nat) :
    Know e (fun i => z%2^(e.a i).w) := by
  intro k ρ _
  refine ⟨Block.lit k z,1,?_⟩
  intro i r m _ _
  refine ⟨put r k (z%2^(e.a i).w),?_,EqTo.after (Nat.le_refl _) _ _,by simp [put]⟩
  intro pc P hs _
  have ht : Trace (e.a i) P ⟨pc,r,m⟩ (exec (e.a i).w ⟨pc,r,m⟩ (.const k z)) 1 :=
    Trace.step hs.one trivial (EqTo.refl _ _)
  exact ⟨1,Nat.le_refl _,ht⟩

theorem Know.fetch (he : Room e) (hx : Know e x) (q : Program)
    (u : I → Option Instr → Nat)
    (absent : Know e (fun i => u i none))
    (present : ∀ ins∈q, Know e (fun i => u i (some ins))) :
    Know e (fun i => u i q[x i]?) := by
  induction q generalizing x with
  | nil => simpa using absent
  | cons a q ih =>
    have hu := ih (hx.sub he.one) (fun b hb => present b (List.mem_cons_of_mem _ hb))
    apply (hx.eqIf (Know.zero e) (present a (List.mem_cons_self ..)) hu).congr
    intro i
    cases x i <;> simp

theorem Access.padded (h : Access e n v (fun _ => 0)) (hn : Know e n)
    (hv : ∀ i j, n i≤j → v i j=0) : Instant e v := by
  constructor
  intro J g f j hf hj
  apply Know.casesLE (hn.pull hf) hj
  · exact (Know.zero _).congr (fun k => (hv _ _ k.property).symm)
  exact h.get (hf.trans (g.on_refines _)) (hj.cut _) (fun k => k.property)

namespace Monitor

structure Limits (e : Env I) (q : Program) (h U w : I → Nat) : Prop where
  room : Room e
  width : ∀ i, w i=(e.a i).w
  store : Know e h
  top : Know e U
  words : Word e (fun i => 1+extent q+U i)

structure Visible (e : Env I) (q : Program) (s : I → State) : Prop where
  pc : Know e (fun i => (s i).pc)
  registers : Access e (fun _ => extent q) (fun i => (s i).reg) (fun _ => 0)
  memory : Instant e (fun i => (s i).mem)
  bound : ∀ i, (s i).pc<extent q

variable {s : I → State} {q : Program} {h U w : I → Nat}

theorem Limits.pull (p : Limits e q h U w) (hf : Refines e g f) :
    Limits g q (fun i => h (f i)) (fun i => U (f i)) (fun i => w (f i)) :=
  ⟨p.room.pull hf,fun i => (p.width _).trans (by rw [hf.same]),p.store.pull hf,
   p.top.pull hf,p.words.pull hf⟩

theorem Visible.pull (p : Visible e q s) (hf : Refines e g f) :
    Visible g q (fun i => s (f i)) :=
  ⟨p.pc.pull hf,p.registers.pull hf,p.memory.pull hf,fun _ => p.bound _⟩

theorem Limits.lit (p : Limits e q h U w) (j : Nat) (hj : j≤extent q) :
    Know e (fun _ => j) :=
  Know.lit _ (p.words.le (by intro i; omega))

theorem Visible.reg (p : Visible e q s) (a : Limits e q h U w)
    (j : Nat) (hj : j<extent q) : Know e (fun i => (s i).reg j) :=
  p.registers.get (Refines.refl e) (a.lit j (Nat.le_of_lt hj)) (fun _ => hj)

theorem Visible.allowed (p : Visible e q s) (a : Limits e q h U w)
    {ins : Instr} (hi : ins∈q) : Flag e (fun i => safe (h i) (U i) (s i) ins) := by
  have hn := member hi
  cases ins with
  | load d j =>
    simp only [footprint] at hn
    exact Flag.lt a.room (p.reg a j (by omega)) a.top
  | store j b =>
    simp only [footprint] at hn
    have hx := p.reg a j (by omega)
    exact (Flag.lt a.room hx a.top).and ((Flag.le a.room a.store hx).or
      (Flag.eq a.room (p.memory.atKey hx) (p.reg a b (by omega))))
  | _ => exact a.room.one

end Monitor

end RangeMode.AG
