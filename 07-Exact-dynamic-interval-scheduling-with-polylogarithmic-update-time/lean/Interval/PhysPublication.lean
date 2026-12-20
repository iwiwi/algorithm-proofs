module

public import Interval.PhysWorker

@[expose] public section

namespace Interval.Live
open Direct
open RAM Eval Width
open OrderedKeys (Token Tree Slots finish)
variable {τ : Domain}

namespace Phys

structure Matches (n : Nat) (q : State τ) (s : Store τ) : Prop where
  clean : Clean (boundFor n) q.mem
  ctl : Represents n q.mem q.ctl s.core
  age : q.age = s.age
  seed : q.seed = s.seed
  delta : q.delta = s.delta
  cache : q.cached = s.cached
  fits : q.mem.length ≤ 5*s.live

/-- Link a concrete publication to its resource account. The cycle is
a proof witness only. It names the very same output and released prefix. -/
structure Published (h : Heap τ) (w : Params) (v : Transaction τ) (cap : Room)
    (z : Publication τ) (r : Result (Store τ)) : Prop where
  matchState : Matches w.n z.state r.state
  answer : z.state.cached = r.answer
  cycle : ∃ c : Cycle h w v cap r, c.final.cells = z.state.mem ∧ c.freed = z.dropped

variable {h : Heap τ} {w : Params} {p : State τ} {s : Store τ} {u v : Transaction τ}
  {cap : Room} {z : Publication τ} {r : Result (Store τ)} {q m : Operation τ}

def Matches.resident (a : Matches w.n p s) : Resident s :=
  ⟨p.mem,⟨p.ctl.stack,a.ctl.root⟩,a.clean.order,a.fits⟩

theorem answer_ok {before : Heap τ} (a : Executes (boundFor w.n) w.n h q u)
    (age seed delta drop work arena temp : Nat)
    (cycle : Cycle before w v cap (finishResult w u.core age seed delta work arena temp))
    (mem : cycle.final.cells = q.mem) (freed : cycle.freed = drop) :
    Published before w v cap (answer q age seed delta drop)
      (finishResult w u.core age seed delta work arena temp) ∧
    (answer q age seed delta drop).code = (Eval.answer u.core age seed delta).code := by
  have read := readCount_eq a.grow.clean.order a.out.root
  have cache := (congrArg Proc.value read).trans (count_ok u.core.frames).eq
  have fits := cycle.final.fits
  rw [mem] at fits
  exact ⟨⟨⟨a.grow.clean,a.out,rfl,rfl,rfl,cache,fits⟩,cache,⟨cycle,mem,freed⟩⟩,
    by simp only [answer,Eval.answer,read]⟩

theorem Published.recode {y : Publication τ} (x : Published h w v cap z r)
    (eq : y.state = z.state) (e : y.dropped = z.dropped) :
    Published h w v cap y r := by
  obtain ⟨p,q,c,mem,f⟩ := x
  exact ⟨eq.symm ▸ p,by rw [eq,q],⟨c,by rw [eq,mem],f.trans e.symm⟩⟩

theorem stay_ok (a : Matches w.n p s) (b : Executes (boundFor w.n) w.n p.mem q v)
    (fast : v.heap ≤ 2*v.work) :
    Published p.mem w v (reserveFor s.live v none)
      (answer q (s.age+1) s.seed (s.delta+v.heap) 0)
      (finishResult w v.core (s.age+1) s.seed (s.delta+v.heap) v.work (s.live+v.heap) v.temp) ∧
    (answer q (s.age+1) s.seed (s.delta+v.heap) 0).code =
      (Eval.answer v.core (s.age+1) s.seed (s.delta+v.heap)).code :=
  answer_ok b _ _ _ _ _ _ _ (RAM.stay a.resident b.arena fast) rfl rfl

theorem switch_ok {e : Proc (Packet (Core τ))}
    (a : Matches w.n p s) (b : Executes (boundFor w.n) w.n p.mem q v)
    (fast : v.heap ≤ 2*v.work) (fresh : Runs (boundFor w.n) w.n [] m e)
    (eq : e.value = ⟨u.core,u.heap⟩) (paid : u.heap ≤ 2*u.work) (age : Nat) :
    Published p.mem w v (reserveFor s.live v (some u)) (install m age q.mem.length)
      (finishResult w u.core age u.heap 0 (v.work+u.work) (s.live+v.heap+u.heap)
        (max v.temp u.temp)) ∧
    (install m age q.mem.length).code = (Eval.install age e).code := by
  have c := fresh.execute eq
  let cy := RAM.switch (w:=w) a.resident b.arena fast c.arena paid age
  obtain ⟨yes,cost⟩ := answer_ok c _ _ _ q.mem.length _ _ _ cy rfl rfl
  simp only [install,Eval.install,c.heap,eq]
  exact ⟨yes.recode rfl rfl,by simp only [wrap,cost,fresh.code]⟩

end Phys
end Interval.Live
