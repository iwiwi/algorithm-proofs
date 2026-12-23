module
public import Two.Frontier.Allocate

@[expose] public section
namespace Two.Machine
open Keys

variable {I : Type} {D : Context I} {c : I → Zone} {m : I → Nat}

theorem range_seek (t : Tape) (z : Int) (h : Nat) {x : Int} (u : z ≤ x) :
    t.dom.next x (z+2^h-1)=(t.range z h).next x (z+2^h-1) := by
  have b := next_spec t.dom x (z+2^h-1)
  symm
  apply next_iff
  refine ⟨?_,fun y g => b.le y ((Tape.mem_range ..).mp g).1⟩
  rcases b.hit with k|⟨a,k,j⟩
  · exact .inl k
  exact .inr ⟨(Tape.mem_range ..).mpr ⟨a,by omega,by omega⟩,k,j⟩

def Nav.list (v : Nav 1 D c) :
    Stream 2 D (fun i => (c i).jobs.length+1) (fun i => (c i).jobs) (jobsRep I) := by
  let k := fun i => (c i).t.range (c i).z (c i).h
  have z := v.tape.raiseTo 2
  have w := v.endpt.sub (Word.int _ 1)
  have q (i : I) : Span (k i) (c i).z ((c i).z+2^(c i).h-1) := by
    have := twoPos (c i).h
    exact ⟨by omega,fun x h => by have := (Tape.mem_range ..).mp h; omega⟩
  have b : Stream 2 D (fun i => (k i).size+1) (fun i => (k i).list) (numbers I) := by
    apply enumerate v.start.next w q
    intro J E e r y a h
    exact ((z.atCtx r).table.next a (w.atCtx r)).eq (fun i => range_seek _ _ _ (h i).1)
  have u : Stream 2 D (fun i => (c i).jobs.length+1) (fun i => (k i).down) (numbers I) :=
    b.reverse.adjust (.le (fun i => by simp [k,Zone.jobs,Tape.region,Keys.down,Keys.size]))
  apply u.map (fun i => (c i).t.wave (c i).P)
  intro J E e r x h a
  have t := z.atCtx r
  exact (t.wave (t.per.square.word (fun i => (t.ok i).inside)
    (fun i => ((Tape.mem_range ..).mp ((mem_down ..).mp (h i))).1) a)).bytes

def Nav.scan (v : Nav 1 D c) (pay : ∀ i, (c i).jobs.length+1 ≤ m i) :
    Probe 2 D m (fun i => (c i).P) (fun i => (c i).jobs) Job := by
  refine ⟨v.per.next,fun i => (v.ok i).legal.valid,v.jobCount,_,fun _ j => [j],jobsRep I,
    v.list.adjust (.le pay),?_,?_⟩
  · intro i
    simp
  intro J E e r a h y
  have z : Spot 2 E (fun j => (c (e j)).P) (fun j => [a j]) :=
    ⟨fun j x m => by rw [List.mem_singleton.mp m]; exact (v.ok _).legal _ (h j),
      fun _ => Nat.le_refl _,y.raiseTo 2⟩
  exact z.fibre (v.per.next.atCtx r)

def Nav.sendInitial (v : Nav 1 D c) (h : ∀ i, 0<(c i).h) :
    Work 2 D (fun i => (c i).jobs.length+1) (fun i => childFields (c i)) := by
  have z : Nav 1 D (fun i => ZoneStart ((c i).kid false)) := by
    have y := v.height.natSub (m:=fun _ => 1) (Word.int D 1)
    exact ⟨fun i => startOk ((v.ok i).child (h i) false),v.width,
      (v.per.read.read.both y.read).both
        ((v.start.read.both (SignalRead.constant (Word.int D 0)).read).both v.tape.read)⟩
  apply v.allocate (v.scan (fun _ => Nat.le_refl _)) (z.scan ?_)
  intro i
  change ((c i).kid false).jobs.length+1≤_
  rw [Zone.split (h i),List.length_append]
  omega

end Two.Machine
