module
public import Two.Frontier.GroveRead

@[expose] public section
namespace Two.Machine
open Cell Keys Agenda Calendar

variable {I : Type} {D : Context I} {s : I → Dimensions} {g : I → Grove}
  {t : I → Tape} {e : I → Edit}

def Scheme.load (v : Scheme D s) (u : TapeRead 1 D (fun i => (s i).P) t) :
    Work 3 D (fun i => (t i).size+1) (fun i => (Grove.prepare (s i) (t i)).bytes (s i)) := by
  have pos (i : I) := Nat.succ_pos (t i).size
  apply ((u.read.raiseTo 3).weaken pos).both
  apply (((Word.int _ 0).read.both (Fast.nil D)).weaken pos).both
  apply (v.nav u).grow.weaken
  intro i
  change ((t i).region (s i).P 0 (levels (s i).P)).length+1≤_
  rw [(u.ok i).whole,Tape.jobs_length]; exact Nat.le_refl _

def GroveRead.update (v : GroveRead D s g) (u : EditRead 1 D (fun i => (s i).P) e)
    (h : ∀ i, (s i).room ((g i).age+1)) :
    Work 3 D (fun i => (g i).due (s i) (e i)) (fun i => ((g i).edit (s i) (e i)).bytes (s i)) := by
  let w := fun i => (g i).walk (s i) (e i)
  have j (i : I) : (w i).Valid (g i).frames := (v.good i).ready (u.ok i) (h i)
  have pay (i : I) := (v.good i).pay (u.ok i) (h i)
  have pos (i : I) := Nat.le_trans (j i).base (pay i)
  have r := v.tape.change u
  apply ((r.read.raiseTo 3).weaken pos).save 1
  intro E k y
  apply ((y.raiseTo 3).weaken pos).both
  apply (((v.counter.atCtx k).raiseTo 3).weaken pos).save 1
  intro F l p
  apply ((p.raiseTo 3).weaken pos).both
  have t : Word 1 F (fun i => (w i).k) :=
    ⟨p.left,Short.nat ((v.state.clock.mono (fun i => (j i).tick.stop)).atCtx (k.comp l))⟩
  have q := k.comp l
  have u' : TapeRead 1 F (fun i => (s i).P) (fun i => (g i).tape.change (e i)) :=
    ⟨v.scheme.per.atCtx q,r.ok,y.atCtx l⟩
  have z : Journey 3 F w (fun i => (g i).frames) :=
    ⟨j,((v.scheme.atCtx q).nav u').raiseTo 3,(v.state.atCtx q).raiseTo 3,
      (v.clock.atCtx q).raiseTo 3,t.raiseTo 3,(u.key.atCtx q).raiseTo 3,Fast.bitTest (Fast.bitConst _ false)⟩
  exact z.run.left.weaken pay

end Two.Machine
