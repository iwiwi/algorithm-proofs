module

public import Interval.FormatWord

@[expose] public section

namespace Interval.Live
open Direct
open RAM Eval Phys
open OrderedKeys (Token Tree Slots finish LegalStream)
variable {τ : Domain}

namespace Engine

set_option Elab.async false

namespace Format

/-- All physical record categories. Types in the heads denote
their referenced objects. Referents have their own charges. -/
structure Representation (τ : Domain) : Prop where
  layouts : Rooms τ
  sequences : Lists τ
  arrays : ∀ z : Cell τ, external cell z = 0
  plans : ∀ p : Plan τ, external branch p+1 = planCells p
  hosts : ∀ t : Tree τ, children spatial t + Host.present t = vertices t
  slots : ∀ s : Slots τ, children trie s + (1-Host.hole s) = nodes s
  handles : ∀ q : Online.Reply τ, external reply q = q.server.pool.free.length
  paths : ∀ {a b : Port} (k : Frame τ a b), (owner k).length ≤ k.buffers
  temps : ∀ x : Config τ .finished, used x = scratch x

theorem representation (τ : Domain) : Representation τ :=
  ⟨rooms τ, lists τ, fun z => (cell.exactRent z).trans rfl, branch_bill,
    spatial_count,trie_count,public_buffers,owner_bill,used_ok⟩

/-- End-to-end interval scheduling on the finite comparison machine.

No information about future requests or history length is supplied
to start, edit or read. In every execution the clock suffices, every
encoded record fits, every operand stays in range and all loans have
live backing. The total includes cached reads and final reclamation. -/
theorem scheduler (n : Nat) (pos : 0 < n) (d : List (Online.Span τ))
    (es : List (Online.Request τ)) (size : d.length ≤ n)
    (legal : Online.Admissible n (Online.initial d) (Online.initPool d) es) :
    let w := Eval.byCapacity n pos
    let r := Online.start w d
    let u := Online.usage w r es
    let x := totals w (.start (Online.initial d)) r (labeling d.length) es
    (Online.initial d).map Job.key = List.range d.length ∧
    (Online.initial d).map (Online.endpoints (τ:=τ)) = d ∧
    Online.Checks w (Online.initial d) r es ∧
    Trace w (Registers.canonical n pos) (.start (Online.initial d)) r (labeling d.length) es ∧
    Representation τ ∧ Fields w r es ∧ Layout.Fixed n ∧
    Registers.Arithmetic (Registers.scale w (Registers.canonical n pos)) ∧
    Registers.span n < 2^Registers.bits n ∧
    x.acquired = x.released + u.disposal ∧
    x.steps + 2*x.acquired = u.work + u.disposal ∧
    u.work + u.disposal ≤
      Device.limit*(n.log2+2)*(d.length+1) + Device.limit*(n.log2+2)^3*es.length +
        (2*d.length+3) + 4*es.length ∧
    u.peak ≤ 8*Device.limit*n := by
  obtain ⟨keys,coord,exactly,runs,work,space,fixed,arithmetic,width⟩ :=
    Online.scheduler n pos d es size legal
  have run := measured (opening (w:=Eval.byCapacity n pos) (d:=d) size) exactly runs
  have words := widths run exactly (by intro i e; cases e)
    (by change 2*d.length+3 ≤ 2*n+3; omega)
  obtain ⟨conserve,bill⟩ := balanced run
  simp only [Engine.Action.old,Engine.Action.prior,labeling,Nat.zero_add] at conserve bill
  refine ⟨keys,coord,exactly,run,representation τ,words,fixed,arithmetic,width,
    ?_,?_,work,space⟩
  all_goals simp only [labeling]; omega

end Format
end Engine
end Interval.Live
