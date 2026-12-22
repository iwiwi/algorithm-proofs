module
public import Planar.SPlan

@[expose] public section

namespace Planar.SCPU
open QPiece QCircuit QCircuit.Layout QArtificial Target Cell RExtension
variable {D E W : Nat}

noncomputable def Site.response (s : Site) (w : s.Weight) (x y : s.p.V) :=
  decode s.fee (s.p.distance w x y)

theorem Site.correct (s : Site) (W : Nat) (w : s.Weight) (h : s.p.n ≤ s.cap) (x y : s.p.V) :
    (s.large W w).cost x y / Code.scale (enlarge s.pad s.p.h (W*W)) s.cap = s.p.distance w x y :=
  (s.high W).correct s.p.G h (s.p.correct w x y) (s.p.correct _ x y)

noncomputable def Problem.response (a : Problem D E) (w : Weights a.m) (x y : Fin a.n) :=
  a.site.response (a.prices w) (a.old x) (a.old y)

theorem Problem.exact (a : Problem D E) {w : Weights a.m} (h : a.legal w) (x y : Fin a.n) :
    Exact (graph a.g) w x y (a.response w x y) :=
  QArtificial.answer a.g a.ok h a.big (a.site.p.correct (a.prices w) (a.old x) (a.old y))

namespace Ctx
variable {I : Type} {G : Ctx I} {s : I → Site} {q : ∀ i, Branch (s i)}
    {w : ∀ i, (s i).Weight} {t fee v : I → Nat}
    {x y : ∀ i, (s i).p.V}

theorem Idx.decode (u : G.Idx fee) (l : G.Idx v) :
    G.Fast (fun i => nat (encode (QArtificial.decode (fee i) (v i)))) := by
  refine (cond (l.lt u) l.increment.1 (Idx.const _ 0).1).same ?_
  intro i;by_cases h : v i < fee i <;> simp [QArtificial.decode,h,encode]

theorem Assembly.ask (u : G.Assembly W q w t)
    (h : G.Bound (fun i => (q i).C.len+(q i).C.dimension) t) (v : G.Count t)
    (l : G.Idx (fun i => (s i).a.v (x i))) (m : G.Idx (fun i => (s i).a.v (y i))) :
    G.Paid (fun i => nat (((s i).large W (w i)).cost (x i) (y i))) t := by
  have r : G.Route u.deck (fun i => [x i,y i]) :=
    ⟨u.family,⟨u.family.code,l.1.pair (m.1.pair G.null)⟩,Small.const G 2⟩
  exact r.answer (x:=x) (y:=y) u.each h v (fun _ => List.mem_cons_self)
    (fun _ => List.mem_cons_of_mem _ List.mem_cons_self) l m

theorem Assembly.reply (u : G.Assembly W q w t)
    (h : G.Bound (fun i => (q i).C.len+(q i).C.dimension) t) (v : G.Count t)
    (p : ∀ i, (s i).p.n ≤ (s i).cap)
    (l : G.Idx (fun i => (s i).a.v (x i))) (m : G.Idx (fun i => (s i).a.v (y i))) :
    G.Paid (fun i => nat (encode ((s i).response (w i) (x i) (y i)))) t := by
  have a := u.scene.size w
  let d i := ((s i).large W (w i)).cost (x i) (y i)
  let r i := nat (d i)
  have z : (G.extend r).Idx d := ⟨G.localVal r,a.point u.legal x y⟩
  apply (u.ask (x:=x) (y:=y) h v l m).finish
  exact (u.scene.fee.ext r).decode ((z.div (u.scene.scale.ext r)).same
    (fun i => (s i).correct W (w i) (p i) (x i) (y i)))

theorem Planned.reply {a : I → Problem D E} {w : ∀ i, Weights (a i).m}
    {x y : ∀ i, Fin (a i).n} (u : G.Planned a W)
    (z : G.Assembly (s:=fun i => (a i).site) W (fun i => (a i).branch)
      (fun i => (a i).prices (w i)) (fun i => (a i).z^15))
    (l : G.Idx (fun i => (x i).val)) (m : G.Idx (fun i => (y i).val)) :
    G.Paid (fun i => nat (encode ((a i).response (w i) (x i) (y i)))) (fun i => (a i).z^15) :=
  Assembly.reply (s:=fun i => (a i).site) (q:=fun i => (a i).branch)
    (w:=fun i => (a i).prices (w i)) (t:=fun i => (a i).z^15) (W:=W) (x:=fun i => (a i).old (x i)) (y:=fun i => (a i).old (y i))
    z u.size.cost (u.size.unit.count.pow 15) (fun i => (a i).board.p.vertices)
    (u.old (x:=x) l) (u.old (x:=y) m)

end Ctx
end Planar.SCPU
