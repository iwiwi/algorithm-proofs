module
public import Reach.SocketTrace

@[expose] public section

/-! Gauge conversion on every explicit triple, including the newly materialized auxiliary edges. -/
namespace Reach.Sockets
open Alg Contours Signs Sweeps
variable {n i j k x y z : Nat} {a b d : Bool} {L M : List Mesh} {W U : Mesh}
  {l r : List Arc} {p q s t : Sheet Nat} {T : PredV Nat} {E H : Net Nat}
  {f g : Nat → Bool} {c : Frame Nat}

theorem union_sym (l L) : Sym (union l L) := by
  rintro ⟨x,a⟩ ⟨y,b⟩ (e|⟨W,m,t⟩)
  · exact .inl (graph_sym _ _ _ e)
  exact .inr ⟨W,m,by cases a <;> cases b <;> exact t⟩

theorem paths (h : Pure (union l L)) (a : real x) (b : real y) :
    Path (plain (union l L)) x y ↔ Path (Brush.present (assemble l L)) x y := by
  rw [Brush.present,(union_sym l L).plain_iff _ _ false,(graph_sym _).plain_iff _ _ false]
  exact exists_congr fun _ => signed_paths h a b

theorem supply (z : Cert E (union l L) T) (h : Pure (union l L)) (r : ∀ x, T x → real x) :
    Cert E (graph (assemble l L)) T :=
  ⟨z.trueDeck,graph_sym _,
   fun _ _ a b => (z.proj _ _ a b).trans (paths h (r _ a) (r _ b)),
   fun _ _ a b j => (z.signs _ _ a b j).trans (signed_paths h (r _ a) (r _ b))⟩

def sign (f : Nat → Bool) (e : Arc) : Arc :=
  (e.1,e.2.1,e.2.2 ^^ f e.1 ^^ f e.2.1)

def feed (f : Nat → Bool) (l : List Arc) (L : List Mesh) := (assemble l L).map (sign f)

theorem sign_equiv (a b c d e : Bool) :
    (e ^^ c ^^ d) = (a ^^ b) ↔ e = ((a ^^ c) ^^ (b ^^ d)) := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> decide

theorem graph_map (f l) : graph (l.map (sign f)) = gauge f (graph l) := by
  funext p q; apply propext
  rw [graph,List.mem_map,gauge,graph]
  constructor
  · rintro ⟨⟨x,y,b⟩,m,k⟩
    simp only [sign,Prod.mk.injEq,sign_equiv] at k
    obtain ⟨rfl,rfl,rfl⟩ := k
    exact m
  intro m
  refine ⟨_,m,Prod.ext rfl (Prod.ext rfl ?_)⟩
  exact (sign_equiv ..).mpr rfl

theorem feed_cert (z : Cert E (union l L) T) (h : Pure (union l L))
    (r : ∀ x, T x → real x) (f) :
    Cert (gauge f E) (graph (feed f l L)) T := by
  rw [feed,graph_map]
  exact (supply z h r).rebase f

noncomputable def repair (c f l L) := mesh c (feed f l L)

theorem repair_cert (z : Cert E (union l L) T) (h : Pure (union l L))
    (r : ∀ x, T x → real x) (w : Drawn c T (gauge f E)) :
    Cert (gauge f E) (net (repair c f l L)) T ∧
      Publish.Ordinary (gauge f E) T (plain (net (repair c f l L))) :=
  ⟨certified w (feed_cert z h r f),ordinary w (feed_cert z h r f)⟩

end Reach.Sockets
