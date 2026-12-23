module
public import Two.Frontier.Collect

@[expose] public section

variable {δ : Nat}
namespace Two.Machine
open Cell Keys Duo Change

variable {I : Type} {D : Context I} {P : I → Int} {b : I → Bool} {x : I → Face} {s : I → Site}

def nilIndex (D : Context I) : Fast δ D (fun _ => Keys.empty.index) :=
  (Batch.empty D).store

def nilBook (D : Context I) : Fast δ D (fun _ => catalog Book.blank) :=
  (nilIndex D).both ((nilIndex D).both (nilIndex D))

def nilSamples (D : Context I) (P : I → Int) (a : I → Triple) :
    Fast δ D (fun i => Window.null.moves (P i) (a i)) := by
  simp only [Window.moves,Two.sheet,Two.sample,Two.mirror,Two.reflects,Window.null,Book.all,Book.blank,void_union,void_projection,
    empty_table]
  have p := (Fast.empty (d:=δ) D).both (Fast.empty D)
  exact p.both (p.both p)

def copyVisible (P : I → Int) (f : Fast δ D (fun i => signList (x i).signs)) :
    Fast δ D (fun i => visible (P i) (x i).copy) := by
  have y : Fast δ D (fun i => (x i).copy.book.all.index) := by
    simp only [Face.copy,Face.book,Window.null,Book.blank,Book.all,void_union]
    exact nilIndex _
  exact ((nilBook D).both (((nilIndex D).both (nilIndex D)).both f)).both (y.both (nilSamples D P _))

def copySite (f : Fast δ D (fun i => packedSite (P i) (b i) (s i))) :
    Fast δ D (fun i => packedSite (P i) (b i) (s i).echo) :=
  (copyVisible P (x:=fun i => (s i).face (P i) (b i)) f.left.left.right.right).both f.right

def unitVisible (D : Context I) (P : I → Int) :
    Fast δ D (fun i => visible (P i) Face.unit) := copyVisible P (x:=fun _ => Face.unit) (nilBook D)

def unitView (D : Context I) (P : I → Int) (hp : ∀ i, 0<P i) :
    PublicView δ D P (fun _ => Face.unit) :=
  ⟨fun _ => Face.pure _,unitVisible D P,Interrogate.neutral _ hp⟩

def unitSite (D : Context I) (P : I → Int) (b : I → Bool) :
    Fast δ D (fun i => packedSite (P i) (b i) Site.unit) := by
  have v := nilIndex (δ:=δ) D
  simp only [packedSite,Site.unit_face]
  exact (unitVisible D P).both ((SignalRead.empty D).read.both
    ((Fast.bitConst _ false).both (v.both ((nilBook D).both (v.both (v.both v))))))

theorem voidDiff (s : Keys) : s.diff s = empty := by ext; simp
theorem voidDelta (s : Book) : BookDelta ⟨s,s⟩ = Book.blank := by
  simp only [BookDelta,voidDiff,Book.blank]

def stillPacket (D : Context I) (x : I → Face) :
    Fast δ D (fun i => message (same (x i)) Notice.quiet) := by
  simp only [message,faceDelta,map,same,voidDiff,voidDelta]
  exact (nilBook D).both ((nilIndex D).both
    ((nilBook D).both ((nilIndex D).both (nilBook D))))

end Two.Machine
