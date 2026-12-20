module

public import Interval.FormatEntry

@[expose] public section

namespace Interval.Live
open Direct
open RAM Eval Phys
open OrderedKeys (Token Tree Slots finish LegalStream)
variable {τ : Domain}

namespace Engine

set_option Elab.async false

namespace Format

set_option maxHeartbeats 3000000

def entryPack : (Σ a, Req τ a) → Sigma (Input τ)
  | ⟨_,.first a0 a1 a2 a3⟩ => ⟨.first,(a0,a1,a2,a3)⟩
  | ⟨_,.border a0 a1 a2 a3⟩ => ⟨.border,(a0,a1,a2,a3)⟩
  | ⟨_,.meld a0 a1 a2 a3 a4⟩ => ⟨.meld,(a0,a1,a2,a3,a4)⟩
  | ⟨_,.clip a0 a1 a2 a3 a4⟩ => ⟨.clip,(a0,a1,a2,a3,a4)⟩
  | ⟨_,.merge a0 a1 a2 a3⟩ => ⟨.merge,(a0,a1,a2,a3)⟩
  | ⟨_,.dye a0 a1 a2 a3⟩ => ⟨.dye,(a0,a1,a2,a3)⟩
  | ⟨_,.spread a0 a1 a2 a3 a4⟩ => ⟨.spread,(a0,a1,a2,a3,a4)⟩
  | ⟨_,.mask a0 a1 a2 a3⟩ => ⟨.mask,(a0,a1,a2,a3)⟩
  | ⟨_,.fuse a0 a1 a2 a3⟩ => ⟨.fuse,(a0,a1,a2,a3)⟩
  | ⟨_,.slice a0 a1 a2 a3⟩ => ⟨.slice,(a0,a1,a2,a3)⟩
  | ⟨_,.assemble a0 a1 a2⟩ => ⟨.assemble,(a0,a1,a2)⟩
  | ⟨_,.point a0 a1 a2 a3⟩ => ⟨.point,(a0,a1,a2,a3)⟩
  | ⟨_,.inverse a0 a1 a2 a3 a4 a5⟩ => ⟨.inverse,(a0,a1,a2,a3,a4,a5)⟩
  | ⟨_,.suffix a0 a1 a2 a3 a4⟩ => ⟨.suffix,(a0,a1,a2,a3,a4)⟩
  | ⟨_,.prefixPart a0 a1 a2 a3 a4⟩ => ⟨.prefixPart,(a0,a1,a2,a3,a4)⟩
  | ⟨_,.span a0 a1 a2 a3 a4⟩ => ⟨.span,(a0,a1,a2,a3,a4)⟩
  | ⟨_,.locate a0 a1 a2 a3⟩ => ⟨.locate,(a0,a1,a2,a3)⟩
  | ⟨_,.earlier a0 a1 a2 a3 a4⟩ => ⟨.earlier,(a0,a1,a2,a3,a4)⟩
  | ⟨_,.tall a0 a1 a2⟩ => ⟨.tall,(a0,a1,a2)⟩
  | ⟨_,.observe a0 a1 a2 a3⟩ => ⟨.observe,(a0,a1,a2,a3)⟩
  | ⟨_,.seek a0 a1 a2 a3⟩ => ⟨.seek,(a0,a1,a2,a3)⟩
  | ⟨_,.ask a0 a1 a2 a3 a4 a5⟩ => ⟨.ask,(a0,a1,a2,a3,a4,a5)⟩
  | ⟨_,.probe a0 a1 a2 a3 a4⟩ => ⟨.probe,(a0,a1,a2,a3,a4)⟩
  | ⟨_,.both a0 a1 a2 a3 a4 a5⟩ => ⟨.both,(a0,a1,a2,a3,a4,a5)⟩
  | ⟨_,.joinTest a0 a1 a2 a3 a4⟩ => ⟨.joinTest,(a0,a1,a2,a3,a4)⟩
  | ⟨_,.changeTest a0 a1 a2 a3 a4 a5 a6⟩ => ⟨.changeTest,(a0,a1,a2,a3,a4,a5,a6)⟩
  | ⟨_,.emit a0 a1 a2 a3 a4 a5⟩ => ⟨.emit,(a0,a1,a2,a3,a4,a5)⟩
  | ⟨_,.send a0 a1 a2 a3 a4⟩ => ⟨.send,(a0,a1,a2,a3,a4)⟩
  | ⟨_,.plan a0 a1 a2⟩ => ⟨.plan,(a0,a1,a2)⟩
  | ⟨_,.compile a0 a1 a2 a3⟩ => ⟨.compile,(a0,a1,a2,a3)⟩
  | ⟨_,.repair a0 a1 a2 a3 a4 a5⟩ => ⟨.repair,(a0,a1,a2,a3,a4,a5)⟩
  | ⟨_,.copy a0 a1 a2 a3⟩ => ⟨.copy,(a0,a1,a2,a3)⟩
  | ⟨_,.append a0 a1⟩ => ⟨.append,(a0,a1)⟩
  | ⟨_,.enumerate a0 a1 a2⟩ => ⟨.enumerate,(a0,a1,a2)⟩
  | ⟨_,.partition a0 a1⟩ => ⟨.partition,(a0,a1)⟩
  | ⟨_,.construct a0 a1 a2 a3 a4 a5⟩ => ⟨.construct,(a0,a1,a2,a3,a4,a5)⟩
  | ⟨_,.rejoin a0 a1 a2 a3 a4 a5 a6 a7 a8 a9⟩ => ⟨.rejoin,(a0,a1,a2,a3,a4,a5,a6,a7,a8,a9)⟩
  | ⟨_,.revise a0 a1 a2 a3 a4 a5 a6⟩ => ⟨.revise,(a0,a1,a2,a3,a4,a5,a6)⟩
  | ⟨_,.move a0 a1 a2 a3 a4 a5 a6⟩ => ⟨.move,(a0,a1,a2,a3,a4,a5,a6)⟩
  | ⟨_,.sweep a0 a1 a2 a3 a4⟩ => ⟨.sweep,(a0,a1,a2,a3,a4)⟩
  | ⟨_,.owns a0 a1 a2 a3⟩ => ⟨.owns,(a0,a1,a2,a3)⟩
  | ⟨_,.collect a0 a1 a2⟩ => ⟨.collect,(a0,a1,a2)⟩
  | ⟨_,.reframe a0 a1 a2 a3 a4 a5⟩ => ⟨.reframe,(a0,a1,a2,a3,a4,a5)⟩
  | ⟨_,.evacuate a0 a1 a2 a3 a4⟩ => ⟨.evacuate,(a0,a1,a2,a3,a4)⟩
  | ⟨_,.pop a0 a1 a2 a3 a4 a5⟩ => ⟨.pop,(a0,a1,a2,a3,a4,a5)⟩
  | ⟨_,.push a0 a1 a2 a3 a4 a5⟩ => ⟨.push,(a0,a1,a2,a3,a4,a5)⟩
  | ⟨_,.carry a0 a1 a2 a3 a4 a5 a6⟩ => ⟨.carry,(a0,a1,a2,a3,a4,a5,a6)⟩
  | ⟨_,.lookup a0 a1 a2⟩ => ⟨.lookup,(a0,a1,a2)⟩
  | ⟨_,.assign a0 a1 a2 a3⟩ => ⟨.assign,(a0,a1,a2,a3)⟩
  | ⟨_,.tabulate a0 a1⟩ => ⟨.tabulate,(a0,a1)⟩
  | ⟨_,.bisect a0 a1⟩ => ⟨.bisect,(a0,a1)⟩
  | ⟨_,.weave a0 a1⟩ => ⟨.weave,(a0,a1)⟩
  | ⟨_,.sort a0 a1⟩ => ⟨.sort,(a0,a1)⟩
  | ⟨_,.map a0⟩ => ⟨.map,a0⟩
  | ⟨_,.split a0 a1⟩ => ⟨.split,(a0,a1)⟩
  | ⟨_,.select a0 a1⟩ => ⟨.select,(a0,a1)⟩
  | ⟨_,.flatten a0⟩ => ⟨.flatten,a0⟩
  | ⟨_,.concat a0 a1⟩ => ⟨.concat,(a0,a1)⟩
  | ⟨_,.inject a0 a1⟩ => ⟨.inject,(a0,a1)⟩
  | ⟨_,.replace a0 a1⟩ => ⟨.replace,(a0,a1)⟩
  | ⟨_,.insert a0 a1⟩ => ⟨.insert,(a0,a1)⟩
  | ⟨_,.retire a0 a1⟩ => ⟨.retire,(a0,a1)⟩
  | ⟨_,.setup a0 a1⟩ => ⟨.setup,(a0,a1)⟩
  | ⟨_,.route a0 a1 a2 a3⟩ => ⟨.route,(a0,a1,a2,a3)⟩
  | ⟨_,.stage a0 a1 a2 a3⟩ => ⟨.stage,(a0,a1,a2,a3)⟩
  | ⟨_,.build a0 a1⟩ => ⟨.build,(a0,a1)⟩
  | ⟨_,.reset a0 a1 a2⟩ => ⟨.reset,(a0,a1,a2)⟩
  | ⟨_,.refresh a0 a1⟩ => ⟨.refresh,(a0,a1)⟩
  | ⟨_,.width a0 a1⟩ => ⟨.width,(a0,a1)⟩
  | ⟨_,.read a0 a1⟩ => ⟨.read,(a0,a1)⟩
  | ⟨_,.init a0 a1⟩ => ⟨.init,(a0,a1)⟩
  | ⟨_,.edit a0 a1 a2⟩ => ⟨.edit,(a0,a1,a2)⟩
  | ⟨_,.query a0⟩ => ⟨.query,a0⟩

def entryOpen : Sigma (Input τ) → (Σ a, Req τ a)
  | ⟨.first,(a0,a1,a2,a3)⟩ => ⟨_,.first a0 a1 a2 a3⟩
  | ⟨.border,(a0,a1,a2,a3)⟩ => ⟨_,.border a0 a1 a2 a3⟩
  | ⟨.meld,(a0,a1,a2,a3,a4)⟩ => ⟨_,.meld a0 a1 a2 a3 a4⟩
  | ⟨.clip,(a0,a1,a2,a3,a4)⟩ => ⟨_,.clip a0 a1 a2 a3 a4⟩
  | ⟨.merge,(a0,a1,a2,a3)⟩ => ⟨_,.merge a0 a1 a2 a3⟩
  | ⟨.dye,(a0,a1,a2,a3)⟩ => ⟨_,.dye a0 a1 a2 a3⟩
  | ⟨.spread,(a0,a1,a2,a3,a4)⟩ => ⟨_,.spread a0 a1 a2 a3 a4⟩
  | ⟨.mask,(a0,a1,a2,a3)⟩ => ⟨_,.mask a0 a1 a2 a3⟩
  | ⟨.fuse,(a0,a1,a2,a3)⟩ => ⟨_,.fuse a0 a1 a2 a3⟩
  | ⟨.slice,(a0,a1,a2,a3)⟩ => ⟨_,.slice a0 a1 a2 a3⟩
  | ⟨.assemble,(a0,a1,a2)⟩ => ⟨_,.assemble a0 a1 a2⟩
  | ⟨.point,(a0,a1,a2,a3)⟩ => ⟨_,.point a0 a1 a2 a3⟩
  | ⟨.inverse,(a0,a1,a2,a3,a4,a5)⟩ => ⟨_,.inverse a0 a1 a2 a3 a4 a5⟩
  | ⟨.suffix,(a0,a1,a2,a3,a4)⟩ => ⟨_,.suffix a0 a1 a2 a3 a4⟩
  | ⟨.prefixPart,(a0,a1,a2,a3,a4)⟩ => ⟨_,.prefixPart a0 a1 a2 a3 a4⟩
  | ⟨.span,(a0,a1,a2,a3,a4)⟩ => ⟨_,.span a0 a1 a2 a3 a4⟩
  | ⟨.locate,(a0,a1,a2,a3)⟩ => ⟨_,.locate a0 a1 a2 a3⟩
  | ⟨.earlier,(a0,a1,a2,a3,a4)⟩ => ⟨_,.earlier a0 a1 a2 a3 a4⟩
  | ⟨.tall,(a0,a1,a2)⟩ => ⟨_,.tall a0 a1 a2⟩
  | ⟨.observe,(a0,a1,a2,a3)⟩ => ⟨_,.observe a0 a1 a2 a3⟩
  | ⟨.seek,(a0,a1,a2,a3)⟩ => ⟨_,.seek a0 a1 a2 a3⟩
  | ⟨.ask,(a0,a1,a2,a3,a4,a5)⟩ => ⟨_,.ask a0 a1 a2 a3 a4 a5⟩
  | ⟨.probe,(a0,a1,a2,a3,a4)⟩ => ⟨_,.probe a0 a1 a2 a3 a4⟩
  | ⟨.both,(a0,a1,a2,a3,a4,a5)⟩ => ⟨_,.both a0 a1 a2 a3 a4 a5⟩
  | ⟨.joinTest,(a0,a1,a2,a3,a4)⟩ => ⟨_,.joinTest a0 a1 a2 a3 a4⟩
  | ⟨.changeTest,(a0,a1,a2,a3,a4,a5,a6)⟩ => ⟨_,.changeTest a0 a1 a2 a3 a4 a5 a6⟩
  | ⟨.emit,(a0,a1,a2,a3,a4,a5)⟩ => ⟨_,.emit a0 a1 a2 a3 a4 a5⟩
  | ⟨.send,(a0,a1,a2,a3,a4)⟩ => ⟨_,.send a0 a1 a2 a3 a4⟩
  | ⟨.plan,(a0,a1,a2)⟩ => ⟨_,.plan a0 a1 a2⟩
  | ⟨.compile,(a0,a1,a2,a3)⟩ => ⟨_,.compile a0 a1 a2 a3⟩
  | ⟨.repair,(a0,a1,a2,a3,a4,a5)⟩ => ⟨_,.repair a0 a1 a2 a3 a4 a5⟩
  | ⟨.copy,(a0,a1,a2,a3)⟩ => ⟨_,.copy a0 a1 a2 a3⟩
  | ⟨.append,(a0,a1)⟩ => ⟨_,.append a0 a1⟩
  | ⟨.enumerate,(a0,a1,a2)⟩ => ⟨_,.enumerate a0 a1 a2⟩
  | ⟨.partition,(a0,a1)⟩ => ⟨_,.partition a0 a1⟩
  | ⟨.construct,(a0,a1,a2,a3,a4,a5)⟩ => ⟨_,.construct a0 a1 a2 a3 a4 a5⟩
  | ⟨.rejoin,(a0,a1,a2,a3,a4,a5,a6,a7,a8,a9)⟩ => ⟨_,.rejoin a0 a1 a2 a3 a4 a5 a6 a7 a8 a9⟩
  | ⟨.revise,(a0,a1,a2,a3,a4,a5,a6)⟩ => ⟨_,.revise a0 a1 a2 a3 a4 a5 a6⟩
  | ⟨.move,(a0,a1,a2,a3,a4,a5,a6)⟩ => ⟨_,.move a0 a1 a2 a3 a4 a5 a6⟩
  | ⟨.sweep,(a0,a1,a2,a3,a4)⟩ => ⟨_,.sweep a0 a1 a2 a3 a4⟩
  | ⟨.owns,(a0,a1,a2,a3)⟩ => ⟨_,.owns a0 a1 a2 a3⟩
  | ⟨.collect,(a0,a1,a2)⟩ => ⟨_,.collect a0 a1 a2⟩
  | ⟨.reframe,(a0,a1,a2,a3,a4,a5)⟩ => ⟨_,.reframe a0 a1 a2 a3 a4 a5⟩
  | ⟨.evacuate,(a0,a1,a2,a3,a4)⟩ => ⟨_,.evacuate a0 a1 a2 a3 a4⟩
  | ⟨.pop,(a0,a1,a2,a3,a4,a5)⟩ => ⟨_,.pop a0 a1 a2 a3 a4 a5⟩
  | ⟨.push,(a0,a1,a2,a3,a4,a5)⟩ => ⟨_,.push a0 a1 a2 a3 a4 a5⟩
  | ⟨.carry,(a0,a1,a2,a3,a4,a5,a6)⟩ => ⟨_,.carry a0 a1 a2 a3 a4 a5 a6⟩
  | ⟨.lookup,(a0,a1,a2)⟩ => ⟨_,.lookup a0 a1 a2⟩
  | ⟨.assign,(a0,a1,a2,a3)⟩ => ⟨_,.assign a0 a1 a2 a3⟩
  | ⟨.tabulate,(a0,a1)⟩ => ⟨_,.tabulate a0 a1⟩
  | ⟨.bisect,(a0,a1)⟩ => ⟨_,.bisect a0 a1⟩
  | ⟨.weave,(a0,a1)⟩ => ⟨_,.weave a0 a1⟩
  | ⟨.sort,(a0,a1)⟩ => ⟨_,.sort a0 a1⟩
  | ⟨.map,a0⟩ => ⟨_,.map a0⟩
  | ⟨.split,(a0,a1)⟩ => ⟨_,.split a0 a1⟩
  | ⟨.select,(a0,a1)⟩ => ⟨_,.select a0 a1⟩
  | ⟨.flatten,a0⟩ => ⟨_,.flatten a0⟩
  | ⟨.concat,(a0,a1)⟩ => ⟨_,.concat a0 a1⟩
  | ⟨.inject,(a0,a1)⟩ => ⟨_,.inject a0 a1⟩
  | ⟨.replace,(a0,a1)⟩ => ⟨_,.replace a0 a1⟩
  | ⟨.insert,(a0,a1)⟩ => ⟨_,.insert a0 a1⟩
  | ⟨.retire,(a0,a1)⟩ => ⟨_,.retire a0 a1⟩
  | ⟨.setup,(a0,a1)⟩ => ⟨_,.setup a0 a1⟩
  | ⟨.route,(a0,a1,a2,a3)⟩ => ⟨_,.route a0 a1 a2 a3⟩
  | ⟨.stage,(a0,a1,a2,a3)⟩ => ⟨_,.stage a0 a1 a2 a3⟩
  | ⟨.build,(a0,a1)⟩ => ⟨_,.build a0 a1⟩
  | ⟨.reset,(a0,a1,a2)⟩ => ⟨_,.reset a0 a1 a2⟩
  | ⟨.refresh,(a0,a1)⟩ => ⟨_,.refresh a0 a1⟩
  | ⟨.width,(a0,a1)⟩ => ⟨_,.width a0 a1⟩
  | ⟨.read,(a0,a1)⟩ => ⟨_,.read a0 a1⟩
  | ⟨.init,(a0,a1)⟩ => ⟨_,.init a0 a1⟩
  | ⟨.edit,(a0,a1,a2)⟩ => ⟨_,.edit a0 a1 a2⟩
  | ⟨.query,a0⟩ => ⟨_,.query a0⟩

theorem entry_read (x : Σ a, Req τ a) : entryOpen (entryPack x) = x := by
  obtain ⟨a,q⟩ := x
  cases q <;> rfl

def request (τ : Domain) : Codec τ (Σ a, Req τ a) :=
  (tagged entryKey (entryFormat τ) 512 entry_room).via entryPack (by
    intro x y eq
    rw [← entry_read x,eq,entry_read])

theorem request_bill {a : Port} (x : Req τ a) :
    (request τ).rent ⟨a,x⟩ = x.buffers := by
  cases x with
  | first _ _ _ _ => rfl
  | border _ _ _ _ => rfl
  | meld _ _ _ _ _ => rfl
  | clip _ _ _ _ _ => rfl
  | merge _ _ _ _ => rfl
  | dye _ _ _ _ => rfl
  | spread _ _ _ _ _ => rfl
  | mask _ _ _ _ => rfl
  | fuse _ _ _ _ => rfl
  | slice _ _ _ _ => rfl
  | assemble _ a1 _ =>
    change 0+((0+(planCells a1+0))) = planCells a1
    simp
  | point _ _ _ _ => rfl
  | inverse _ _ _ _ _ _ => rfl
  | suffix _ _ _ _ _ => rfl
  | prefixPart _ _ _ _ _ => rfl
  | span _ _ _ _ _ => rfl
  | locate _ _ _ _ => rfl
  | earlier _ _ _ _ _ => rfl
  | tall _ _ _ => rfl
  | observe _ _ _ _ => rfl
  | seek _ _ _ _ => rfl
  | ask _ _ _ _ _ _ => rfl
  | probe _ _ _ _ _ => rfl
  | both _ _ _ _ _ _ => rfl
  | joinTest _ _ _ _ _ => rfl
  | changeTest _ _ _ _ _ _ _ => rfl
  | emit _ _ _ _ _ a5 =>
    change 0+((0+(0+(0+(0+(0+a5.length)))))) = a5.length
    simp
  | send _ _ _ _ a4 =>
    change 0+((0+(0+(0+(0+a4.length))))) = a4.length
    simp
  | plan _ _ a2 =>
    change 0+((0+(0+a2.length))) = a2.length
    simp
  | compile _ _ _ a3 =>
    change 0+((0+(0+(0+a3.actions.length)))) = a3.actions.length
    simp
  | repair _ _ _ _ _ _ => rfl
  | copy _ _ _ _ => rfl
  | append a0 a1 =>
    change 0+((a0.length+a1.length)) = a0.length+a1.length
    simp
  | enumerate _ _ _ => rfl
  | partition _ a1 =>
    change 0+((0+a1.length)) = a1.length
    simp
  | construct _ _ _ _ a4 _ =>
    change 0+((0+(0+(0+(0+(a4.length+0)))))) = a4.length
    simp
  | rejoin _ _ _ _ _ _ _ _ _ _ => rfl
  | revise _ _ _ _ _ _ _ => rfl
  | move _ _ _ _ _ _ _ => rfl
  | sweep _ _ _ _ _ => rfl
  | owns _ _ _ _ => rfl
  | collect _ _ _ => rfl
  | reframe _ _ _ _ _ _ => rfl
  | evacuate _ _ _ _ _ => rfl
  | pop _ _ _ _ _ _ => rfl
  | push _ _ _ _ a4 _ =>
    change 0+((0+(0+(0+(0+(a4.length+0)))))) = a4.length
    simp
  | carry _ _ _ _ a4 _ _ =>
    change 0+((0+(0+(0+(0+(a4.length+(0+0))))))) = a4.length
    simp
  | lookup _ _ _ => rfl
  | assign _ _ _ _ => rfl
  | tabulate _ a1 =>
    change 0+((0+a1.length)) = a1.length
    simp
  | bisect _ a1 =>
    change 0+((0+a1.length)) = a1.length
    simp
  | weave a0 a1 =>
    change 0+((a0.length+a1.length)) = a0.length+a1.length
    simp
  | sort _ a1 =>
    change 0+((0+a1.length)) = a1.length
    simp
  | map a0 =>
    change 0+(a0.length) = a0.length
    simp
  | split _ a1 =>
    change 0+((0+a1.length)) = a1.length
    simp
  | select _ a1 =>
    change 0+((0+a1.length)) = a1.length
    simp
  | flatten _ => rfl
  | concat a0 a1 =>
    change 0+((a0.length+a1.length)) = a0.length+a1.length
    simp
  | inject _ a1 =>
    change 0+((0+a1.length)) = a1.length
    simp
  | replace _ _ => rfl
  | insert _ _ => rfl
  | retire _ _ => rfl
  | setup _ a1 =>
    change 0+((0+a1.length)) = a1.length
    simp
  | route _ _ _ _ => rfl
  | stage _ _ _ _ => rfl
  | build _ a1 =>
    change 0+((0+a1.length)) = a1.length
    simp
  | reset _ _ _ => rfl
  | refresh _ _ => rfl
  | width _ _ => rfl
  | read _ _ => rfl
  | init _ a1 =>
    change 0+((0+a1.length)) = a1.length
    simp
  | edit _ _ _ => rfl
  | query _ => rfl


end Format
end Engine
end Interval.Live
