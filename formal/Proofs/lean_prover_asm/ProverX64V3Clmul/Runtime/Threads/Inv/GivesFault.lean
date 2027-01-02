import ProverX64V3Clmul.Runtime.Threads.Design.X64

/-! Scratch: the streaming fault of the old `gives`, and the new one (every entry of another thread held back). -/

namespace ProverAsm.Threads.X64.GivesFault

open ProverAsm.Threads

variable [Host] {G : Type} (lib : Int64 → Prop) (Call : LibCalls G)
  (Spawn : BitVec 64 → G → MachineState → G → MachineState → Option (Thr MachineState) → Prop)

/-- Thread A's streaming store to the byte `x` of its block (`movnt`). -/
def nt (x : BitVec 64) : Ent := ⟨[(x, some 1)], true, false⟩

/-- The old `gives`, verbatim. -/
def givesOld (g g' : G) (e : Ent) : Prop := e.nt = false ∧ ∃ x ∈ e.bytes, Call.own g x.1 ∧ ¬ Call.own g' x.1

/-- **OLD**: B's `malloc` taking `x` is never held back by A's streaming entry, fenced or not ... -/
example (g g' : G) (x : BitVec 64) : ¬ givesOld Call g g' (nt x) := by simp [givesOld, nt]

/-- ... and A's entry, still ahead of its `sfence`'s marker, lands after B took `x`, over B's block. -/
example (S : Sys MachineState DataMem Ent G) (x : BitVec 64) (hb : S.buf 0 = [[nt x], [fenceEnt]]) :
    ∃ S', Flush (arch lib Call Spawn) 0 S S' ∧ S'.mem = Ent.apply S.mem (nt x) ∧ S'.buf 0 = [[fenceEnt]] :=
  ⟨_, .head (by rw [hb]; simp), by simp [Sys.pop, hb, arch], by simp [Sys.pop, hb]⟩

/-- **NEW**: `Step.exec`'s guard holds B's `malloc` of `x` back while A's fenced streaming entry is buffered ... -/
example (S : Sys MachineState DataMem Ent G) (g g' : G) (x : BitVec 64) (hb : S.buf 0 = [[nt x], [fenceEnt]])
    (h : Call.own g x) (h' : ¬ Call.own g' x) :
    ¬ ∀ e ∈ (S.buf 0).flatten, ¬ (arch lib Call Spawn).gives g g' e := fun hg ↦
  hg (nt x) (by simp [hb]) ⟨_, List.mem_singleton_self _, h, h'⟩

/-- ... and an unfenced one too. -/
example (S : Sys MachineState DataMem Ent G) (g g' : G) (x : BitVec 64) (hb : S.buf 0 = [[nt x]])
    (h : Call.own g x) (h' : ¬ Call.own g' x) :
    ¬ ∀ e ∈ (S.buf 0).flatten, ¬ (arch lib Call Spawn).gives g g' e := fun hg ↦
  hg (nt x) (by simp [hb]) ⟨_, List.mem_singleton_self _, h, h'⟩
