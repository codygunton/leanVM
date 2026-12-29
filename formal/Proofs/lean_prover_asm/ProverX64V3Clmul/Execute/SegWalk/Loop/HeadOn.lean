module

public import ProverX64V3Clmul.Execute.SegWalk.Loop.Pieces.HeadWalk
public import ProverX64V3Clmul.Execute.SegWalk.Loop.Pieces.ErrNew

/-!
# `walk::<Segment>`'s loop: a walk from the loop's state without extra regions (x86-64)

`On.env_wf0`, `On.match0`: the environment of the loop's regions alone, and the machine's match with `hSA`; `Ctx.load_slot`: a load of a slot's word.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Loop

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.TranscriptTier

public section

variable [Host] {c : Ctx} {s : LS} {m : MachineData}

/-- The environment without extra regions is well formed. -/
theorem On.env_wf0 (h : On c s m) {ret : BitVec 64} : (c.env m [] [] ret).WFRo :=
  h.env_wf (fun _ h ↦ absurd h List.not_mem_nil) (fun _ h ↦ absurd h List.not_mem_nil)
    fun _ _ _ _ _ _ hj _ ↦ by simp at hj

/-- The machine at a walk's start matches `hSA`. -/
theorem On.match0 (h : On c s m) {ret : BitVec 64} : Match (c.env m [] [] ret) hSA m :=
  h.handler_match (fun _ h ↦ absurd h List.not_mem_nil) (fun _ h ↦ absurd h List.not_mem_nil)
    (fun _ h ↦ absurd h List.not_mem_nil) (fun _ h ↦ absurd h List.not_mem_nil)
    (fun _ h ↦ absurd h List.not_mem_nil)

/-- A load of a slot's word. -/
theorem Ctx.load_slot {ex : List Region} {ro : List Nat} {ret : BitVec 64} {o n v : Nat}
    (hw : WordAt m.dmem (c.slot o) n v) :
    (c.env m ex ro ret).load 0 (o + 8) n = BitVec.ofNat 64 v :=
  LoopEnv.load_of_wordAt (c.env_base c.loopRegs_frame) (by rw [c.slot_eq]; exact hw)

end

end ProverX64V3Clmul.Execute.SegWalk.Loop
