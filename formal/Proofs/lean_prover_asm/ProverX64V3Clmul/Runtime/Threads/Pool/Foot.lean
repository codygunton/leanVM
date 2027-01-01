import ProverX64V3Clmul.Runtime.Threads.Pool.Dispatch

/-!
# A worker's footprint out of `drain` (threads, step 2)

`site_dispatch`'s `hC` asks, of every thread out of `drain` at a move, a footprint `FootAt` (what its step writes
and reads, what its buffer names). A worker in a segment of its loop (`WPos.free`, `WPos.into`) stands at a step
within `RW` that writes and reads only its loop frame (`WA`), its buffer naming its loop frame and what the paths not
walked left (`Bo`): `foot_seg`, on the data of those two places.

Still open for `hC` (HANDOFF, eleventh part): the loads (63, 191, 195, 207), the join and the exit read and write
one pool word each, stated so far from any memory with no read set (`word_nowr`, `join201`, `exit205`); thread 0's
site code between its bump and its close; the paths not walked (PoolOff's `off_foot`).
-/

namespace ProverAsm.Threads.Pool

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Threads ProverAsm.Threads.X64 ProverX64V3Clmul.Pool
open ProverAsm.Threads.Lift (At IS)

section
variable [Host] {lib : Int64 → Prop} {G : Type} {Call : LibCalls G}
  {Spawn : BitVec 64 → G → MachineState → G → MachineState → Option (Thr MachineState) → Prop}
  {r : Run (arch lib Call Spawn)}

/-- **A worker at a step of its loop is within its footprint**: it writes only its loop frame (within any `Wo`
that holds it), reads only its loop frame, and its buffer names only `B` (within `Wo`). -/
theorem foot_seg (hsys : lib (Kraken.label! "syscall"))
    (hsp : ∀ tb g st g' st' o, Spawn tb g st g' st' o → lib st.pc) {i m : Nat} {sp : BitVec 64}
    {t : Thr MachineState} {s : MachineState} {mid : MachineState → Prop} {B Wo : BitVec 64 → Prop}
    (ht : (r.s m).thr i = some t) (hr : t.mode = .run) (hat : At (RW sp) t ((r.s m).view (arch lib Call Spawn) i) s)
    (hs : WA lib Call Spawn t.tb sp s mid) (hb : BufIn r i m B) (hBW : ∀ q, B q → Wo q)
    (hfW : ∀ q, InRange (wframe sp) 80 q → Wo q) : FootAt r i m Wo (InRange (wframe sp) 80) where
  wr hIS := DrainWalk.quietAt_anti r i (fun q hq hf ↦ hq (hfW q hf)) (stepAt_run hsys hsp ht hr hat hs.1 hIS).1
  rd _ t' ht' := by
    obtain rfl := Option.some.inj (ht.symm.trans ht')
    exact Lift.read_step (R := RW sp) (Lg := fun _ ↦ True) rfl hat hs.2 trivial
  buf := hb.mono hBW

end

end ProverAsm.Threads.Pool
