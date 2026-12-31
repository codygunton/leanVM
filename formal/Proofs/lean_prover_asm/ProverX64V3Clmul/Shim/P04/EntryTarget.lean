import ProverX64V3Clmul.Shim.P04.Entry
import ProverAsm.Heavy

/-!
# P.04 (entry): the fixed text against the landed one

`p04_entry` is the fixed text of the row, word for word; `Entry` and `ShimCall` in it are the landed definitions, which
have the fixed text's words. It is `Wave0.Runtime.P04Entry` by definition (`p04_entry_eq`), so the landed theorem proves
it (`p04_entry_holds`).
-/

namespace Deployment.P04.Target

open NativeRustcX64
open ProverAsm.Statement ProverAsm.Runtime ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Prove.EntryImage
open Wave0.Runtime (Entry ShimCall)

/-- P.04 ABI/runtime entry. `ShimCall` comes from the native caller and P.03 gives the
same image tuple, including the relocated GOT facts in `RtAt`. Caller ownership
rules out an argument or stack alias with the allocator. The retained arm reuses the preceding actual return's ready state
and its held-memory discipline; a fresh image is not silently assumed on that arm.
Source: the shim `src/lib.rs`, `EntryPre`, `EntryImagePre`, `EntryImage.next_call`,
`Runtime.Basic.RtPre`. `n` must accommodate caller frames above `S`. -/
def p04_entry [Host] (e : Entry) (rt : Runtime) (S n : Nat) (σ : RtState)
    (tb cell : BitVec 64) (off : Nat) (x : Input) (R M : BitVec 64 → Prop)
    (buf : BitVec 64) (cap : Nat) (ret : Int64) (st : MachineState) : Prop :=
  ShimCall e n x R buf cap ret st → RtAt rt σ st.data.dmem →
  (∀ q, CallByte n e.unit R buf cap st.data q → ¬ σ.own q ∧ ∀ b ∈ σ.live, ¬ InRange b.1 b.2 q) →
  (∀ l ∈ runtimeSyms, ∀ i < 8, ¬ scratchRet st.data n (gotAddr l + BitVec.ofNat 64 i)) →
  σ.tls 0 = tb → cell = tb + addrOf workerIdDtpoffLabel → RuntimeFits rt S → S ≤ n →
  (LoadedImage e.image σ tb off n e.unit R buf cap st.data ∨
    CallImage e.image σ tb off n e.unit R buf cap st.data ∧
    ReadyState σ tb cell off M st.data.dmem ∧ MemSafe e.image σ M ∧
    (∀ q, CallByte n e.unit R buf cap st.data q → ¬ M q)) →
  RtPre rt S σ st.data ∧
    ScratchDtpoff off ∧ GotSeen st.data S ∧
    WordAt st.data.dmem (tb + addrOf inTaskDtpoffLabel) 1 0 ∧
    WordAt st.data.dmem cell 8 0 ∧ CallImage e.image σ tb off n e.unit R buf cap st.data

theorem p04_entry_eq [Host] (e : Entry) (rt : Runtime) (S n : Nat) (σ : RtState) (tb cell : BitVec 64)
    (off : Nat) (x : Input) (R M : BitVec 64 → Prop) (buf : BitVec 64) (cap : Nat) (ret : Int64) (st : MachineState) :
    Deployment.P04.Target.p04_entry e rt S n σ tb cell off x R M buf cap ret st = Wave0.Runtime.P04Entry e rt S n σ tb cell off x R M buf cap ret st := rfl

theorem p04_entry_holds [Host] (e : Entry) (rt : Runtime) (S n : Nat) (σ : RtState) (tb cell : BitVec 64)
    (off : Nat) (x : Input) (R M : BitVec 64 → Prop) (buf : BitVec 64) (cap : Nat) (ret : Int64) (st : MachineState) : Deployment.P04.Target.p04_entry e rt S n σ tb cell off x R M buf cap ret st :=
  ProverX64V3Clmul.Shim.P04.p04_entry e rt S n σ tb cell off x R M buf cap ret st

#guard_axioms p04_entry_eq
#guard_axioms p04_entry_holds

end Deployment.P04.Target
