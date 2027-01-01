module

public import ProverAsm.Runtime.X64.Topology.Out
public import ProverAsm.Runtime.X64.Topology.Read.IoState

/-!
# The contracts of std's read functions, by the ranges they use

`ProbeRefSpec` and `ToEndSpec` are the contracts of `small_probe_read::<&File>` and `default_read_to_end::<&File>` that
their proofs give and their callers in this folder take. The header of the `Vec` and `OS_FUNCTIONS` are written, the
two GOT slots, the OS-error table and the descriptor only read (`IoArgs`). `ProbePost` is also the result of the copy
for `File`.
-/

namespace ProverAsm.Runtime.Topo.Read

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Runtime.Hrk

@[expose] public section

/-- `default_read_to_end::small_probe_read::<&File>`. -/
def probeRefLabel : Label :=
  "_RINvNvNtNtCsgFX3jaOk65H_5alloc2io4read19default_read_to_end16small_probe_readRNtNtCs8ZKwes1zzDd_3std2fs4FileEB1i_"

/-- `default_read_to_end::<&File>`. -/
def toEndLabel : Label :=
  "_RINvNtNtCsgFX3jaOk65H_5alloc2io4read19default_read_to_endRNtNtCs8ZKwes1zzDd_3std2fs4FileEBY_"

/-- **What one probe did** to the `Vec` at `v`, `len` of `cap` bytes at `p`: RAX is `0`, and RDX, at most 32, bytes were
read and appended; or RAX is `1`, RDX an error, and the `Vec` is as long as it was. -/
def ProbePost [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (v p : BitVec 64) (cap len : Nat)
    (m m' : MachineData) : Prop :=
  ∃ σ' p' cap' len', Eff rt S σ σ' (IoW v) (bufBlk p cap) (bufBlk p' cap') m m' ∧ VecAt m'.dmem v p' cap' len' ∧
    ((reg m' .rax = 0#64 ∧ len' = len + (reg m' .rdx).toNat ∧ (reg m' .rdx).toNat ≤ 32) ∨
      (reg m' .rax = 1#64 ∧ IoErrOk (reg m' .rdx) ∧ len' = len))

/-- **What reading to the end did**: the `Vec` is not shorter; RAX is `0`, or it is `1` and RDX is an error. -/
def ToEndPost [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (v p : BitVec 64) (cap len : Nat)
    (m m' : MachineData) : Prop :=
  ∃ σ' p' cap' len', Eff rt S σ σ' (IoW v) (bufBlk p cap) (bufBlk p' cap') m m' ∧ VecAt m'.dmem v p' cap' len' ∧
    len ≤ len' ∧ (reg m' .rax = 0#64 ∨ (reg m' .rax = 1#64 ∧ IoErrOk (reg m' .rdx)))

/-- The entry of a function that reads from the descriptor at `fd` into the `Vec` at `v`. -/
def ReadPre [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (fd v p : BitVec 64) (cap len : Nat)
    (m : MachineData) : Prop :=
  CallOk rt S σ (bufBlk p cap) m ∧ IoArgs σ S (bufBlk p cap) v [(fd, 4)] m ∧ VecAt m.dmem v p cap len

/-- **`small_probe_read::<&File>(file, v)`** (RDI the address of the descriptor, RSI). -/
def ProbeRefSpec [Host] (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ p cap len, TopoOrOut rt (Kraken.label! probeRefLabel) (fun m ↦ ReadPre rt S σ (reg m .rdi) (reg m .rsi) p cap len m)
    (fun m m' ↦ ProbePost rt S σ (reg m .rsi) p cap len m m')

/-- **`default_read_to_end::<&File>(file, v, hint)`** (RDI, RSI, and the hint, any two words, in RDX and RCX). -/
def ToEndSpec [Host] (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ p cap len, TopoOrOut rt (Kraken.label! toEndLabel) (fun m ↦ ReadPre rt S σ (reg m .rdi) (reg m .rsi) p cap len m)
    (fun m m' ↦ ToEndPost rt S σ (reg m .rsi) p cap len m m')

end

end ProverAsm.Runtime.Topo.Read
