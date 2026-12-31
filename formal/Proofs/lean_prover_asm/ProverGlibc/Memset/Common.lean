module

public import ProverGlibc.Fill
public import ProverGlibc.Text.Memset
import ProverAsm.Heavy

/-!
# A call of glibc's `memset`

`F m`: the fill that a call from `m` asks for. `Entry m`: what the proof asks of `m`. `Start m k i w st`: nothing is written yet, and the vector register holds the byte `w` times.
-/

namespace ProverGlibc.Memset

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Mem ProverGlibc.Text.Memset

@[expose] public section

/-- The branch targets of the text. -/
def jt : List (Nat × Nat) := jumpTable code

/-- The byte that a call from `m` writes. -/
def byte (m : MachineData) : UInt8 := UInt8.ofNat (reg m .rsi).toNat

/-- The fill that a call from `m` asks for. -/
def F (m : MachineData) : Frame := ⟨m.dmem, reg m .rdi, reg m .rdi, (reg m .rdx).toNat, some (byte m)⟩

/-- The function has returned with the bytes set. -/
abbrev Post (m : MachineData) (st : MachineState) : Prop := Returned m (F m) st

/-- The entry state. -/
structure Entry [Kraken.Labels] (m : MachineData) : Prop extends Call m (F m) where
  stosb : ∃ v < 2 ^ 64, Word m "__x86_rep_stosb_threshold" 8 v
  /-- glibc's lower bound of `x86_memset_non_temporal_threshold`. -/
  nt : ∃ v, 0x4040 ≤ v ∧ v < 2 ^ 64 ∧ Word m "__x86_memset_non_temporal_threshold" 8 v

/-- The arguments' roles, with the destination in RAX too. -/
def ρ0 (m : MachineData) : Roles := [(.rdi, .dst 0), (.rax, .dst 0), (.rdx, .num (F m).n)]

/-- Nothing is written yet, and `mm0` holds the byte `w` times. -/
structure Start [Host] (m : MachineData) (k i w : Nat) (st : MachineState) : Prop extends At (F m) m k i (ρ0 m) (VF w) (fun _ ↦ False) st where
  dmem : st.data.dmem = m.dmem
  rsi : st.data.regs.get64 .rsi = reg m .rsi

end

end ProverGlibc.Memset
