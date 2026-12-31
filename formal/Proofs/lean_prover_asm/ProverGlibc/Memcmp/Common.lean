module

public import ProverGlibc.Compare
public import ProverGlibc.Text.Memcmp

/-!
# A call of glibc's `memcmp`

`F m`: the comparison that a call from `m` asks for. `Entry m`: what the proof asks of `m`. `page` is more than the contract of `memcmp` gives: for 2 to 31 bytes the code loads 32 bytes of each
string when neither load crosses a page. It uses only the first `n` bytes of the result, but the model's load needs all 32 to be mapped.
-/

namespace ProverGlibc.Memcmp

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Mem ProverGlibc.Text.Memcmp

@[expose] public section

/-- The branch targets of the text. -/
def jt : List (Nat × Nat) := jumpTable code

/-- The comparison that a call from `m` asks for. -/
def F (m : MachineData) : Frame := ⟨m.dmem, reg m .rdi, reg m .rsi, (reg m .rdx).toNat, none⟩

/-- The function has returned: EAX is zero exactly when the strings are the same, and the memory is as before. -/
abbrev Post (m : MachineData) (st : MachineState) : Prop := CPost m (F m) st

/-- **What the code reads past the strings**: for 2 to 31 bytes, where a load of 32 bytes stays in the page of each string, the 32 bytes are mapped. They are up to 30 bytes past the string's end, in
its own page. -/
def PageLoad (m : MachineData) : Prop :=
  2 ≤ (reg m .rdx).toNat → (reg m .rdx).toNat < 32 → (reg m .rdi).toNat % 4096 ≤ 4064 → (reg m .rsi).toNat % 4096 ≤ 4064 → Mapped m.dmem (reg m .rdi) 32 ∧ Mapped m.dmem (reg m .rsi) 32

/-- The entry state. -/
structure Entry [Kraken.Labels] (m : MachineData) : Prop where
  stk : StackOk m 0
  ok : (F m).Ok
  page : PageLoad m

/-- The arguments' roles. -/
def ρ0 (m : MachineData) : Roles := [(.rdi, .dst 0), (.rsi, .src 0), (.rdx, .num (F m).n)]

end

end ProverGlibc.Memcmp
