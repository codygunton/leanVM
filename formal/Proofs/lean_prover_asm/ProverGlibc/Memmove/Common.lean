module

public import ProverGlibc.Block
public import ProverGlibc.Text.Memmove
import ProverAsm.Heavy

/-!
# What the paths of glibc's `memmove` share

- `Entry m`: what the proofs ask of the entry state `m`: `MemmovePre` with no scratch stack, the destination above the lowest 128 bytes when it is not empty, and the four tuning words
  mapped, with the bounds that glibc itself sets (`Words`).
- `Post m st`: the function has returned with the bytes moved.
- `Big m k i st`: the state at the head, with at least 32 bytes, the first 32 loaded.
-/

namespace ProverGlibc.Memmove

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Mem ProverGlibc.Text.Memmove

@[expose] public section

/-- The branch targets of the text. -/
def jt : List (Nat × Nat) := jumpTable code

/-- The copy that a call from `m` asks for. -/
def F (m : MachineData) : Frame := ⟨m.dmem, reg m .rdi, reg m .rsi, (reg m .rdx).toNat, none⟩

/-- The function has returned with the bytes moved. -/
abbrev Post (m : MachineData) (st : MachineState) : Prop := Returned m (F m) st

section
variable [Kraken.Labels]

/-- The entry state. -/
structure Entry (m : MachineData) : Prop extends Call m (F m) where
  /-- The destination is above the lowest 128 bytes, which no program has mapped. -/
  low : (reg m .rdx).toNat ≠ 0 → 128 ≤ (reg m .rdi).toNat
  /-- glibc's bounds of `x86_non_temporal_threshold`. -/
  nt : ∃ v, 0x4040 ≤ v ∧ v < 2 ^ 60 ∧ Word m "__x86_shared_non_temporal_threshold" 8 v
  /-- glibc's lower bound of `x86_rep_movsb_threshold` with vectors of 32 bytes. -/
  movsb : ∃ v, 256 ≤ v ∧ v < 2 ^ 64 ∧ Word m "__x86_rep_movsb_threshold" 8 v
  stop : ∃ v < 2 ^ 64, Word m "__x86_rep_movsb_stop_threshold" 8 v
  control : ∃ v < 2 ^ 32, Word m "__x86_string_control" 4 v

end

end

public section

variable {m : MachineData}

section
variable [Host] {k : Nat} {cuts : List Nat}

/-! ## The head: at least 32 bytes, the first 32 loaded -/

/-- The roles of the argument registers. -/
@[expose] def ρ0 (m : MachineData) : Roles := [(.rdi, .dst 0), (.rsi, .src 0), (.rdx, .num (F m).n)]

/-- `ymm0` holds the first 32 bytes. -/
@[expose] def V0 : OHeld := fun r ↦ if r = .mm0 then some (0, 32) else none

/-- **The head's state** at the directive `i`: the arguments as at the entry, the first 32 source bytes in `ymm0`, nothing copied. -/
structure Big (m : MachineData) (k i : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + i)
  tr : Track m st.data
  roles : (ρ0 m).Ok (F m) st.data.regs.get64
  inv : OInv (F m) V0 (fun _ ↦ False) st.data
  dmem : st.data.dmem = m.dmem
  n32 : 32 ≤ (F m).n

theorem Big.rdx {i : Nat} {st : MachineState} (h : Big m k i st) : (st.data.regs.get64 .rdx).toNat = (F m).n := by
  rw [h.roles.2.2.1]
  show (BitVec.ofInt 64 ((F m).n : Int)).toNat = _
  rw [BitVec.ofInt_natCast, BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt (reg m .rdx).isLt

theorem Big.at {i : Nat} {st : MachineState} (h : Big m k i st) : At (F m) m k i (ρ0 m) V0 (fun _ ↦ False) st := ⟨h.pc, h.tr, h.roles, h.inv⟩

/-- Symbolic registers that keep the arguments. -/
@[expose] def keepsArgs (S : SState) : Bool := keepsT S && (S.reg .rdi == some (.reg .rdi) && (S.reg .rsi == some (.reg .rsi) && S.reg .rdx == some (.reg .rdx)))

/-- A walk that keeps the arguments, from a head state to a head state. -/
theorem Big.walk {i i' : Nat} {st st' : MachineState} (h : Big m k i st) {env : Env} {S : SState} (hr : env.regs = st.data.regs.get64) (hm : Match env S st'.data)
    (hq : Quiet st.data st'.data) (hk : keepsArgs S = true) (hpc : st'.pc = Host.addrOf (k + i')) : Big m k i' st' := by
  simp only [keepsArgs, Bool.and_eq_true, beq_iff_eq] at hk
  obtain ⟨hk, h1, h2, h3⟩ := hk
  refine ⟨hpc, h.tr.walk hr hm hk hq.df, ⟨?_, ?_, ?_, trivial⟩, h.inv.quiet hq, hq.dmem.trans h.dmem, h.n32⟩
  · exact (hm.regs _ _ h1).trans ((congrFun hr .rdi).trans h.roles.1)
  · exact (hm.regs _ _ h2).trans ((congrFun hr .rsi).trans h.roles.2.1)
  · exact (hm.regs _ _ h3).trans ((congrFun hr .rdx).trans h.roles.2.2.1)

end

end

end ProverGlibc.Memmove
