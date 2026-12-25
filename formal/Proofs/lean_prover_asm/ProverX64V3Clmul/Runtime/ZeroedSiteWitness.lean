module

public import ProverX64V3Clmul.Runtime.ZeroedSite
public meta import ProverX64V3Clmul.Runtime.ZeroedSite
public meta import Elf.X64.Sym.WalkCmd
public import Bridge.ProverX64V3Clmul.Code.KeccakGkr.WitnessProve
public meta import Bridge.ProverX64V3Clmul.Code.KeccakGkr.WitnessProve

/-!
# `Witness::prove`'s call of `__rust_alloc_zeroed` (x86-64)

`Scratch::new`'s pads, inlined into `keccak_gkr::witness::Witness::prove`: `callq` at directive
`1964` of `WitnessProve.code`, with alignment `8` and size `38400 << slot_log`. The code computes
`slot_log` (R14) in two ways, which join at directive `1959`: `0` where `depth > 12`, else
`64 - lzcnt(24 / depth - 1)` from the `divb` at directive `1953`, whose quotient is a byte.

- `witness_site_head`: from directive `1945`, where the pads' code starts, the machine reaches the
  `divb` or the call;
- `witness_site_div`: from directive `1954`, after the `divb`, it reaches the call, whatever the
  quotient.

At the call both give all that `RustAllocZeroedSpec` asks of the registers: `ZeroedCall`, and a
positive size. The step of `Witness::prove`'s proof that allocates the pads uses them
(`pads_call`, `MidB/S4.lean` on lane B's `b-kwmidB2`, for `S4Stmt`).
-/

namespace ProverX64V3Clmul.Runtime.ZeroedSite

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime
open ProverX64V3Clmul.KeccakGkr.WitnessProve

set_option Elab.async false

@[expose] public section

sym_walk wWitnessHead := run code [(1947, 1950), (1949, 1959)] [1953] 1945 (siteS 0)

sym_walk wWitnessDiv := run code [] [] 1954 (siteS 0)

/-- The size after the `divb`, RAX's low byte the quotient: `38400 << (64 - lzcnt(AL - 1))`. -/
def padsSize : Sym :=
  .bin .shl .W64 (.lit 38400) (.bin .sub .W64 (.lit 64) (.un .clz .W64
    (.bin .sub .W64 (.un (.zext .W8) .W32 (.reg .rax)) (.lit 1))))

end

public section

/-- The size is positive for each quotient: the shift is at most `8`, or `64`, masked to `0`. -/
theorem padsSize_pos [Kraken.Labels] (env : Env) : 0 < (padsSize.eval env).toNat := by
  have key : ∀ y : BitVec 8, 0 < (BinOp.apply .shl .W64 (BitVec.ofNat 64 38400)
      (BinOp.apply .sub .W64 (BitVec.ofNat 64 64) (UnOp.apply .clz .W64
        (BinOp.apply .sub .W64 ((y.setWidth 32).setWidth 64) (BitVec.ofNat 64 1))))).toNat := by
    decide +kernel
  simp only [padsSize, Sym.eval]
  exact key (low .W8 (env.regs .rax))

variable [Host] {k : Nat} {st : MachineState}

/-- **`Witness::prove`'s site, from the pads' first directive**: the `divb`, or the call with
alignment `8` and a positive size. -/
theorem witness_site_head (hp : Placed code k) (hf : Frame st.data 0)
    (hpc : st.pc = Host.addrOf (k + 1945)) :
    Eventually (step1 Host.exe) (fun st' ↦ st'.pc = Host.addrOf (k + 1953) ∨
      (ZeroedCall k 1965 st.data st' ∧ 0 < (reg st'.data .rdi).toNat)) st :=
  walk_then hp wWitnessHead (siteEnv_wf (k := k) (i := 1965) hf) ⟨trivial, rfl, trivial⟩ hpc
    siteS_match
    ⟨fun _ ⟨_, _, h⟩ ↦ .done _ (.inl h),
      fun st1 ⟨hm, _, h⟩ ↦ .done _ (.inr ⟨.of_leaf hm h rfl (.inr rfl) rfl, by
        rw [show reg st1.data .rdi = BitVec.ofNat 64 38400 from hm.regs .rdi (.lit 38400) rfl]
        decide⟩), trivial⟩

/-- **`Witness::prove`'s site, after the `divb`**: the call with alignment `8` and a positive
size. -/
theorem witness_site_div (hp : Placed code k) (hf : Frame st.data 0)
    (hpc : st.pc = Host.addrOf (k + 1954)) :
    Eventually (step1 Host.exe) (fun st' ↦
      ZeroedCall k 1965 st.data st' ∧ 0 < (reg st'.data .rdi).toNat) st :=
  walk_then hp wWitnessDiv (siteEnv_wf (k := k) (i := 1965) hf) ⟨rfl, trivial⟩ hpc siteS_match
    ⟨fun st1 ⟨hm, _, h⟩ ↦ .done _ ⟨.of_leaf hm h rfl (.inr rfl) rfl, by
      rw [show reg st1.data .rdi = padsSize.eval _ from hm.regs .rdi padsSize rfl]
      exact padsSize_pos _⟩, trivial⟩

end

#guard_axioms witness_site_head
#guard_axioms witness_site_div

end ProverX64V3Clmul.Runtime.ZeroedSite
