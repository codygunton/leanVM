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

At the call both give the wrapper's entry, and its request (`zeroedWrapperRequestFirstAt`): a
positive size that is a multiple of `8`, at most `38400 << 8`, so that `size + 8 ≤ 2 ^ 63`, at
alignment `8`. The step of `Witness::prove`'s proof that allocates the pads uses them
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

/-- The size is positive for each quotient (the shift is at most `8`, or `64`, masked to `0`), a
multiple of `8`, and below `2 ^ 63 - 8`. -/
theorem padsSize_ok [Kraken.Labels] (env : Env) :
    0 < (padsSize.eval env).toNat ∧ (padsSize.eval env).toNat % 8 = 0 ∧
      (padsSize.eval env).toNat + 8 ≤ 2 ^ 63 := by
  have key : ∀ y : BitVec 8, 0 < (BinOp.apply .shl .W64 (BitVec.ofNat 64 38400)
      (BinOp.apply .sub .W64 (BitVec.ofNat 64 64) (UnOp.apply .clz .W64
        (BinOp.apply .sub .W64 ((y.setWidth 32).setWidth 64) (BitVec.ofNat 64 1))))).toNat ∧
      (BinOp.apply .shl .W64 (BitVec.ofNat 64 38400)
      (BinOp.apply .sub .W64 (BitVec.ofNat 64 64) (UnOp.apply .clz .W64
        (BinOp.apply .sub .W64 ((y.setWidth 32).setWidth 64) (BitVec.ofNat 64 1))))).toNat % 8 = 0 ∧
      (BinOp.apply .shl .W64 (BitVec.ofNat 64 38400)
      (BinOp.apply .sub .W64 (BitVec.ofNat 64 64) (UnOp.apply .clz .W64
        (BinOp.apply .sub .W64 ((y.setWidth 32).setWidth 64) (BitVec.ofNat 64 1))))).toNat + 8
        ≤ 2 ^ 63 := by
    decide +kernel
  simp only [padsSize, Sym.eval]
  exact key (low .W8 (env.regs .rax))

variable [Host] {k : Nat} {st : MachineState}

/-- **`Witness::prove`'s site, from the pads' first directive**: the `divb`, or the call with
alignment `8`: the wrapper's entry, which asks for a size in `zeroedWrapperRequestFirstAt`'s sense. -/
theorem witness_site_head (hp : Placed code k) (hf : Frame st.data 0)
    (hpc : st.pc = Host.addrOf (k + 1945)) :
    Eventually (step1 Host.exe) (fun st' ↦ st'.pc = Host.addrOf (k + 1953) ∨
      (ZeroedCall k 1965 st.data st' ∧
        zeroedWrapperRequestFirstAt st' (reg st'.data .rdi).toNat 8)) st :=
  walk_then hp wWitnessHead (siteEnv_wf (k := k) (i := 1965) hf) ⟨trivial, rfl, trivial⟩ hpc
    siteS_match
    ⟨fun _ ⟨_, _, h⟩ ↦ .done _ (.inl h),
      fun _ ⟨hm, _, h⟩ ↦ .done _ (.inr ⟨.of_leaf hm h rfl (.inr rfl) rfl,
        zeroedFirst_of_leaf hm h.1 (.inr rfl) rfl (v := .lit 38400) rfl
          (by show 0 < (BitVec.ofNat 64 38400).toNat; decide)
          (by show (BitVec.ofNat 64 38400).toNat % 8 = 0; decide)
          (by show (BitVec.ofNat 64 38400).toNat + 8 ≤ 2 ^ 63; decide)⟩), trivial⟩

/-- **`Witness::prove`'s site, after the `divb`**: the call with alignment `8`, the wrapper's entry
with its request. -/
theorem witness_site_div (hp : Placed code k) (hf : Frame st.data 0)
    (hpc : st.pc = Host.addrOf (k + 1954)) :
    Eventually (step1 Host.exe) (fun st' ↦
      ZeroedCall k 1965 st.data st' ∧
        zeroedWrapperRequestFirstAt st' (reg st'.data .rdi).toNat 8) st :=
  walk_then hp wWitnessDiv (siteEnv_wf (k := k) (i := 1965) hf) ⟨rfl, trivial⟩ hpc siteS_match
    ⟨fun _ ⟨hm, _, h⟩ ↦ .done _ ⟨.of_leaf hm h rfl (.inr rfl) rfl,
      zeroedFirst_of_leaf hm h.1 (.inr rfl) rfl (v := padsSize) rfl (padsSize_ok _).1
        (padsSize_ok _).2.1 (padsSize_ok _).2.2⟩, trivial⟩

end

#guard_axioms padsSize_ok
#guard_axioms witness_site_head
#guard_axioms witness_site_div

end ProverX64V3Clmul.Runtime.ZeroedSite
