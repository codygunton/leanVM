module

public import ProverX64V3Clmul.Runtime.ZeroedSite
public meta import ProverX64V3Clmul.Runtime.ZeroedSite
public meta import Elf.X64.Sym.WalkCmd
public import Bridge.ProverX64V3Clmul.Code.Whir.WhirRecursiveProverWithPreparedBasis
public meta import Bridge.ProverX64V3Clmul.Code.Whir.WhirRecursiveProverWithPreparedBasis

/-!
# The WHIR prover's calls of `__rust_alloc_zeroed` (x86-64)

`pcs::whir::recursive_prover_with_prepared_basis` calls `__rust_alloc_zeroed` twice, each time with
alignment `1`, at directives `4887` and `5119` of its code:

- `whir_site_shift`: the size is `1 << (μ - κ)`, R13 shifted by a count the code masks to `[0, 64)`.
  From directive `4870`, where the block's four predecessors join, the call's size is positive if
  R13 is `1`; three predecessors set it as they enter (`whir_site_shift_fall`, from directive
  `4863`, `whir_site_shift_loop`, from `7035`, `whir_site_shift_sort`, from `7525`), the fourth
  (directive `4782`) enters with the `1` that the function set before;
- `whir_site_len`: the size is the word at `456(%rsp)`, which the code tests: from directive `5111`
  the machine leaves for `.L…_1429` (the word is negative) or `.L…_874` (it is zero), or reaches the
  call with a positive size.

No proof of the function exists yet. Its contract, of the round's commitment in `whir_open`, will
use these at the two calls.
-/

namespace ProverX64V3Clmul.Runtime.ZeroedSite

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime
open ProverX64V3Clmul.Whir.WhirRecursiveProverWithPreparedBasis

set_option Elab.async false

@[expose] public section

sym_walk wWhirShift := run code [] [] 4870 (siteS 1920)

sym_walk wWhirFall := run code [] [] 4863 (siteS 1920)

sym_walk wWhirLoop := run code [(7036, 4870)] [7037] 7035 (siteS 1920)

sym_walk wWhirSort := run code [(7526, 4870)] [] 7525 (siteS 1920)

sym_walk wWhirLen := run code [] [] 5111 (siteS 464)

end

public section

/-- `1` shifted left by a masked count is positive. -/
theorem one_shl_pos (y : BitVec 64) : 0 < (BinOp.apply .shl .W64 (BitVec.ofNat 64 1) y).toNat := by
  have key : ∀ s < 64, 0 < (BitVec.ofNat 64 1 <<< s).toNat := by decide +kernel
  have hs : shiftCount .W64 y < 64 := by
    unfold shiftCount shiftMask
    exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
  simpa only [BinOp.apply, low_W64, ext_W64] using key _ hs

/-- `testq x, x` with ZF clear: `x` is positive. -/
theorem pos_of_test [Kraken.Labels] {env : Env} {x : Sym}
    (h : (SBool.cmp .eq .W64 (.bin .and .W64 x x) (.lit 0)).eval env = false) :
    0 < (x.eval env).toNat := by
  have hne : x.eval env ≠ 0 := by
    simpa [SBool.eval, Sym.eval, CmpOp.apply, BinOp.apply, low, ext] using h
  exact Nat.pos_of_ne_zero fun h0 ↦ hne (BitVec.eq_of_toNat_eq h0)

variable [Host] {k : Nat} {st : MachineState}

/-- A call leaf whose size is `x` shifted left, `x` the value `1`: the size is positive. -/
theorem shift_pos {S : SState} {env : Env} {m : MachineData} (hm : Match env S m) {x c : Sym}
    (hdi : S.reg .rdi = some (.bin .shl .W64 x c)) (hx : x.eval env = BitVec.ofNat 64 1) :
    0 < (reg m .rdi).toNat := by
  rw [show reg m .rdi = BinOp.apply .shl .W64 (x.eval env) (c.eval env) from hm.regs .rdi _ hdi, hx]
  exact one_shl_pos _

/-- **The first site, from the block's join**: the panic of a shift by `63`, or the call with
alignment `1`, its size positive if R13 is `1`. -/
theorem whir_site_shift (hp : Placed code k) (hf : Frame st.data 1920)
    (hpc : st.pc = Host.addrOf (k + 4870)) :
    Eventually (step1 Host.exe) (fun st' ↦
      st'.pc = Kraken.label! ".LWhirRecursiveProverWithPreparedBasis_1340" ∨
      (ZeroedCall k 4888 st.data st' ∧
        (reg st.data .r13 = BitVec.ofNat 64 1 → 0 < (reg st'.data .rdi).toNat))) st :=
  walk_then hp wWhirShift (siteEnv_wf (k := k) (i := 4888) hf) ⟨trivial, rfl, trivial⟩ hpc
    siteS_match
    ⟨fun _ ⟨_, _, h⟩ ↦ .done _ (.inl h),
      fun _ ⟨hm, _, h⟩ ↦ .done _ (.inr ⟨.of_leaf hm h rfl (.inl rfl) rfl,
        fun h13 ↦ shift_pos hm (x := .reg .r13) rfl h13⟩), trivial⟩

/-- **The first site, from directive `4863`**, which sets R13: a jump to the sort of several
queries, the panic of a shift by `63`, or the call with alignment `1` and a positive size. -/
theorem whir_site_shift_fall (hp : Placed code k) (hf : Frame st.data 1920)
    (hpc : st.pc = Host.addrOf (k + 4863)) :
    Eventually (step1 Host.exe) (fun st' ↦
      st'.pc = Kraken.label! ".LWhirRecursiveProverWithPreparedBasis_1150" ∨
      st'.pc = Kraken.label! ".LWhirRecursiveProverWithPreparedBasis_1340" ∨
      (ZeroedCall k 4888 st.data st' ∧ 0 < (reg st'.data .rdi).toNat)) st :=
  walk_then hp wWhirFall (siteEnv_wf (k := k) (i := 4888) hf) ⟨trivial, trivial, rfl, trivial⟩ hpc
    siteS_match
    ⟨fun _ ⟨_, _, h⟩ ↦ .done _ (.inl h), fun _ ⟨_, _, h⟩ ↦ .done _ (.inr (.inl h)),
      fun _ ⟨hm, _, h⟩ ↦ .done _ (.inr (.inr ⟨.of_leaf hm h rfl (.inl rfl) rfl,
        shift_pos hm (x := .lit 1) rfl rfl⟩)), trivial⟩

/-- **The first site, from directive `7035`**, which sets R13 at the end of the insertion sort's
loop: the panic of a shift by `63`, the call with alignment `1` and a positive size, or the loop's
next iteration. -/
theorem whir_site_shift_loop (hp : Placed code k) (hf : Frame st.data 1920)
    (hpc : st.pc = Host.addrOf (k + 7035)) :
    Eventually (step1 Host.exe) (fun st' ↦
      st'.pc = Kraken.label! ".LWhirRecursiveProverWithPreparedBasis_1340" ∨
      (ZeroedCall k 4888 st.data st' ∧ 0 < (reg st'.data .rdi).toNat) ∨
      st'.pc = Host.addrOf (k + 7037)) st :=
  walk_then hp wWhirLoop (siteEnv_wf (k := k) (i := 4888) hf) ⟨trivial, rfl, trivial, trivial⟩ hpc
    siteS_match
    ⟨fun _ ⟨_, _, h⟩ ↦ .done _ (.inl h),
      fun _ ⟨hm, _, h⟩ ↦ .done _ (.inr (.inl ⟨.of_leaf hm h rfl (.inl rfl) rfl,
        shift_pos hm (x := .lit 1) rfl rfl⟩)),
      fun _ ⟨_, _, h⟩ ↦ .done _ (.inr (.inr h)), trivial⟩

/-- **The first site, from directive `7525`**, which sets R13 after the call of the sort: the panic
of a shift by `63`, or the call with alignment `1` and a positive size. -/
theorem whir_site_shift_sort (hp : Placed code k) (hf : Frame st.data 1920)
    (hpc : st.pc = Host.addrOf (k + 7525)) :
    Eventually (step1 Host.exe) (fun st' ↦
      st'.pc = Kraken.label! ".LWhirRecursiveProverWithPreparedBasis_1340" ∨
      (ZeroedCall k 4888 st.data st' ∧ 0 < (reg st'.data .rdi).toNat)) st :=
  walk_then hp wWhirSort (siteEnv_wf (k := k) (i := 4888) hf) ⟨trivial, rfl, trivial⟩ hpc
    siteS_match
    ⟨fun _ ⟨_, _, h⟩ ↦ .done _ (.inl h),
      fun _ ⟨hm, _, h⟩ ↦ .done _ (.inr ⟨.of_leaf hm h rfl (.inl rfl) rfl,
        shift_pos hm (x := .lit 1) rfl rfl⟩), trivial⟩

/-- **The second site**: the word at `456(%rsp)` is negative or zero and the code branches, or the
call with alignment `1` and that word, positive, as the size. -/
theorem whir_site_len (hp : Placed code k) (hf : Frame st.data 464)
    (hpc : st.pc = Host.addrOf (k + 5111)) :
    Eventually (step1 Host.exe) (fun st' ↦
      st'.pc = Kraken.label! ".LWhirRecursiveProverWithPreparedBasis_1429" ∨
      st'.pc = Kraken.label! ".LWhirRecursiveProverWithPreparedBasis_874" ∨
      (ZeroedCall k 5120 st.data st' ∧ 0 < (reg st'.data .rdi).toNat)) st :=
  walk_then hp wWhirLen (siteEnv_wf (k := k) (i := 5120) hf) ⟨trivial, trivial, rfl, trivial⟩ hpc
    siteS_match
    ⟨fun _ ⟨_, _, h⟩ ↦ .done _ (.inl h), fun _ ⟨_, _, h⟩ ↦ .done _ (.inr (.inl h)),
      fun st1 ⟨hm, hc, h⟩ ↦ .done _ (.inr (.inr ⟨.of_leaf hm h rfl (.inl rfl) rfl, by
        rw [show reg st1.data .rdi = Sym.eval _ (.load 0 464 8) from
          hm.regs .rdi (.load 0 464 8) rfl]
        exact pos_of_test hc.1⟩)), trivial⟩

end

#guard_axioms whir_site_shift
#guard_axioms whir_site_shift_fall
#guard_axioms whir_site_shift_loop
#guard_axioms whir_site_shift_sort
#guard_axioms whir_site_len

end ProverX64V3Clmul.Runtime.ZeroedSite
