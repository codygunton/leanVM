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

- `whir_site_shift`: the size is `1 << (μ - κ)`, R13 shifted by a count the code masks to `[0, 64)`
  and tests against `63`: a count of `63` goes to the panic `.L…_1340`, so the size is at most
  `2 ^ 62`. From directive `4870`, where the block's four predecessors join, the entry's size is
  `R13 << count`, `R13` being `1`; three predecessors set it as they enter
  (`whir_site_shift_fall`, from directive `4863`, `whir_site_shift_loop`, from `7035`,
  `whir_site_shift_sort`, from `7525`), the fourth (directive `4782`) enters with the `1` that the
  function set before;
- `whir_site_len`: the size is the word at `456(%rsp)`, which the code tests: from directive `5111`
  the machine leaves for `.L…_1429` (the word is negative) or `.L…_874` (it is zero), or reaches the
  call with a positive size below `2 ^ 63`.

Each call's entry has its request (`zeroedWrapperRequestFirstAt`): the size positive, `size + 1 ≤
2 ^ 63`, at alignment `1`. No proof of the function exists yet. Its contract, of the round's
commitment in `whir_open`, will use these at the two calls.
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

/-- A count masked to six bits and not `63` is at most `62`. -/
theorem and63_le (u : BitVec 64) : (BinOp.apply .and .W32 u (BitVec.ofNat 64 63)).toNat ≤ 63 := by
  have h63 : ((BitVec.ofNat 64 63).setWidth 32).toNat = 63 := by decide
  have : BinOp.apply .and .W32 u (BitVec.ofNat 64 63) =
      (u.setWidth 32 &&& (BitVec.ofNat 64 63).setWidth 32).setWidth 64 := rfl
  rw [this, BitVec.toNat_setWidth, BitVec.toNat_and, h63]
  exact Nat.le_trans (Nat.mod_le _ _) Nat.and_le_right

/-- `1` shifted left by a count of at most `62` is positive and at most `2 ^ 62`. -/
theorem one_shl_le (c : BitVec 64) (hc : c.toNat ≤ 62) :
    0 < (BinOp.apply .shl .W64 (BitVec.ofNat 64 1) c).toNat ∧
      (BinOp.apply .shl .W64 (BitVec.ofNat 64 1) c).toNat + 1 ≤ 2 ^ 63 := by
  have key : ∀ s ≤ 62, 0 < (BinOp.apply .shl .W64 (BitVec.ofNat 64 1) (BitVec.ofNat 64 s)).toNat ∧
      (BinOp.apply .shl .W64 (BitVec.ofNat 64 1) (BitVec.ofNat 64 s)).toNat + 1 ≤ 2 ^ 63 := by
    decide +kernel
  have := key c.toNat hc
  rwa [BitVec.ofNat_toNat, BitVec.setWidth_eq] at this

/-- The size of the first site: `x`, the value `1`, shifted by the count `u & 63`, which the leaf's
condition says is not `63`. -/
theorem shift_ok [Kraken.Labels] {env : Env} {x u : Sym} (hx : x.eval env = BitVec.ofNat 64 1)
    (hc : (SBool.cmp .eq .W64 (.bin .and .W32 u (.lit 63)) (.lit 63)).eval env = false) :
    0 < ((Sym.bin .shl .W64 x (.bin .and .W32 u (.lit 63))).eval env).toNat ∧
      ((Sym.bin .shl .W64 x (.bin .and .W32 u (.lit 63))).eval env).toNat + 1 ≤ 2 ^ 63 := by
  have hle := and63_le (u.eval env)
  have hne : (BinOp.apply .and .W32 (u.eval env) (BitVec.ofNat 64 63)).toNat ≠ 63 := by
    intro h
    have : BinOp.apply .and .W32 (u.eval env) (BitVec.ofNat 64 63) = BitVec.ofNat 64 63 := by
      apply BitVec.eq_of_toNat_eq
      rw [h]
      rfl
    simp [SBool.eval, CmpOp.apply, Sym.eval, this] at hc
  simp only [Sym.eval, hx]
  exact one_shl_le _ (by omega)

/-- `testq x, x` with ZF clear and SF clear: `x` is positive and below `2 ^ 63`. -/
theorem pos_of_test [Kraken.Labels] {env : Env} {x : Sym}
    (hz : (SBool.cmp .eq .W64 (.bin .and .W64 x x) (.lit 0)).eval env = false)
    (hs : (SBool.msb .W64 (.bin .and .W64 x x)).eval env = false) :
    0 < (x.eval env).toNat ∧ (x.eval env).toNat + 1 ≤ 2 ^ 63 := by
  have hne : x.eval env ≠ 0 := by
    simpa [SBool.eval, Sym.eval, CmpOp.apply, BinOp.apply, low, ext] using hz
  have hlt : (x.eval env).toNat < 2 ^ 63 := by
    have h : (x.eval env).msb = false := by
      simpa [SBool.eval, Sym.eval, BinOp.apply, low, ext] using hs
    rw [BitVec.msb_eq_decide] at h
    simpa using h
  exact ⟨Nat.pos_of_ne_zero fun h0 ↦ hne (BitVec.eq_of_toNat_eq h0), hlt⟩

variable [Host] {k : Nat} {st : MachineState}

/-- **The first site, from the block's join**: the panic of a shift by `63`, or the call with
alignment `1`, the wrapper's entry, with a request if R13 is `1`. -/
theorem whir_site_shift (hp : Placed code k) (hf : Frame st.data 1920)
    (hpc : st.pc = Host.addrOf (k + 4870)) (h13 : reg st.data .r13 = BitVec.ofNat 64 1) :
    Eventually (step1 Host.exe) (fun st' ↦
      st'.pc = Kraken.label! ".LWhirRecursiveProverWithPreparedBasis_1340" ∨
      (ZeroedCall k 4888 st.data st' ∧
        zeroedWrapperRequestFirstAt st' (reg st'.data .rdi).toNat 1)) st :=
  walk_then hp wWhirShift (siteEnv_wf (k := k) (i := 4888) hf) ⟨trivial, rfl, trivial⟩ hpc
    siteS_match
    ⟨fun _ ⟨_, _, h⟩ ↦ .done _ (.inl h),
      fun _ ⟨hm, hc, h⟩ ↦ .done _ (.inr ⟨.of_leaf hm h rfl (.inl rfl) rfl,
        zeroedFirst_of_leaf hm h.1 (.inl rfl) rfl rfl (shift_ok (env := siteEnv k 4888 1920 st.data) (x := .reg .r13) h13 hc.1).1
          (Nat.mod_one _) (shift_ok (env := siteEnv k 4888 1920 st.data) (x := .reg .r13) h13 hc.1).2⟩), trivial⟩

/-- **The first site, from directive `4863`**, which sets R13: a jump to the sort of several
queries, the panic of a shift by `63`, or the call with alignment `1`, the wrapper's entry with its
request. -/
theorem whir_site_shift_fall (hp : Placed code k) (hf : Frame st.data 1920)
    (hpc : st.pc = Host.addrOf (k + 4863)) :
    Eventually (step1 Host.exe) (fun st' ↦
      st'.pc = Kraken.label! ".LWhirRecursiveProverWithPreparedBasis_1150" ∨
      st'.pc = Kraken.label! ".LWhirRecursiveProverWithPreparedBasis_1340" ∨
      (ZeroedCall k 4888 st.data st' ∧
        zeroedWrapperRequestFirstAt st' (reg st'.data .rdi).toNat 1)) st :=
  walk_then hp wWhirFall (siteEnv_wf (k := k) (i := 4888) hf) ⟨trivial, trivial, rfl, trivial⟩ hpc
    siteS_match
    ⟨fun _ ⟨_, _, h⟩ ↦ .done _ (.inl h), fun _ ⟨_, _, h⟩ ↦ .done _ (.inr (.inl h)),
      fun _ ⟨hm, hc, h⟩ ↦ .done _ (.inr (.inr ⟨.of_leaf hm h rfl (.inl rfl) rfl,
        zeroedFirst_of_leaf hm h.1 (.inl rfl) rfl rfl (shift_ok (x := .lit 1) rfl hc.1).1
          (Nat.mod_one _) (shift_ok (x := .lit 1) rfl hc.1).2⟩)), trivial⟩

/-- **The first site, from directive `7035`**, which sets R13 at the end of the insertion sort's
loop: the panic of a shift by `63`, the call with alignment `1`, the wrapper's entry with its
request, or the loop's next iteration. -/
theorem whir_site_shift_loop (hp : Placed code k) (hf : Frame st.data 1920)
    (hpc : st.pc = Host.addrOf (k + 7035)) :
    Eventually (step1 Host.exe) (fun st' ↦
      st'.pc = Kraken.label! ".LWhirRecursiveProverWithPreparedBasis_1340" ∨
      (ZeroedCall k 4888 st.data st' ∧
        zeroedWrapperRequestFirstAt st' (reg st'.data .rdi).toNat 1) ∨
      st'.pc = Host.addrOf (k + 7037)) st :=
  walk_then hp wWhirLoop (siteEnv_wf (k := k) (i := 4888) hf) ⟨trivial, rfl, trivial, trivial⟩ hpc
    siteS_match
    ⟨fun _ ⟨_, _, h⟩ ↦ .done _ (.inl h),
      fun _ ⟨hm, hc, h⟩ ↦ .done _ (.inr (.inl ⟨.of_leaf hm h rfl (.inl rfl) rfl,
        zeroedFirst_of_leaf hm h.1 (.inl rfl) rfl rfl (shift_ok (x := .lit 1) rfl hc.1).1
          (Nat.mod_one _) (shift_ok (x := .lit 1) rfl hc.1).2⟩)),
      fun _ ⟨_, _, h⟩ ↦ .done _ (.inr (.inr h)), trivial⟩

/-- **The first site, from directive `7525`**, which sets R13 after the call of the sort: the panic
of a shift by `63`, or the call with alignment `1`, the wrapper's entry with its request. -/
theorem whir_site_shift_sort (hp : Placed code k) (hf : Frame st.data 1920)
    (hpc : st.pc = Host.addrOf (k + 7525)) :
    Eventually (step1 Host.exe) (fun st' ↦
      st'.pc = Kraken.label! ".LWhirRecursiveProverWithPreparedBasis_1340" ∨
      (ZeroedCall k 4888 st.data st' ∧
        zeroedWrapperRequestFirstAt st' (reg st'.data .rdi).toNat 1)) st :=
  walk_then hp wWhirSort (siteEnv_wf (k := k) (i := 4888) hf) ⟨trivial, rfl, trivial⟩ hpc
    siteS_match
    ⟨fun _ ⟨_, _, h⟩ ↦ .done _ (.inl h),
      fun _ ⟨hm, hc, h⟩ ↦ .done _ (.inr ⟨.of_leaf hm h rfl (.inl rfl) rfl,
        zeroedFirst_of_leaf hm h.1 (.inl rfl) rfl rfl (shift_ok (x := .lit 1) rfl hc.1).1
          (Nat.mod_one _) (shift_ok (x := .lit 1) rfl hc.1).2⟩), trivial⟩

/-- **The second site**: the word at `456(%rsp)` is negative or zero and the code branches, or the
call with alignment `1` and that word, positive and below `2 ^ 63`, as the size: the wrapper's
entry with its request. -/
theorem whir_site_len (hp : Placed code k) (hf : Frame st.data 464)
    (hpc : st.pc = Host.addrOf (k + 5111)) :
    Eventually (step1 Host.exe) (fun st' ↦
      st'.pc = Kraken.label! ".LWhirRecursiveProverWithPreparedBasis_1429" ∨
      st'.pc = Kraken.label! ".LWhirRecursiveProverWithPreparedBasis_874" ∨
      (ZeroedCall k 5120 st.data st' ∧
        zeroedWrapperRequestFirstAt st' (reg st'.data .rdi).toNat 1)) st :=
  walk_then hp wWhirLen (siteEnv_wf (k := k) (i := 5120) hf) ⟨trivial, trivial, rfl, trivial⟩ hpc
    siteS_match
    ⟨fun _ ⟨_, _, h⟩ ↦ .done _ (.inl h), fun _ ⟨_, _, h⟩ ↦ .done _ (.inr (.inl h)),
      fun _ ⟨hm, hc, h⟩ ↦ .done _ (.inr (.inr ⟨.of_leaf hm h rfl (.inl rfl) rfl,
        zeroedFirst_of_leaf hm h.1 (.inl rfl) rfl (v := .load 0 464 8) rfl
          (pos_of_test hc.1 hc.2.1).1 (Nat.mod_one _) (pos_of_test hc.1 hc.2.1).2⟩)),
      trivial⟩

end

#guard_axioms and63_le
#guard_axioms one_shl_le
#guard_axioms shift_ok
#guard_axioms pos_of_test
#guard_axioms whir_site_shift
#guard_axioms whir_site_shift_fall
#guard_axioms whir_site_shift_loop
#guard_axioms whir_site_shift_sort
#guard_axioms whir_site_len

end ProverX64V3Clmul.Runtime.ZeroedSite
