module

public import ProverX64V3Clmul.Runtime.ZeroedSiteWhir
public meta import ProverX64V3Clmul.Runtime.ZeroedSiteWhir
public meta import Elf.X64.Sym.WalkCmd
public import Bridge.ProverX64V3Clmul.Code.Whir.WhirRecursiveProverWithPreparedBasis
public meta import Bridge.ProverX64V3Clmul.Code.Whir.WhirRecursiveProverWithPreparedBasis

/-!
# The first site's join, from the NTT table's construction (x86-64)

`whir_site_shift` takes R13 as `1` at the block's join (directive `4870`). Of the join's four
predecessors, three set R13 (`4863`, `7035`, `7525`); the fourth, directive `4782`, jumps to it
from `.L…_755`, whose only predecessor is the `jz` at `4685`. R13 is set to `1` at `4636`, and
`4654` calls `AdditiveNttF64::standard`, whose contract (`StandardPost`) says nothing of the
registers it keeps.

- `Frame.of_match`: a walk's state keeps the frame;
- `whir_join`: from directive `4655`, with R13 `1` and the frame, the machine leaves for
  `.L…_1312`, calls `__rust_alloc` at `4772`, or reaches the join with R13 `1` and the frame;
- `whir_site_shift_from_standard`: from `4655`, the first site's call of `__rust_alloc_zeroed` has
  its request, or the machine leaves by one of those exits or the panic.

The premise of R13 at `4655` is the one that remains: it holds if `standard` keeps its
callee-saved registers, which `StandardPost` (`Bridge/ProverAsm/Statement/Commit/X64.lean`) does
not state (`Saved`, as `TwiddlePost` has it).
-/

namespace ProverX64V3Clmul.Runtime.ZeroedSite

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime
open ProverX64V3Clmul.Whir.WhirRecursiveProverWithPreparedBasis

set_option Elab.async false

@[expose] public section

sym_walk wToJoin := run code [(4685, 4778), (4782, 4870)] [4870] 4655 (siteS 2464)

end

public section

variable [Host] {k : Nat} {m : MachineData} {st : MachineState}

/-- A state that matches a walk's state, RSP its start, keeps the frame (or a part of it). -/
theorem Frame.of_match {S : SState} {j n n' : Nat} (hf : Frame m n) (hn : n' ≤ n)
    (hm : Match (siteEnv k j n m) S st.data) (hsp : S.reg .rsp = some (.ptr 0 8)) :
    Frame st.data n' := by
  have h : rspOf st.data = rspOf m - BitVec.ofNat 64 8 + BitVec.ofInt 64 8 := hm.regs .rsp _ hsp
  have hr : rspOf st.data = rspOf m := by
    rw [h, show BitVec.ofInt 64 8 = BitVec.ofNat 64 8 by decide, BitVec.sub_add_cancel]
  have hb : (siteEnv k j n m).regions[0]? = some (rspOf m - BitVec.ofNat 64 8, n + 8) := rfl
  refine ⟨by rw [hr]; exact hf.1, by rw [hr]; exact Nat.le_trans (Nat.add_le_add_left hn _) hf.2.1,
    fun x hx ↦ ?_⟩
  rw [hr, hm.mem 0 _ _ hb x (by omega), memByte_eq_ro (siteEnv_wf hf) hb (by omega)]
  rfl

/-- **From directive `4655`**, after the call of `standard`, with R13 `1`: the exit `.L…_1312`, the
call of `__rust_alloc` at `4772`, or the join `4870` (by the `jz` at `4685` and the jump at `4782`)
with R13 `1` and the frame. -/
theorem whir_join (hp : Placed code k) (hf : Frame st.data 2464)
    (hpc : st.pc = Host.addrOf (k + 4655)) (h13 : reg st.data .r13 = BitVec.ofNat 64 1) :
    Eventually (step1 Host.exe) (fun st' ↦
      st'.pc = Kraken.label! ".LWhirRecursiveProverWithPreparedBasis_1312" ∨
      st'.pc = Kraken.label! rustAllocLabel ∨
      (st'.pc = Host.addrOf (k + 4870) ∧ reg st'.data .r13 = BitVec.ofNat 64 1 ∧
        Frame st'.data 1920)) st :=
  walk_then hp wToJoin (siteEnv_wf (k := k) (i := 4691) hf) ⟨trivial, trivial, rfl, trivial⟩ hpc
    siteS_match
    ⟨fun _ ⟨_, _, h⟩ ↦ .done _ (.inl h),
      fun st1 ⟨hm, _, h⟩ ↦ .done _ (.inr (.inr ⟨h,
        by rw [show reg st1.data .r13 = _ from hm.regs .r13 (.reg .r13) rfl]; exact h13,
        Frame.of_match hf (by omega) hm rfl⟩)),
      fun _ ⟨_, _, h⟩ ↦ .done _ (.inr (.inl h.1)), trivial⟩

/-- **The first site from directive `4655`**: the exits, the panic of a shift by `63`, or the call of
`__rust_alloc_zeroed` with alignment `1`, the wrapper's entry with its request, if R13 is `1`. -/
theorem whir_site_shift_from_standard (hp : Placed code k) (hf : Frame st.data 2464)
    (hpc : st.pc = Host.addrOf (k + 4655)) (h13 : reg st.data .r13 = BitVec.ofNat 64 1) :
    Eventually (step1 Host.exe) (fun st' ↦
      st'.pc = Kraken.label! ".LWhirRecursiveProverWithPreparedBasis_1312" ∨
      st'.pc = Kraken.label! rustAllocLabel ∨
      st'.pc = Kraken.label! ".LWhirRecursiveProverWithPreparedBasis_1340" ∨
      ∃ m' : MachineData, ZeroedCall k 4888 m' st' ∧
        zeroedWrapperRequestFirstAt st' (reg st'.data .rdi).toNat 1) st := by
  refine eventually_trans _ _ _ st (whir_join hp hf hpc h13) ?_
  rintro s (h | h | ⟨hpc', h13', hf'⟩)
  · exact .done _ (.inl h)
  · exact .done _ (.inr (.inl h))
  · exact (whir_site_shift hp hf' hpc' h13').mono fun _ h ↦
      h.elim (fun h ↦ .inr (.inr (.inl h))) fun ⟨c, r⟩ ↦ .inr (.inr (.inr ⟨s.data, c, r⟩))

end

#guard_axioms Frame.of_match
#guard_axioms whir_join
#guard_axioms whir_site_shift_from_standard

end ProverX64V3Clmul.Runtime.ZeroedSite
