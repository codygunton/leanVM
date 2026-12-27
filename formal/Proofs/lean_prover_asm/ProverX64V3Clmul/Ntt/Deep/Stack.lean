module

public import ProverAsm.Contract.Commit.StackOff
public import Bridge.ProverX64V3Clmul.Code.Ntt.DeepDeepPassClosure0
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import Bridge.ProverX64V3Clmul.Code.Ntt.DeepDeepPassClosure0
import ProverAsm.Heavy

/-!
# `DeepPass::in_place`'s closure: the stack of its sink's call

The closure (`DeepDeepPassClosure0.code`) calls the sink at two directives: 191 for a deferred task and 221 for another
task. These lemmas give the callee's stack from the closure's own instructions. They do not use `DeepInPlaceSpec`, which
does not say how `Ss` and `S` compare.

- `deep_prologue`: the six pushes and `subq $104, %rsp`. At the exit block (244), RSP is `152` below the entry's. At the
  entry of `__tls_get_addr`, the first callee, RSP is `160` below it, with the return address.
- `deep_sink_call`: the `callq *40(%rax)` at 191 or 221, with RSP `152` below the entry's, enters the sink with RSP
  `160` below it.
- `deep_sink_stack`: so the sink's `Ss` bytes and its return address are in the closure's `S` bytes, if
  `Ss + 160 ≤ S`.

`deep_sink_call` takes the body's RSP as a premise. The walk of the task loop from 16 to 191 and 221 gives it. That walk
is not here.
-/

namespace ProverX64V3Clmul.Ntt.Deep

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime
open ProverX64V3Clmul.Ntt.DeepDeepPassClosure0 (code)

@[expose] public section

/-- At the closure's entry: the frame (the `160` bytes below RSP and the return address), the word at RDI. -/
def stackEntryS : SState := initRo [1] [168, 8] [(.rsp, .ptr 0 160), (.rdi, .ptr 1 0)]

/-- At the sink's call: the `8` bytes below RSP, the vtable's `call` slot `40` bytes past RAX. -/
def stackCallS : SState := initRo [1] [8, 8] [(.rsp, .ptr 0 8), (.rax, .ptr 1 (-40))]

/-- The environment of the machine `d` with two regions, the second read-only, and the return address `ret`. -/
def twoEnv (d : MachineData) (b b' : BitVec 64) (n n' : Nat) (ret : BitVec 64) : Env :=
  { Env.ofMachine d [(b, n), (b', n')] (fun _ ↦ 0) ret with roRegions := [1] }

end

public section

sym_walk wStackEntry := run code [(10, 244)] [244] 0 stackEntryS
sym_walk wStackCall191 := run code [] [] 191 stackCallS
sym_walk wStackCall221 := run code [] [] 221 stackCallS

theorem stackEntry_ok : wStackEntry.S0.reg .rsp = some (.ptr 0 8) ∧ wStackEntry.S1.reg .rsp = some (.ptr 0 0) := by
  decide +kernel

theorem stackCall_ok : wStackCall191.S0.reg .rsp = some (.ptr 0 0) ∧ wStackCall221.S0.reg .rsp = some (.ptr 0 0) := by
  decide +kernel

theorem twoEnv_wf {d : MachineData} {b b' ret : BitVec 64} {n n' : Nat} (hm : Mapped d.dmem b n) (hn : NoWrap b n)
    (hm' : Mapped d.dmem b' n') (hn' : NoWrap b' n') (hap : Apart b n b' n') : (twoEnv d b b' n n' ret).WFRo := by
  refine Env.wf_of_ro ⟨⟨hm, hn⟩, ⟨hm', hn'⟩, trivial⟩ ?_
  intro r r' b1 b2 n1 n2 hr hne h1 h2
  change [(b, n), (b', n')][r]? = some (b1, n1) at h1
  change [(b, n), (b', n')][r']? = some (b2, n2) at h2
  change r ∉ [1] at hr
  have hr2 := (List.getElem?_eq_some_iff.mp h1).1
  have hr2' := (List.getElem?_eq_some_iff.mp h2).1
  simp only [List.mem_singleton, List.length_cons, List.length_nil] at hr hr2 hr2'
  obtain rfl : r = 0 := by omega
  obtain rfl : r' = 1 := by omega
  simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq, Prod.mk.injEq] at h1 h2
  obtain ⟨rfl, rfl⟩ := h1
  obtain ⟨rfl, rfl⟩ := h2
  exact hap

/-- `8` bytes above `160` below `r` is `152` below `r`. -/
theorem sub_160_8 (r : BitVec 64) : r - BitVec.ofNat 64 160 + BitVec.ofInt 64 8 = r - BitVec.ofNat 64 152 := by
  rw [show BitVec.ofInt 64 8 = BitVec.ofNat 64 8 by decide]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

theorem sub_160_0 (r : BitVec 64) : r - BitVec.ofNat 64 160 + BitVec.ofInt 64 0 = r - BitVec.ofNat 64 160 := by
  rw [show BitVec.ofInt 64 0 = 0#64 by decide, BitVec.add_zero]

variable [Host] {k : Nat}

/-- **The closure's frame, from its first instructions**: from the entry the machine reaches the exit block with RSP
`152` below the entry's, or the entry of its first callee with RSP `160` below it. -/
theorem deep_prologue (hp : NativeRustcX64.Placed code k) {m : MachineData}
    (hm : Mapped m.dmem (rspOf m - BitVec.ofNat 64 160) 168) (hn : NoWrap (rspOf m - BitVec.ofNat 64 160) 168)
    (hme : Mapped m.dmem (reg m .rdi) 8) (hne : NoWrap (reg m .rdi) 8)
    (hap : Apart (rspOf m - BitVec.ofNat 64 160) 168 (reg m .rdi) 8) :
    Eventually (step1 Host.exe) (fun st ↦
      (st.pc = Host.addrOf (k + 244) ∧ rspOf st.data = rspOf m - BitVec.ofNat 64 152) ∨
      (retOf st.data = Host.addrOf (k + 16) ∧ rspOf st.data = rspOf m - BitVec.ofNat 64 160))
      ⟨m, Host.addrOf (k + 0)⟩ := by
  obtain ⟨h0, h1⟩ := stackEntry_ok
  have hrsp : rspOf m = rspOf m - BitVec.ofNat 64 160 + BitVec.ofInt 64 160 := by
    rw [show BitVec.ofInt 64 160 = BitVec.ofNat 64 160 by decide, BitVec.sub_add_cancel]
  have hrdi : reg m .rdi = reg m .rdi + BitVec.ofInt 64 0 := by
    rw [show BitVec.ofInt 64 0 = 0#64 by decide, BitVec.add_zero]
  have hM : Match (twoEnv m (rspOf m - BitVec.ofNat 64 160) (reg m .rdi) 168 8 (Host.addrOf (k + 16)).toBitVec)
      stackEntryS m :=
    match_ofMachine_ro ⟨rfl, rfl, trivial⟩ ⟨hrsp, hrdi, trivial⟩ trivial trivial trivial
  have hwf := twoEnv_wf (ret := (Host.addrOf (k + 16)).toBitVec) hm hn hme hne hap
  exact walk_then (env := twoEnv m (rspOf m - BitVec.ofNat 64 160) (reg m .rdi) 168 8
      (Host.addrOf (k + 16)).toBitVec) (st := ⟨m, Host.addrOf (k + 0)⟩) hp wStackEntry hwf ⟨trivial, rfl, trivial⟩
    rfl hM
    ⟨fun st ⟨hs, _, hpc⟩ ↦ .done _ (.inl ⟨hpc, (hs.regs .rsp _ h0).trans (sub_160_8 (rspOf m))⟩),
      fun st ⟨hs, _, hpc⟩ ↦ .done _ (.inr ⟨hpc.2, (hs.regs .rsp _ h1).trans (sub_160_0 (rspOf m))⟩), trivial⟩

/-- **The sink's call of the closure entered at `m`**, at directive 191 or 221, from the data `d` with RSP `152` below
the entry's: the sink's entry has RSP `160` below the entry's. -/
theorem deep_sink_call (hp : NativeRustcX64.Placed code k) {i : Nat} (hi : i = 191 ∨ i = 221) {m d : MachineData}
    (hrsp : rspOf d = rspOf m - BitVec.ofNat 64 152)
    (hm : Mapped d.dmem (rspOf m - BitVec.ofNat 64 160) 8) (hn : NoWrap (rspOf m - BitVec.ofNat 64 160) 8)
    (hms : Mapped d.dmem (reg d .rax + 40#64) 8) (hns : NoWrap (reg d .rax + 40#64) 8)
    (hap : Apart (rspOf m - BitVec.ofNat 64 160) 8 (reg d .rax + 40#64) 8) :
    Eventually (step1 Host.exe) (fun st ↦
      retOf st.data = Host.addrOf (k + (i + 1)) ∧ rspOf st.data = rspOf m - BitVec.ofNat 64 160)
      ⟨d, Host.addrOf (k + i)⟩ := by
  obtain ⟨h1, h2⟩ := stackCall_ok
  have hs : rspOf d = rspOf m - BitVec.ofNat 64 160 + BitVec.ofInt 64 8 := hrsp.trans (sub_160_8 (rspOf m)).symm
  have ha : reg d .rax = reg d .rax + 40#64 + BitVec.ofInt 64 (-40) := by
    rw [BitVec.add_assoc, show 40#64 + BitVec.ofInt 64 (-40) = 0#64 by decide, BitVec.add_zero]
  have hM : Match (twoEnv d (rspOf m - BitVec.ofNat 64 160) (reg d .rax + 40#64) 8 8
      (Host.addrOf (k + (i + 1))).toBitVec) stackCallS d :=
    match_ofMachine_ro ⟨rfl, rfl, trivial⟩ ⟨hs, ha, trivial⟩ trivial trivial trivial
  have hwf := twoEnv_wf (ret := (Host.addrOf (k + (i + 1))).toBitVec) hm hn hms hns hap
  rcases hi with rfl | rfl
  · exact walk_then hp wStackCall191 hwf ⟨rfl, trivial⟩ rfl hM
      ⟨fun st ⟨hs, _, hpc⟩ ↦ .done _ ⟨hpc.2, (hs.regs .rsp _ h1).trans (sub_160_0 (rspOf m))⟩, trivial⟩
  · exact walk_then hp wStackCall221 hwf ⟨rfl, trivial⟩ rfl hM
      ⟨fun st ⟨hs, _, hpc⟩ ↦ .done _ ⟨hpc.2, (hs.regs .rsp _ h2).trans (sub_160_0 (rspOf m))⟩, trivial⟩

omit [Host] in
/-- **The sink's stack is in the closure's**: a callee entered `160` below the closure's entry with `Ss` bytes of stack
stays in the closure's `S` bytes and its return address, if `Ss + 160 ≤ S`. -/
theorem deep_sink_stack {m d : MachineData} {S Ss : Nat} (hS : S ≤ (rspOf m).toNat) (hk : Ss + 160 ≤ S)
    (hd : rspOf d = rspOf m - BitVec.ofNat 64 160) {q : BitVec 64} (hq : scratchRet d Ss q) : scratchRet m S q := by
  have h1 : (rspOf d).toNat = (rspOf m).toNat - 160 := by rw [hd]; exact Fragment.sub_toNat (by omega)
  exact ProverAsm.Contract.Commit.inRange_nested hS (by omega) hk hq

end

#guard_axioms deep_prologue
#guard_axioms deep_sink_call
#guard_axioms deep_sink_stack

end ProverX64V3Clmul.Ntt.Deep
