module

public import Elf.X64.Sym.Cfg.RtKeep
public import ProverX64V3Clmul.BitFold.Cuts
public import Bridge.ProverAsm.Statement.Runtime.Basic
public import ProverAsm.Runtime.X64.CallR
public import ProverAsm.Runtime.X64.ClaimEnds
public import ProverAsm.Runtime.X64.FailCall
public import Elf.X64.Sym.Cfg.Rt
public meta import Elf.X64.Sym.Cfg.Rt
public meta import ProverX64V3Clmul.BitFold.Cuts
public meta import Elf.X64.Sym.WalkCmd

/-!
# `BitFold::new`, x86v3clmul: the calls of stop entries

A walk's calls must all return to its cut's `ret` (`Stop.RetOk`), so the calls of stop entries
whose return address is another are cuts of the main walks (`cuts`), each with a walk of its own from the 8 bytes below RSP:

- `stop_leaf`: the panics, `capacity_overflow` at 31 and `panic_fmt` at `.LBB744_50` (299), end at a stop entry;
- `fail_leaf`: the failed allocations, `handle_error` at `.LBB744_52` (307) and `.LBB744_15` (311), end at `FailStop`;
- `nullCalls k`: the two calls of `malloc` of the function placed at `k`, whose failures these are.
-/

namespace ProverX64V3Clmul.BitFold

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverX64V3Clmul.Field.BitFoldNew (code)

set_option Elab.async false

@[expose] public section

sym_walk wStop31 := run code (jumpTable code) [] 31 stopS
sym_walk wStop299 := run code (jumpTable code) [] 299 stopS
sym_walk wStop307 := run code (jumpTable code) [] 307 stopS
sym_walk wStop311 := run code (jumpTable code) [] 311 stopS

/-- The directives of the panics' cuts, and of the failed allocations'. -/
def stopCuts : List Nat := [31, 299]
def failCuts : List Nat := [307, 311]

/-- **The calls of `malloc`** of the function placed at `k`: the tables' block and the nibbles'. Their failures end at `handle_error`. -/
def nullCalls [Host] (k : Nat) : List LibSite := [.c "malloc" (Host.addrOf (k + 38)) VecExit, .c "malloc" (Host.addrOf (k + 89)) VecExit]

end

public section

variable [Host] {k : Nat}

theorem nullCalls_exits : AllocExits (nullCalls k) := fun s hs st h hr ↦ by
  simp only [nullCalls, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl <;> exact FailStop.alloc ⟨h.1, h.2, hr⟩

/-- **A panic's cut**: from a state at one of `stopCuts` whose 8 bytes below RSP are data memory, the run is at a stop. -/
theorem stop_site (hp : Placed code k) {Rd Wr : BitVec 64 → Prop} {d : Nat} (hd : d ∈ stopCuts) {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + d)) (h8 : 8 ≤ (rspOf st.data).toNat)
    (hmap : Mapped st.data.dmem (rspOf st.data - 8#64) 8)
    (hin : ∀ i < 8, Rd (rspOf st.data - 8#64 + BitVec.ofNat 64 i) ∧ Wr (rspOf st.data - 8#64 + BitVec.ofNat 64 i)) :
    Eventually (step1Acc Rd Wr Host.exe) AtStop st := by
  simp only [stopCuts, List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl
  · exact stop_callAcc hp wStop31 (fun lf hlf => by
      simp only [List.mem_singleton] at hlf; subst hlf; exact ⟨_, by simp [stopEntries], rfl⟩)
      hpc h8 hmap (fun i hi => (hin i hi).1) (fun i hi => (hin i hi).2)
  · exact stop_callAcc hp wStop299 (fun lf hlf => by
      simp only [List.mem_singleton] at hlf; subst hlf; exact ⟨_, by simp [stopEntries], rfl⟩)
      hpc h8 hmap (fun i hi => (hin i hi).1) (fun i hi => (hin i hi).2)

/-- **A failed allocation's cut**, likewise: the run is at `handle_error` with a layout. -/
theorem fail_site (href : Host.refuses) (hp : Placed code k) {Rd Wr : BitVec 64 → Prop} {d : Nat} (hd : d ∈ failCuts) {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + d)) (h8 : 8 ≤ (rspOf st.data).toNat)
    (hmap : Mapped st.data.dmem (rspOf st.data - 8#64) 8)
    (hin : ∀ i < 8, Rd (rspOf st.data - 8#64 + BitVec.ofNat 64 i) ∧ Wr (rspOf st.data - 8#64 + BitVec.ofNat 64 i)) :
    Eventually (step1Acc Rd Wr Host.exe) FailStop st := by
  simp only [failCuts, List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl
  · exact fail_callAcc hp wStop307 (fun lf hlf ↦ by
      simp only [List.mem_singleton] at hlf; subst hlf; exact ⟨rfl, by decide +kernel⟩) (c := 8) (by decide)
      hpc h8 hmap (fun i hi => (hin i hi).1) (fun i hi => (hin i hi).2) href
  · exact fail_callAcc hp wStop311 (fun lf hlf ↦ by
      simp only [List.mem_singleton] at hlf; subst hlf; exact ⟨rfl, by decide +kernel⟩) (c := 1) (by decide)
      hpc h8 hmap (fun i hi => (hin i hi).1) (fun i hi => (hin i hi).2) href

/-- **A leaf at a cut of these**, RSP 8 into the frame (region 0 of `fsz + 8` bytes): the 8 bytes below RSP are the frame's first, and the run
goes on as `site` says. -/
theorem leaf_site {K : X64.Conf} {m0 : MachineData} {fsz : Nat} {Out : BitVec 64 → Prop}
    {H : (Nat → BitVec 64) → BitVec 64 → Prop} {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st st' : MachineState} {rel : Option (BitVec 64 → Prop)} (hA : At2 k m0 fsz Out H A P g st rel)
    {b : BitVec 64} {n : Nat} (h0 : (A.envAt k g st.data).regions[0]? = some (b, n)) (hn : 8 < n)
    (hin : ∀ i < 8, K.Rd (b + BitVec.ofNat 64 i) ∧ K.Wr (b + BitVec.ofNat 64 i))
    {S : SState} (hm : Match (A.envAt k g st.data) S st'.data) (hrsp : S.reg .rsp = some (.ptr 0 8)) {F : MachineState → Prop}
    (site : 8 ≤ (rspOf st'.data).toNat → Mapped st'.data.dmem (rspOf st'.data - 8#64) 8 →
      (∀ i < 8, K.Rd (rspOf st'.data - 8#64 + BitVec.ofNat 64 i) ∧ K.Wr (rspOf st'.data - 8#64 + BitVec.ofNat 64 i)) →
      Eventually (step1Acc K.Rd K.Wr Host.exe) F st') : Eventually (step1Acc K.Rd K.Wr Host.exe) F st' := by
  have hnw := hA.wf.noWrap 0 b n h0
  have hr : rspOf st'.data = b + 8#64 := by
    rw [show rspOf st'.data = _ from hm.regs .rsp _ hrsp]
    show (A.envAt k g st.data).base 0 + BitVec.ofInt 64 8 = _
    rw [Env.base_eq h0]
    rfl
  have hb8 : (b + 8#64).toNat = b.toNat + 8 := toNat_add_ofNat b 8 (by omega)
  refine site (by rw [hr, hb8]; omega) (fun i hi => ?_) fun i hi => ?_
  · rw [hr, BitVec.add_sub_cancel]
    exact hm.kept_ro hA.wf _ (hA.wf.mapped 0 b n h0 i (by omega))
  · rw [hr, BitVec.add_sub_cancel]
    exact hin i hi

/-- **A leaf at a panic's cut**: the run is at a stop, by the steps of any `K` that has the frame's first 8 bytes. -/
theorem stop_leaf (href : Host.refuses) (hp : Placed code k) {K : X64.Conf} {m0 : MachineData} {fsz : Nat} {Out : BitVec 64 → Prop}
    {H : (Nat → BitVec 64) → BitVec 64 → Prop} {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st st' : MachineState} {rel : Option (BitVec 64 → Prop)} (hA : At2 k m0 fsz Out H A P g st rel)
    {b : BitVec 64} {n : Nat} (h0 : (A.envAt k g st.data).regions[0]? = some (b, n)) (hn : 8 < n)
    (hin : ∀ i < 8, K.Rd (b + BitVec.ofNat 64 i) ∧ K.Wr (b + BitVec.ofNat 64 i))
    {S : SState} (hm : Match (A.envAt k g st.data) S st'.data) (hrsp : S.reg .rsp = some (.ptr 0 8))
    {d : Nat} (hd : d ∈ stopCuts) (hpc : st'.pc = Host.addrOf (k + d)) :
    Eventually K.tr AtStop st' := (leaf_site hA h0 hn hin hm hrsp (stop_site hp hd hpc)).of_lift K.lift

/-- **A leaf at a failed allocation's cut**: the run of the code alone is at `handle_error` with a layout. -/
theorem fail_leaf (href : Host.refuses) (hp : Placed code k) {K : X64.Conf} {m0 : MachineData} {fsz : Nat} {Out : BitVec 64 → Prop}
    {H : (Nat → BitVec 64) → BitVec 64 → Prop} {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st st' : MachineState} {rel : Option (BitVec 64 → Prop)} (hA : At2 k m0 fsz Out H A P g st rel)
    {b : BitVec 64} {n : Nat} (h0 : (A.envAt k g st.data).regions[0]? = some (b, n)) (hn : 8 < n)
    (hin : ∀ i < 8, K.Rd (b + BitVec.ofNat 64 i) ∧ K.Wr (b + BitVec.ofNat 64 i))
    {S : SState} (hm : Match (A.envAt k g st.data) S st'.data) (hrsp : S.reg .rsp = some (.ptr 0 8))
    {d : Nat} (hd : d ∈ failCuts) (hpc : st'.pc = Host.addrOf (k + d)) :
    Eventually (step1Acc K.Rd K.Wr Host.exe) FailStop st' := leaf_site hA h0 hn hin hm hrsp (fail_site href hp hd hpc)

end

end ProverX64V3Clmul.BitFold
