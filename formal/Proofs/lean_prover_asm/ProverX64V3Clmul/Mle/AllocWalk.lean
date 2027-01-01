module

public import ProverAsm.Runtime.X64.AllocStop
public import ProverAsm.Runtime.X64.ManyStop
public import ProverAsm.Runtime.X64.NullFrom
public import Elf.X64.Sym.WalkCmd
public import ProverX64V3Clmul.Pool.GPowers.Exec

/-!
# A walk that ends at the stop of a failed allocation

`alloc_of_walk`: a block of the code calls `raw_vec::handle_error`, with a layout's alignment in RDI, from a state whose
8 bytes below RSP are data memory. The run is then at the stop of a failed allocation (`FailStop`). The block sets RDI
itself or takes it from a register (`RdiIs`).

The allocations of the evaluators, each with its return address, for the function's code placed at `k`: `fillCalls` of `fill_eq_table`,
`packedCalls` of `packed_eq`, `mleCalls` of `mle_eval` and `parCalls` of `mle_eval_par`.
-/

namespace ProverX64V3Clmul.Mle

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime

@[expose] public section

/-- A walk's end `S'` has `v` in RDI: a literal, or the value of a register `r` at the walk's start `m`. -/
def RdiIs (S' : SState) (m : MachineData) (v : Nat) : Prop :=
  S'.reg .rdi = some (.lit v) ∨ ∃ r, S'.reg .rdi = some (.reg r) ∧ reg m r = BitVec.ofNat 64 v

/-- `fill_eq_table`'s allocations: `malloc` of `low` and of `high`. -/
def fillCalls [Host] (k : Nat) : List (Label × Int64) := [("malloc", Host.addrOf (k + 36)), ("malloc", Host.addrOf (k + 62))]

/-- `eq_table`'s own allocation: `malloc` of the table. -/
def eqTabCalls [Host] (k : Nat) : List (Label × Int64) := [("malloc", Host.addrOf (k + 21))]

/-- `packed_eq`'s allocations: `malloc` of the table and `posix_memalign` of the weights. -/
def packedCalls [Host] (k : Nat) : List (Label × Int64) := [("malloc", Host.addrOf (k + 14)), ("posix_memalign", Host.addrOf (k + 34))]

/-- `mle_eval`'s allocations: `malloc` of the folded table, for three coordinates or more (48) and for fewer (178). -/
def mleCalls [Host] (k : Nat) : List (Label × Int64) := [("malloc", Host.addrOf (k + 48)), ("malloc", Host.addrOf (k + 178))]

/-- `mle_eval_par`'s allocations: `malloc` of the high table and `posix_memalign` of the workers' slots. -/
def parCalls [Host] (k : Nat) : List (Label × Int64) := [("malloc", Host.addrOf (k + 70)), ("posix_memalign", Host.addrOf (k + 135))]

/-- The null check of a pointer, taken. -/
theorem null_of_cond {a : BitVec 64} (h : CmpOp.apply .eq .W64 (BinOp.apply .and .W64 a a) (BitVec.ofNat 64 0) = true) : a = 0 := by
  simpa [CmpOp.apply, BinOp.apply] using h

/-- **A walk to a call of `handle_error`** with `v ≠ 0` in RDI ends at the stop of a failed allocation. -/
theorem alloc_of_walk [Host] {code : List Directive} {k : Nat} (hp : Placed code k)
    {i j : Nat} {l : Label} {S' : SState}
    (hw : run code (jumpTable code) [] i (init [8] [(.rsp, .ptr 0 8)]) = some [⟨[], S', .call l j⟩])
    (hl : l = rawVecHandleErrorLabel) {st : MachineState} (v : Nat) (hdi : RdiIs S' st.data v)
    (hv : BitVec.ofNat 64 v ≠ 0)
    (hpc : st.pc = Host.addrOf (k + i)) (hmap : Mapped st.data.dmem (reg st.data .rsp - 8#64) 8)
    (hnw : NoWrap (reg st.data .rsp - 8#64) 8) {R : MachineState → Prop} (hR : ∀ st, FailStop st → R st) :
    Eventually (step1 Host.exe) R st := by
  let env : Env := Env.ofMachine st.data [(reg st.data .rsp - 8#64, 8)] (fun _ ↦ 0)
    (Host.addrOf (k + j)).toBitVec
  have hwf : env.WFRo := Env.wf_of_ro ⟨⟨hmap, hnw⟩, trivial⟩ fun q q' _ _ _ _ _ hne h1 h2 ↦ by
    have := (List.getElem?_eq_some_iff.mp h1).1
    have := (List.getElem?_eq_some_iff.mp h2).1
    simp only [env, Env.ofMachine, List.length_cons, List.length_nil] at *
    omega
  have hm : Match env (init [8] [(.rsp, .ptr 0 8)]) st.data :=
    match_ofMachine (m := st.data) (regions := [(reg st.data .rsp - 8#64, 8)]) (vars := fun _ ↦ 0)
      (ret := (Host.addrOf (k + j)).toBitVec) (sregions := [8]) (known := [(.rsp, .ptr 0 8)])
      (labels := []) (bounds := []) (aliases := []) ⟨rfl, trivial⟩
      ⟨by
        show reg st.data .rsp = reg st.data .rsp - 8#64 + BitVec.ofInt 64 8
        rw [show BitVec.ofInt 64 8 = 8#64 from rfl, BitVec.sub_add_cancel], trivial⟩
      trivial trivial trivial
  refine walk_then hp hw hwf (by simp [AllOf, Stop.RetOk, env]) hpc hm
    ⟨fun st' h ↦ .done _ (hR _ ⟨by rw [← hl]; exact h.2.2.1, ?_⟩), trivial⟩
  rcases hdi with e | ⟨r, e, h1⟩
  · rw [show reg st'.data .rdi = BitVec.ofNat 64 v from h.1.regs _ _ e]
    exact hv
  · rw [show reg st'.data .rdi = BitVec.ofNat 64 v from (h.1.regs _ _ e).trans h1]
    exact hv

/-- **A walk to a call of a stop entry**, with what the state there keeps of the one before: RDI, where the walk does not set it, and the memory but for the 8 bytes below RSP. -/
theorem stop_of_walk_kept [Host] {code : List Directive} {k : Nat} (hp : Placed code k) {i j : Nat} {l : Label} {S' : SState}
    (hw : run code (jumpTable code) [] i (init [8] [(.rsp, .ptr 0 8)]) = some [⟨[], S', .call l j⟩]) (hmem : S'.mem = [⟨0, 0, 8, .retAddr⟩]) {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + i)) (hmap : Mapped st.data.dmem (reg st.data .rsp - 8#64) 8) (hnw : NoWrap (reg st.data .rsp - 8#64) 8) {R : MachineState → Prop}
    (hR : ∀ st', st'.pc = Kraken.label! l → (S'.reg .rdi = some (.reg .rdi) → reg st'.data .rdi = reg st.data .rdi) →
      SameOutside st.data.dmem st'.data.dmem (InRange (reg st.data .rsp - 8#64) 8) → R st') : Eventually (step1 Host.exe) R st := by
  let env : Env := Env.ofMachine st.data [(reg st.data .rsp - 8#64, 8)] (fun _ ↦ 0)
    (Host.addrOf (k + j)).toBitVec
  have hwf : env.WFRo := Env.wf_of_ro ⟨⟨hmap, hnw⟩, trivial⟩ fun q q' _ _ _ _ _ hne h1 h2 ↦ by
    have := (List.getElem?_eq_some_iff.mp h1).1
    have := (List.getElem?_eq_some_iff.mp h2).1
    simp only [env, Env.ofMachine, List.length_cons, List.length_nil] at *
    omega
  have hm : Match env (init [8] [(.rsp, .ptr 0 8)]) st.data :=
    match_ofMachine (m := st.data) (regions := [(reg st.data .rsp - 8#64, 8)]) (vars := fun _ ↦ 0)
      (ret := (Host.addrOf (k + j)).toBitVec) (sregions := [8]) (known := [(.rsp, .ptr 0 8)])
      (labels := []) (bounds := []) (aliases := []) ⟨rfl, trivial⟩
      ⟨by
        show reg st.data .rsp = reg st.data .rsp - 8#64 + BitVec.ofInt 64 8
        rw [show BitVec.ofInt 64 8 = 8#64 from rfl, BitVec.sub_add_cancel], trivial⟩
      trivial trivial trivial
  refine walk_then hp hw hwf (by simp [AllOf, Stop.RetOk, env]) hpc hm
    ⟨fun st' h ↦ .done _ (hR _ h.2.2.1 (fun e ↦ h.1.regs _ _ e) fun q hq ↦ h.1.get?_mem0_ro hwf ?_), trivial⟩
  rintro ⟨w, hwm, b, sz, hb, h1, h2⟩
  rw [hmem, List.mem_singleton] at hwm
  subst hwm
  simp only [env, Env.ofMachine, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb
  obtain ⟨rfl, -⟩ := hb
  unfold NoWrap at hnw
  exact hq ((ProverX64V3Clmul.Runtime.inRange_iff hnw).2 ⟨by omega, by omega⟩)

end

end ProverX64V3Clmul.Mle
