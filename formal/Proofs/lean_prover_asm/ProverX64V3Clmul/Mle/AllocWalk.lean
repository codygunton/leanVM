module

public import ProverAsm.Runtime.X64.AllocStop
public import Elf.X64.Sym.WalkCmd
public import ProverX64V3Clmul.Pool.GPowers.Exec

/-!
# A walk that ends at the stop of a failed allocation

`alloc_of_walk`: a block of the code calls `raw_vec::handle_error`, with a layout's alignment in RDI, from a state whose
8 bytes below RSP are data memory. The run is then at the stop of a failed allocation (`AllocStop`). The block sets RDI
itself or takes it from a register (`RdiIs`).
-/

namespace ProverX64V3Clmul.Mle

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime

@[expose] public section

/-- A walk's end `S'` has `v` in RDI: a literal, or the value of a register `r` at the walk's start `m`. -/
def RdiIs (S' : SState) (m : MachineData) (v : Nat) : Prop :=
  S'.reg .rdi = some (.lit v) ∨ ∃ r, S'.reg .rdi = some (.reg r) ∧ reg m r = BitVec.ofNat 64 v

/-- **A walk to a call of `handle_error`** with `v ≠ 0` in RDI ends at the stop of a failed allocation. -/
theorem alloc_of_walk [Host] {code : List Directive} {k : Nat} (hp : Placed code k)
    {i j : Nat} {l : Label} {S' : SState}
    (hw : run code (jumpTable code) [] i (init [8] [(.rsp, .ptr 0 8)]) = some [⟨[], S', .call l j⟩])
    (hl : l = rawVecHandleErrorLabel) {st : MachineState} (v : Nat) (hdi : RdiIs S' st.data v)
    (hv : BitVec.ofNat 64 v ≠ 0)
    (hpc : st.pc = Host.addrOf (k + i)) (hmap : Mapped st.data.dmem (reg st.data .rsp - 8#64) 8)
    (hnw : NoWrap (reg st.data .rsp - 8#64) 8) {R : MachineState → Prop} (hR : ∀ st, AllocStop st → R st) :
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
    ⟨fun st' h ↦ .done _ (hR _ (.inr ⟨by rw [← hl]; exact h.2.2.1, ?_⟩)), trivial⟩
  rcases hdi with e | ⟨r, e, h1⟩
  · rw [show reg st'.data .rdi = BitVec.ofNat 64 v from h.1.regs _ _ e]
    exact hv
  · rw [show reg st'.data .rdi = BitVec.ofNat 64 v from (h.1.regs _ _ e).trans h1]
    exact hv

end

end ProverX64V3Clmul.Mle
