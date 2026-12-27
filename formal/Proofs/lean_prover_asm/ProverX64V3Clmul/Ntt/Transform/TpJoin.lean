module

public import ProverX64V3Clmul.Ntt.Transform.PoTile
public import ProverX64V3Clmul.Ntt.Transform.PoJoin
public import Elf.X64.Sym.WalkCmd
public meta import ProverX64V3Clmul.Ntt.Transform.Cuts
public meta import ProverX64V3Clmul.Ntt.Transform.PoJoin
public meta import Elf.X64.Sym.WalkCmd
public meta import Bridge.ProverX64V3Clmul.Code.Ntt.AdditiveNttF64Transform
import ProverAsm.Heavy

/-!
# `transform`'s transpose, the pool's path: the release of the pool's locks (366 to 425)

`tile_join`: from the end of the wait (366), the pool's words as `WaitEnd` says, to directive 425. The pool is in RBX,
and the dispatch lock's address at `96(%rsp)`, where the site saved it. At 425 RBX is `IN_TASK`'s address again (from
`(%rsp)`), R12 is `start` (from `128(%rsp)`) and RBP is kept. In memory only the two locks and the payload's word are
written (`Released`).
-/

namespace ProverX64V3Clmul.Ntt.Transform

open NativeRustcX64 NativeRustcX64.Sym
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64

set_option Elab.async false

@[expose] public section

/-- The walk's cuts: the end of the release, the payload's path (413) and the other slow paths. -/
def tjCuts : List Nat := [413, 425, 1731, 1738, 1744, 1754, 1764, 1866, 1872]

/-- The registers at 425, over the state at 366. -/
def tjRegs : List (Reg64 × Sym) := [(.rbx, .load 0 8 8), (.r12, .load 0 136 8), (.rbp, .reg .rbp)]

sym_walk wJoinT := run AdditiveNttF64Transform.code jt tjCuts 366 (joinS .rbx (.load 0 104 8))

end

public section

/-- **The release of the pool's locks after the transpose**, `B` the frame's base, `it` and `s` the words of the frame
at `(%rsp)` and `128(%rsp)`. -/
theorem tile_join [Host] {k : Nat} (hk : NativeRustcX64.Placed AdditiveNttF64Transform.code k) {st : MachineState}
    {B p it s : BitVec 64} (hwf : (poEnv B p st.data).WFRo) (hpc : st.pc = Host.addrOf (k + 366))
    (hsp : rspOf st.data = B + 8#64) (hbx : reg st.data .rbx = p)
    (hlk : WordAt st.data.dmem (B + BitVec.ofNat 64 104) 8 (p + BitVec.ofNat 64 poolDispatchLock).toNat)
    (hit : WordAt st.data.dmem (B + BitVec.ofNat 64 8) 8 it.toNat)
    (hs : WordAt st.data.dmem (B + BitVec.ofNat 64 136) 8 s.toNat) (h : WaitEnd p st.data.dmem) :
    Eventually (step1 Host.exe) (fun st' => st'.pc = Host.addrOf (k + 425) ∧ rspOf st'.data = B + 8#64 ∧
      st'.data.df = st.data.df ∧ reg st'.data .rbx = it ∧ reg st'.data .r12 = s ∧
      reg st'.data .rbp = reg st.data .rbp ∧ Released p st.data.dmem st'.data.dmem) st := by
  have load : ∀ {o : Nat} {v : BitVec 64}, WordAt st.data.dmem (B + BitVec.ofNat 64 o) 8 v.toNat →
      (poEnv B p st.data).load 0 o 8 = v := fun {o v} hw => by
    rw [ProverX64V3Clmul.Trace.eval_load (env := poEnv B p st.data) (r := 0) (off := o) (v := v.toNat) hw,
      ProverX64V3Clmul.Trace.ofNat_toNat']
  refine (join_run (rv := tjRegs) (stop := 425) hk wJoinT (by decide +kernel) hwf hpc hsp hbx (load hlk) h).mono
    fun st' ⟨h1, h2, h3, h4, h5⟩ => ?_
  have h4 : ∀ y ∈ [(Reg64.rbx, Sym.load 0 8 8), (.r12, .load 0 136 8), (.rbp, .reg .rbp)],
      reg st'.data y.1 = y.2.eval (poEnv B p st.data) := h4
  exact ⟨h1, h2, h3, (h4 _ List.mem_cons_self).trans (load hit),
    (h4 _ (List.mem_cons_of_mem _ List.mem_cons_self)).trans (load hs),
    h4 _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)), h5⟩

end

#guard_axioms tile_join

end ProverX64V3Clmul.Ntt.Transform
