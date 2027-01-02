module

public import ProverX64V3Clmul.KeccakGkr.Skip.Entry
public meta import Elf.X64.Sym.Walk
public meta import Bridge.ProverX64V3Clmul.Code.KeccakGkr.SkipClmulSkipBlockClosure1

/-!
# Closure1's return (x86-64)

`b135` (`.LBB236_157`): RSP back to the pushes (`RBP - 40`), the six pops, `vzeroupper`, `ret`.

- `x135`: the block run by the symbolic executor, region 0 the pushes' `48` bytes below the entry's
  RSP and the return address, RBP at its offset `40`.
- `epilogue_run`: from `b135`, RBP the pushed RBP's address and the pushes in place (`Saves`), the
  return to the entry's return address with the callee-saved registers back, memory unchanged.
-/

namespace ProverX64V3Clmul.KeccakGkr.Skip

open NativeRustcX64 NativeRustcX64.Sym ProverX64V3Clmul.KeccakGkr.SkipClmulSkipBlockClosure1
open ProverX64V3Clmul.Calib (frameEnv frame_rsp frame_noWrap load_ret)
open ProverX64V3Clmul.Pool.GPowers (ofNat_wordOf)
open ProverAsm.Runtime (WordAt)

@[expose] public section

/-- At `b135`: region 0 the pushes and the return address, RBP at its offset `40`. -/
def retS : SState := init [56] [(.rbp, .ptr 0 40)]

end

set_option Elab.async false

sym_part x135 := exec b135 retS

public section

theorem x135_out : x135.exit = .ret (.load 0 48 8) ∧ x135.out.reg .rbx = some (.load 0 0 8) ∧
    x135.out.reg .r12 = some (.load 0 8 8) ∧ x135.out.reg .r13 = some (.load 0 16 8) ∧
    x135.out.reg .r14 = some (.load 0 24 8) ∧ x135.out.reg .r15 = some (.load 0 32 8) ∧
    x135.out.reg .rbp = some (.load 0 40 8) ∧ x135.out.reg .rsp = some (.ptr 0 56) ∧
    x135.out.mem = [] := by
  decide +kernel

variable [Host] {C : Conf} {k : Nat}

/-- **Closure1's return** (`b135`), from its entry `m0`: RBP the pushed RBP's address, the pushes
(`Saves`) and the return address in place; to the return address, RSP `8` above the entry's, the
callee-saved registers the entry's, memory and the direction flag unchanged. -/
theorem epilogue_run (hp : Placed code k) {m0 : MachineData} (hst : StackOk m0 48)
    {st : MachineState} (hpc : st.pc = Host.addrOf (k + b135Offset))
    (hrbp : reg st.data .rbp = rspOf m0 - 8#64) (hsv : Saves m0 st.data.dmem)
    (hmap : Mapped st.data.dmem (rspOf m0 - 48#64) 56)
    (hret : ∀ j < 8, st.data.dmem.get? (rspOf m0 + BitVec.ofNat 64 j) =
      m0.dmem.get? (rspOf m0 + BitVec.ofNat 64 j)) (hCp : ∀ p, InRange (rspOf m0 - 48#64) 56 p → C.Rd p ∧ C.Wr p) :
    Eventually C.tr (fun st' ↦ st'.pc = retOf m0 ∧ rspOf st'.data = rspOf m0 + 8#64 ∧
      st'.data.dmem = st.data.dmem ∧
      (∀ r, calleeSaved r = true → reg st'.data r = reg m0 r) ∧ st'.data.df = st.data.df) st := by
  let env := frameEnv m0 st.data 48 []
  have hwf : env.WF := Env.wf_of ⟨⟨hmap, frame_noWrap hst⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hm : Match env retS st.data := by
    refine match_ofMachine ⟨rfl, trivial⟩ ⟨?_, trivial⟩ trivial trivial trivial
    show reg st.data .rbp = stackBelow m0 48 + BitVec.ofInt 64 40
    rw [hrbp, show BitVec.ofInt 64 40 = 40#64 from rfl, stackBelow]
    bv_omega
  refine exec_atCF (b135_in_code.trans hp.1 (by decide)) x135.run hwf
    (fun _ h ↦ by rw [x135_out.1] at h; cases h) (envIn_regs ⟨⟨wr_all (fun p h ↦ (hCp p h).1) (Nat.le_refl _) (by decide), .inr (wr_all (fun p h ↦ (hCp p h).2) (Nat.le_refl _) (by decide))⟩, trivial⟩) hpc hm fun st' hm' hp' ↦ .done _ ?_
  obtain ⟨hx, hrbx, hr12, hr13, hr14, hr15, hrbp', hrsp', hmem⟩ := x135_out
  rw [hx] at hp'
  have hload : ∀ (o : Nat) (a : BitVec 64) (r : Reg64), o ≤ 48 →
      a = rspOf m0 - BitVec.ofNat 64 (48 - o) →
      WordAt st.data.dmem a 8 (reg m0 r).toNat → (Sym.load 0 o 8).eval env = reg m0 r := by
    intro o a r ho ha h
    simp only [Sym.eval]
    rw [ProverX64V3Clmul.Pool.load_eq_wordOf]
    refine ofNat_wordOf ?_
    have hb : env.base 0 + BitVec.ofNat 64 o = a := by
      rw [ha]
      show stackBelow m0 48 + BitVec.ofNat 64 o = _
      have := hst.1
      rw [stackBelow]
      bv_omega
    rw [hb]
    exact h
  refine ⟨?_, ?_, hm'.dmem_eq hwf hmem, fun r hr ↦ ?_, hm'.df⟩
  · simp only [PcOk, Sym.eval] at hp'
    rw [hp']
    exact load_ret hst hret
  · show reg st'.data .rsp = _
    exact (hm'.regs .rsp _ hrsp').trans (frame_rsp (m := st.data) 48 8)
  · cases r <;> simp only [calleeSaved, Bool.false_eq_true] at hr
    · exact (hm'.regs _ _ hrbx).trans (hload 0 _ _ (by decide) rfl hsv.rbx)
    · exact (hm'.regs _ _ hrbp').trans (hload 40 _ _ (by decide) rfl hsv.rbp)
    · exact (hm'.regs _ _ hr12).trans (hload 8 _ _ (by decide) rfl hsv.r12)
    · exact (hm'.regs _ _ hr13).trans (hload 16 _ _ (by decide) rfl hsv.r13)
    · exact (hm'.regs _ _ hr14).trans (hload 24 _ _ (by decide) rfl hsv.r14)
    · exact (hm'.regs _ _ hr15).trans (hload 32 _ _ (by decide) rfl hsv.r15)

end

end ProverX64V3Clmul.KeccakGkr.Skip
