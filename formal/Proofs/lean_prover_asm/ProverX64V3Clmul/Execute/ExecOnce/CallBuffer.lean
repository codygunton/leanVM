module

public import ProverX64V3Clmul.Execute.ExecOnce.FaultProve
import all ProverAsm.Contract.Prove.HoldEntry
import all ProverX64V3Clmul.Shim.Cuts
meta import ProverX64V3Clmul.Shim.Main
meta import Elf.X64.Sym.Cfg.EdgeFast
meta import ProverX64V3Clmul.Shim.Cuts
import ProverX64V3Clmul.Shim.ProgramApart
import ProverAsm.Heavy

/-!
# The output's buffer at the call of `cpu::prove` (x86-64)

**`CallKnown.buffer`**: a byte of the caller's output buffer is none of the runtime's, not in the call's stack or objects, not in the memory that the calls share, and a live block that has it has no byte of that memory.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM LeanVM.Prover
open ProverAsm.Runtime ProverAsm.Model.End ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage
open ProverX64V3Clmul.Shim

variable [Host] {b : ProverX64V3Clmul.Shim.Ctx} {x : ProverAsm.Statement.Input} {R M : BitVec 64 → Prop} {tb : BitVec 64} {off : Nat} {t : Option ProverX64V3Clmul.Hints.GPowHdr} {σ : RtState}
  {program : ProverAsm.Model.Shim.Program} {bl : List HeapBlock} {st : MachineState} {PR : ProgramRepr} {q : BitVec 64}

/-- **Where the arguments of `cpu::prove`'s call are**, in Prove's frame. -/
theorem callFrame_slots (h : CallFrame PR b x σ program bl st) :
    rspOf st.data = b.base ∧ reg st.data .rdi = b.base + BitVec.ofNat 64 48 ∧ reg st.data .rsi = b.base + BitVec.ofNat 64 424 ∧ reg st.data .r8 = b.base + BitVec.ofNat 64 376 := by
  obtain ⟨r, g, s, -, -, -, hA, -, -, -, -, hm, -⟩ := h
  have hA0 : callProve.rs[0]? = some (17, ProverX64V3Clmul.Shim.frameSize + 8) := rfl
  refine ⟨?_, leaf_ptr0 hA0 hA.fixed hm (by heavy_decide), leaf_ptr0 hA0 hA.fixed hm (by heavy_decide), leaf_ptr0 hA0 hA.fixed hm (by heavy_decide)⟩
  rw [show b.base = b.base + BitVec.ofNat 64 0 by simp]
  exact leaf_ptr0 hA0 hA.fixed hm (by heavy_decide)

/-- **The output's buffer at the call of `cpu::prove`.** -/
public theorem CallKnown.buffer (h : CallKnown b tb off x R M t σ program bl st) (hq : InRange b.buf b.cap q) :
    ¬ σ.own q ∧ ¬ callMine b.S st.data q ∧ ¬ callMem tb M t st.data.dmem q ∧ ∀ c ∈ σ.live, InRange c.1 c.2 q → ¬ Meets (callMem tb M t st.data.dmem) c := by
  obtain ⟨-, -, -, -, σ', m1, m, L, d, Z, hM, hup, hnew, -, hfr⟩ := h
  have hslot := callFrame_slots hfr
  obtain ⟨_, _, _, -, -, -, -, -, -, -, -, -, -, hnow, -⟩ := hfr
  have hcap : b.cap ≠ 0 := fun h0 ↦ by rw [h0] at hq; exact Nat.not_lt_zero _ hq
  have hobj : (b.buf, b.cap) ∈ (b.restart d (σ'.without L)).objs := by simp [Ctx.objs, Ctx.restart]
  obtain ⟨i, hi, rfl⟩ := range_offset hq
  have hown : ¬ (σ'.without L).own (b.buf + BitVec.ofNat 64 i) := Z.base.notOwn _ hobj i hi
  have hmap : (d.get? (b.buf + BitVec.ofNat 64 i)).isSome := (Z.base.output.2.2.2.2 hcap).2.2.1 i (by rw [Nat.one_mul]; exact hi)
  have hfresh : ¬ (b.restart d (σ'.without L)).Fresh (b.buf + BitVec.ofNat 64 i) := fun hx ↦ hx.elim hown fun hx ↦ isNone_not_some hx hmap
  have hcall : ∀ p, HeldMem (σ'.without L) (sharedMem tb (withTables M d) t) p → p ≠ b.buf + BitVec.ofNat 64 i := fun p hp e ↦
    Z.apart p hp (.inr (.inr (.inl (by rw [e, Nat.one_mul]; exact hq))))
  have eH : callMem tb M t st.data.dmem = sharedMem tb (withTables M d) t := by unfold callMem; rw [hM]
  rw [eH]
  refine ⟨fun hx ↦ hfresh (hnow.2.2.2 _ hx), fun hx ↦ ?_, fun hx ↦ hcall _ (.inl hx) rfl, fun c hc hin hm ↦ hcall _ (.inr ⟨c, hup c hc hm, hm, hin⟩) rfl⟩
  obtain ⟨e1, e2, e3, e4⟩ := hslot
  refine Ctx.OffStack.call (c := b.restart d (σ'.without L)) (σ := { σ with live := [(b.buf + BitVec.ofNat 64 i, 1)] }) Z.base (fun c hc p hp hx ↦ ?_) (m := st.data) e1 e2 e3 e4 hx _ (List.mem_singleton_self _) (by simp [InRange])
  obtain rfl := List.mem_singleton.1 hc
  obtain rfl : p = b.buf + BitVec.ofNat 64 i := by
    have h1 : (p - (b.buf + BitVec.ofNat 64 i)).toNat < 1 := hp
    bv_omega
  exact Fragment.not_apart (Z.base.noWrap _ List.mem_cons_self) (Z.base.noWrap _ hobj) hx hq ((List.pairwise_cons.1 Z.base.apart).1 _ (by simp [Ctx.restart, Nat.pos_of_ne_zero hcap]))

end ProverX64V3Clmul.Execute.ExecOnce
