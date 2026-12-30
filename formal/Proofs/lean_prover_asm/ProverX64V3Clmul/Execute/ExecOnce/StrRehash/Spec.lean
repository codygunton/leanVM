module

public import ProverX64V3Clmul.Execute.ExecOnce.StrRehash.Entry
public import ProverX64V3Clmul.Execute.ExecOnce.StrRehash.Probe
public import ProverX64V3Clmul.Execute.ExecOnce.StrRehash.Move
public import ProverX64V3Clmul.Execute.ExecOnce.StrRehash.End
import ProverAsm.Heavy

/-!
# The names' `reserve_rehash` in a claim, x86v3clmul

`goRehash`: the walk from its entry (`Ent`). `strRehashFn`: the contract `StrRehashFn`, with `rt.budget + 192` bytes of stack. `loop`: every full bucket of the old table is moved.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce.StrRehash

open NativeRustcX64 NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Runtime.HashTable ProverAsm.Runtime.Topo.HashSet
open NativeRustcX64.Sym hiding toNat_sub_of_le
open ProverAsm.Runtime.Topo.HashSet.Rehash (Pow add_sub_ofNat Fulls Specials GrpAt msk msk_specials nlo_fulls full_le al16_ok al0 and_eval and_ofNat)
open ProverAsm.Runtime.Topo (eq64)
open ProverAsm.Runtime.Hrk (word_written load_word inRange_at apart_of_off inRange_off)
open ProverX64V3Clmul.Execute.CapFn (add64 sub64 ofNat_self eq_ofNat toNat_lt64)
open ProverX64V3Clmul.Execute.ExecOnce.PlanJob
open ProverX64V3Clmul.Execute.ExecuteFoldClosure0

public section

variable [Host] {rt : Runtime} {S j k' k'' : Nat} {tb : BitVec 64} {N R W : BitVec 64 → Prop} {ctrl nb : BitVec 64} {t : Tab}
  {mp : String → Option Nat} {m0 : MachineData} {b : Nat} {stop : MachineState → Prop}

/-- **The loop**, from its head: every full bucket left is moved, then the end. -/
theorem loop (hp : NativeRustcX64.Placed code k') (he : Ent S N ctrl t mp R W m0) (hS : 128 ≤ S)
    (hn : New S R W ctrl t m0 nb b)
    (fin : ∀ st u, Done S N R W ctrl t mp m0 nb b u st.data → st.pc = Host.addrOf (k' + 177) →
      Go rt S tb N R W mp m0 stop j (tabBlk nb b :: oldBlk ctrl t) st) : ∀ (f : Nat) {G n c : Nat} {u : Tab} {mu : String → Option Nat}
    {st : MachineState}, Lp S N R W ctrl t mp m0 nb b G n u mu st.data → (next t n).length ≤ f → 16 * G + c = n → c ≤ 16 →
    Fulls (fun j ↦ t.ctrl (16 * G + j)) c (reg st.data .rbp) → st.pc = Host.addrOf (k' + 53) →
    Go rt S tb N R W mp m0 stop j (tabBlk nb b :: oldBlk ctrl t) st
  | 0, _, _, _, _, _, _, h, hf, _, _, _, _ => absurd (List.length_eq_zero_iff.mp (Nat.le_zero.mp hf)) h.left
  | f + 1, _, _, _, _, _, _, h, hf, hc, hc16, hx, hpc =>
    at53 hp he hS hn h hc hc16 hx hpc fun _ _ _ h1 hcx h15 hlt hpc1 ↦
    at70 hp he hS hn h1 hcx h15 hpc1 fun _ h2 hh2 hpc2 ↦
    at117 hp he hS hn h2 hh2 hpc2 fun _ _ h3 hpc3 ↦
    at133 hp he hS hn h3 hpc3 (fun _ _ _ _ h4 hc4 h16 hx4 hpc4 ↦ loop hp he hS hn fin f h4 (by omega) hc4 h16 hx4 hpc4) fin

/-- **The whole walk**, with two segment ends, the calls of `malloc` and of `free`. -/
theorem goRehash (hp : NativeRustcX64.Placed code k') (hpc' : NativeRustcX64.Placed ProverX64V3Clmul.Std.AllocGlobal.code k'')
    (hS : rt.budget + 192 ≤ S) (hstop : ∀ st, Runtime.AllocAbort st → stop st) (he : Ent S N ctrl t mp R W m0) :
    Go rt S tb N R W mp m0 stop 2 (oldBlk ctrl t) ⟨m0, Kraken.label! strRehashLabel⟩ := by
  have hS' : 128 ≤ S := by omega
  refine at0 (j := 1) hp hpc' hstop he (by omega) fun st1 nb b hn h1 hpc1 ↦ at34 hp he hS' hn h1 hpc1 (fun st2 h2 h0 hpc2 ↦ ?_)
    fun st2 h2 h0 hpc2 ↦ ?_
  · exact at45 hp he hS' hn h2 h0 hpc2 fun st3 h3 hx3 hpc3 ↦ loop hp he hS' hn
      (fun st4 u h4 hpc4 ↦ end_free hp he (by omega) hn h4 hpc4 h0) (next t 0).length h3 (Nat.le_refl _) rfl (Nat.zero_le _) hx3 hpc3
  · have hfill := Fill.start he.rep hn.pow.succ (by obtain ⟨x, hx, hx0⟩ := hn.pow.four; omega)
    have hnil : next t 0 = [] := List.length_eq_zero_iff.mp ((Nat.zero_add _).symm.trans (hfill.count.trans ((items_zero he).mpr h0)))
    rw [hnil] at hfill
    exact end_ret hp he hS' hn (hfill.fin h2.mid h2.rdi h2.rsi h2.rax h2.r15) hpc2 h0

/-- **The names' `reserve_rehash` in a claim.** Its only stop is a failed allocation. -/
theorem strRehashFn (hp : NativeRustcX64.Placed code k') (hpc' : NativeRustcX64.Placed ProverX64V3Clmul.Std.AllocGlobal.code k'')
    (hS : rt.budget + 192 ≤ S) (hstop : ∀ st, Runtime.AllocAbort st → stop st) : StrRehashFn rt S tb stop := by
  intro N ctrl t mp R W cs m0 he
  obtain rfl := he.block
  exact AllocGo.mono (fun _ _ h ↦ h) (fun _ _ h ↦ ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩) _ _ _ (goRehash hp hpc' hS hstop (.of he))

#guard_axioms strRehashFn

end

end ProverX64V3Clmul.Execute.ExecOnce.StrRehash
