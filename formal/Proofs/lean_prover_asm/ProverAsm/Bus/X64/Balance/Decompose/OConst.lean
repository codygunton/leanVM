module

public import ProverAsm.Bus.X64.Balance.Decompose.Nib
public import ProverAsm.Contract.Bus.Callees
import ProverAsm.Bus.X64.Balance.LayoutsPre

/-!
# `decompose_prove`'s owned blocks: the constants their callees read

`eq_eval` and `accumulate_form` read constants, and `accumulate_form` its jump table. All are as at the entry at each cut (`ro_kept`, `table_kept`): off the stack, none of the runtime's, and apart from what
the function writes. `JumpOk`: the jump table at the entry, as `BalancePre` has it.
-/

namespace ProverAsm.Bus.X64.Balance.Decompose

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Bus ProverAsm.Contract.Bus.Balance ProverAsm.Bus.X64 ProverAsm.Bus.X64.Balance
open ProverAsm.Contract.Bus (jumpTableRegion accumulateFormJT accumulateFormArms)
open ProverAsm.Runtime.Fragment (not_apart)

@[expose] public section

/-- **`accumulate_form`'s jump table at the entry**: in place, off the stack, none of the runtime's, off the GOT slots and apart from what the function writes. -/
structure JumpOk [Kraken.Labels] (S : Nat) (σ0 : RtState) (a : BalanceArgs) (m0 : MachineData) : Prop where
  at0 : ProverX64V3Clmul.Shim.RelJtAt m0.dmem accumulateFormJT accumulateFormArms
  stk : OffStack m0 S (addrOf accumulateFormJT) (4 * accumulateFormArms.length)
  own : ∀ i < 4 * accumulateFormArms.length, ¬σ0.own (off (addrOf accumulateFormJT) i)
  got : GotApart (addrOf accumulateFormJT) (4 * accumulateFormArms.length)
  apart : ∀ x ∈ preRs m0 a, Apart (addrOf accumulateFormJT) (4 * accumulateFormArms.length) x.1 x.2

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ0 : RtState} {a : BalanceArgs} {m0 : MachineData} {c : Cut2} {H : (Nat → BitVec 64) → BitVec 64 → Prop} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
  {st : MachineState} {rel : Option (BitVec 64 → Prop)}

/-- **A read-only range is as at the entry**, at a cut whose dirty ranges lie in the frame, the result or a born region. -/
theorem ro_kept (h : BalanceInputs rt S σ0 a m0) (hS : fsz ≤ S) (hA : At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) c P g st rel) {rest : List (Nat × Nat)} (hrs : c.rs = rsF ++ rest) (hl : c.labels = labsF)
    (hd : ∀ q ∈ c.dirty, (q.1 = 0 ∧ q.2.2 ≤ fsz + 72) ∨ (q.1 = 1 ∧ q.2.2 ≤ 120) ∨ (q.1 ∈ c.born ∧ ∃ j n, c.rs[q.1]? = some (j, n) ∧ q.2.2 ≤ n)) {b : BitVec 64} {n : Nat}
    (hoff : OffStack m0 S b n) (hown : ∀ i < n, ¬σ0.own (off b i)) (hap : ∀ x ∈ preRs m0 a, Apart b n x.1 x.2) (hmap : Mapped m0.dmem b n) :
    ∀ i < n, st.data.dmem.get? (b + BitVec.ofNat 64 i) = m0.dmem.get? (b + BitVec.ofNat 64 i) := fun i hi => by
  have hnw : ∀ x ∈ preRs m0 a, NoWrap x.1 x.2 := fun x hx => (h.regionsRo.1.1 x (List.mem_append_left _ hx)).1.1
  have hno : ∀ x ∈ preRs m0 a, ¬InRange x.1 x.2 (b + BitVec.ofNat 64 i) := fun x hx hr => not_apart hoff.1 (hnw x hx) (inRange_off hi) hr (hap x hx)
  have hret := offStack_not_ret h.toBalanceEntry hoff hi
  refine byte_kept h.toBalanceEntry hS hA hrs hl hd (fun ⟨r, hr, hq⟩ => hno r ?_ hq) (hown i hi) hret
    (not_out_of (hown i hi) (fun ⟨r, hr, hq⟩ => hno r (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hr)) hq) hret (hmap i hi)) (hmap i hi)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · exact List.mem_cons_self
  · exact List.mem_cons_of_mem _ List.mem_cons_self

/-- **A constant is in place**, at such a cut: its bytes, aligned. -/
theorem table_kept (h : BalanceInputs rt S σ0 a m0) (hS : fsz ≤ S) (hA : At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) c P g st rel) {rest : List (Nat × Nat)} (hrs : c.rs = rsF ++ rest) (hl : c.labels = labsF)
    (hd : ∀ q ∈ c.dirty, (q.1 = 0 ∧ q.2.2 ≤ fsz + 72) ∨ (q.1 = 1 ∧ q.2.2 ≤ 120) ∨ (q.1 ∈ c.born ∧ ∃ j n, c.rs[q.1]? = some (j, n) ∧ q.2.2 ≤ n)) {t : Label × List UInt8} (ht : t ∈ balanceRodata) :
    TableDataAt st.data.dmem t ∧ NoWrap (addrOf t.1) t.2.length := by
  obtain ⟨⟨hby, hal⟩, hmap, hnw, -⟩ := h.tables t ht
  have hy := table_mem ht
  obtain ⟨hoff, hown, -⟩ := h.regionsRo.entry (List.mem_append_right _ hy)
  have hk := ro_kept h hS hA hrs hl hd hoff hown (fun x hx => Or.comm.mp (tables_apart h (List.mem_append_left _ hx) hy)) hmap
  exact ⟨⟨fun i hi => (hk i hi).trans (hby i hi), hal⟩, hnw⟩

end

end

end ProverAsm.Bus.X64.Balance.Decompose
