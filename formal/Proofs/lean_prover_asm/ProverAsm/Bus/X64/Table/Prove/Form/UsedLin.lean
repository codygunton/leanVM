module

public import ProverAsm.Bus.X64.Table.Prove.Form.Copy
public import ProverAsm.Bus.X64.Table.Prove.Form.CopyWalks
import all ProverAsm.Bus.X64.Table.Prove.Form.CopyWalks
import ProverAsm.Bus.X64.Kit
import ProverAsm.Bus.X64.BodyKit.Ev
import ProverAsm.Runtime.X64.Reach
import ProverAsm.Heavy

/-!
# The columns that a form uses: those of its linear part (277 to 756)

`used_lin`: from `GroupsDone` to `LinUsed`, where a buffer has the columns of the linear part. Without a term there is no buffer. The copy is 16, then 4, then 1 at a time (654, 701, 726), then 4 at a time by scalar moves (743).
-/

namespace ProverAsm.Bus.X64.Table.Prove.Form

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64
open ProverAsm.Statement.TranscriptTier (VecHdr)
open ProverAsm.Contract.Prove.Cut ProverAsm.Bus.X64.BodyKit ProverAsm.Model.Table
open ProverAsm.Contract.Bus.Rows (tableCode)
open ProverAsm.Mle (F192.ofE)
open ProverAsm.Statement.RawVec (coreReserveSym eventGrowOneSym)
open ProverX64V3Clmul.Runtime (AllocAbort GrowOneAbortFor GrowFits)
open LeanVM.Parameters

set_option Elab.async false
set_option linter.unusedSectionVars false


@[expose] public section

/-- **The linear part's columns are in the buffer `u`** (756). -/
structure LinUsed [Host] (X : Ctx) (u : VecHdr) (σ' : RtState) (v e gv : VecHdr) (rv : List VecHdr) (gs : List (Nat × Lin)) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (X.k + 756)
  parts : Parts X (u.block 8) σ' v e gv rv gs st
  buf : Buf st.data.dmem u 1 oneR ((linOf X.t.coeffs).map (·.1))
  cap : u.cap = BitVec.ofNat 64 (linOf X.t.coeffs).length
  rax : reg st.data .rax = u.ptr
  r14 : reg st.data .r14 = BitVec.ofNat 64 (linOf X.t.coeffs).length
  r13 : reg st.data .r13 = gv.ptr
  r12 : reg st.data .r12 = BitVec.ofNat 64 gs.length

end

/-- **`i` columns are copied**, the machine at directive `j`, with `E` of the other registers. -/
structure CopA [Host] (X : Ctx) (j i : Nat) (E : MachineData → Prop) (u : VecHdr) (σ' : RtState) (v e gv : VecHdr) (rv : List VecHdr) (gs : List (Nat × Lin)) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (X.k + j)
  copy : Copying X i u v [] (linOf X.t.coeffs) σ' v e gv rv gs st
  cap : u.cap = BitVec.ofNat 64 (linOf X.t.coeffs).length
  rax : reg st.data .rax = u.ptr
  r14 : reg st.data .r14 = BitVec.ofNat 64 (linOf X.t.coeffs).length
  r13 : reg st.data .r13 = gv.ptr
  r12 : reg st.data .r12 = BitVec.ofNat 64 gs.length
  ext : E st.data

section
variable (v : VecHdr) (n i : Nat) (m : MachineData)

/-- The registers of the loop of 16. -/
def E16 : Prop := reg m .rdi = BitVec.ofNat 64 i ∧ reg m .rcx = BitVec.ofNat 64 (n - tl 16 n) ∧ reg m .rdx = BitVec.ofNat 64 (tl 16 n) ∧ reg m .rsi = off v.ptr (32 * i + 384) ∧ i + 16 ≤ n - tl 16 n ∧ i % 16 = 0
/-- Of the start of the loop of 4. -/
def E4s : Prop := reg m .rcx = BitVec.ofNat 64 i ∧ i + 4 < n ∧ i % 4 = 0
/-- Of the loop of 4. -/
def E4 : Prop := reg m .rdx = BitVec.ofNat 64 i ∧ reg m .rcx = BitVec.ofNat 64 (n - tl 4 n) ∧ reg m .rsi = off v.ptr (32 * i) ∧ i + 4 ≤ n - tl 4 n ∧ i % 4 = 0
/-- Of the start of the loop of 1. -/
def E1s : Prop := reg m .rcx = BitVec.ofNat 64 i ∧ i < n
/-- Of the loop of 1, which began at `c` columns. -/
def E1 : Prop := ∃ c, reg m .rdx = BitVec.ofNat 64 i ∧ reg m .rcx = BitVec.ofNat 64 c ∧ reg m .r8 = BitVec.ofNat 64 (8 * (i - c)) ∧ reg m .rsi = BitVec.ofNat 64 (8 * ((n - c) % 4)) ∧ reg m .rdi = off v.ptr (32 * c) ∧ c ≤ i ∧ i < c + (n - c) % 4
/-- Of the start of the last loop. -/
def Ezs : Prop := ∃ c, reg m .rdx = BitVec.ofNat 64 i ∧ reg m .rcx = BitVec.ofNat 64 c ∧ i = c + (n - c) % 4 ∧ c < n
/-- Of the last loop. -/
def Ez : Prop := reg m .rdx = BitVec.ofNat 64 i ∧ reg m .rcx = off v.ptr (32 * i + 96) ∧ i + 4 ≤ n ∧ (n - i) % 4 = 0
end

section
variable [Host] {X : Ctx} {σ' : RtState} {st : MachineState} {u v e gv : VecHdr} {rv : List VecHdr} {gs : List (Nat × Lin)} {i Sm Sr : Nat}

variable (G : Good X)
include G

public theorem lin_lt : (linOf X.t.coeffs).length < 2 ^ 52 := (linOf_length X.t.coeffs).trans_lt G.sizes.2.2.1


theorem CopA.to {j j' i' : Nat} {E E' : MachineData → Prop} {st' : MachineState} (C : CopA X j i E u σ' v e gv rv gs st) (hpc : st'.pc = Host.addrOf (X.k + j')) (hc : Copying X i' u v [] (linOf X.t.coeffs) σ' v e gv rv gs st') (h1 : reg st'.data .rax = u.ptr)
    (h2 : reg st'.data .r14 = BitVec.ofNat 64 (linOf X.t.coeffs).length) (h3 : reg st'.data .r13 = gv.ptr) (h4 : reg st'.data .r12 = BitVec.ofNat 64 gs.length) (h5 : E' st'.data) : CopA X j' i' E' u σ' v e gv rv gs st' :=
  ⟨hpc, hc, C.cap, h1, h2, h3, h4, h5⟩

/-- **The last loop** (743): 4 columns by scalar moves. -/
theorem copz_turn (C : CopA X 743 i (Ez v (linOf X.t.coeffs).length i) u σ' v e gv rv gs st) : Eventually (step1 Host.exe) (fun st' ↦ CopA X 743 (i + 4) (Ez v (linOf X.t.coeffs).length (i + 4)) u σ' v e gv rv gs st' ∨ CopA X 756 (linOf X.t.coeffs).length (fun _ ↦ True) u σ' v e gv rv gs st') st := by
  obtain ⟨hdx, hcx, hle, hmod⟩ := C.ext
  have hN := lin_lt G
  refine copy_walk (A := copAzT) (K := 4) (pre := [off v.ptr (32 * i), off u.ptr (8 * (([] : List Nat).length + i)), u.ptr, BitVec.ofNat 64 i, 0, 0, BitVec.ofNat 64 (linOf X.t.coeffs).length, gv.ptr, BitVec.ofNat 64 gs.length, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) G C.copy hle (by decide) rfl wCopAz rfl rfl rfl rfl rfl rfl C.pc rfl
    ⟨C.rax, hdx, C.r14, C.r13, C.r12, hcx.trans (by ev; word), trivial⟩ ⟨by ev; rw [← BitVec.ofNat_mul]; exact off_congr (by simp only [List.length_nil]; omega), trivial⟩ ⟨⟨by decide +kernel, fun st1 hl C1 ↦ ?_⟩, ⟨by decide +kernel, fun st1 hl C1 ↦ ?_⟩, trivial⟩
  all_goals
    obtain ⟨r1, r2, r3, r4, r5, r6, -⟩ := leaf_regs hl (l := [(.rax, .var 21), (.r14, .var 25), (.r13, .var 26), (.r12, .var 27), (.rdx, .bin .add .W64 (.lit 4) (.var 22)), (.rcx, .ptr 1 224)]) (by decide +kernel)
    obtain ⟨c1, -⟩ := hl.2.1
    ev at r1 r2 r3 r4 r5 r6 c1
    rw [← BitVec.ofNat_add, num_eq (by omega) (by omega)] at c1
  · exact .done _ (.inl (C.to G hl.2.2 C1.1 r1 r2 r3 r4 ⟨r5.trans (by word), r6.trans (by word), by omega, by omega⟩))
  · refine .done _ (.inr (C.to G hl.2.2 ?_ r1 r2 r3 r4 trivial))
    rw [c1, Nat.add_comm]; exact C1.1

/-- **The last loop begins** (733), or all is copied. -/
theorem copzs_turn (C : CopA X 733 i (Ezs (linOf X.t.coeffs).length i) u σ' v e gv rv gs st) : Eventually (step1 Host.exe) (fun st' ↦ CopA X 743 i (Ez v (linOf X.t.coeffs).length i) u σ' v e gv rv gs st' ∨ CopA X 756 (linOf X.t.coeffs).length (fun _ ↦ True) u σ' v e gv rv gs st') st := by
  obtain ⟨c, hdx, hcx, hi, hlt⟩ := C.ext
  have hN := lin_lt G
  have B := C.copy.parts.bld
  refine form_walk (A := copAzsT) (vs := [0, 0, u.ptr, BitVec.ofNat 64 i, BitVec.ofNat 64 c, 0, BitVec.ofNat 64 (linOf X.t.coeffs).length, gv.ptr, BitVec.ofNat 64 gs.length, v.ptr]) (rs := []) (bs := []) G (B.kept G) B.body.rbp wCopAzs rfl trivial trivial C.pc rfl ⟨C.rax, hdx, hcx, C.r14, C.r13, C.r12, trivial⟩
    ⟨frame_in G.H rfl (.of C.copy.parts.lin.ptr rfl), trivial⟩ trivial trivial (fun _ h ↦ by cases h) rfl rfl ⟨trivial, trivial, trivial⟩ B.reach
    ⟨⟨8, [], depth X.c.m0, by omega, .inl ⟨by decide +kernel, fun st1 hl hr1 k1 s1 ↦ ?_⟩⟩, ⟨8, [], depth X.c.m0, by omega, .inl ⟨by decide +kernel, fun st1 hl hr1 k1 s1 ↦ ?_⟩⟩, trivial⟩
  all_goals
    obtain ⟨r1, r2, r3, r4, r5, -⟩ := leaf_regs hl (l := [(.rax, .var 21), (.r14, .var 25), (.r13, .var 26), (.r12, .var 27), (.rdx, .var 22)]) (by decide +kernel)
    have C1 := C.copy.quiet G s1 k1 hr1
    obtain ⟨c1, -⟩ := hl.2.1
    ev at r1 r2 r3 r4 r5 c1
    have e : BitVec.ofNat 64 c - BitVec.ofNat 64 (linOf X.t.coeffs).length = BitVec.ofNat 64 (2 ^ 64 - ((linOf X.t.coeffs).length - c)) := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_sub, ofNat_word (by omega), ofNat_word (by omega), ofNat_word (by omega)]
      omega
    rw [show (18446744073709551612#64 : BitVec 64) = BitVec.ofNat 64 18446744073709551612 from rfl, e, ofNat_word (by omega), ofNat_word (by omega), num_eq (by omega) (by omega)] at c1
  · refine .done _ (.inr (C.to G hl.2.2 ?_ r1 r2 r3 r4 trivial))
    rwa [show (linOf X.t.coeffs).length = i by omega]
  · obtain ⟨r6, -⟩ := leaf_regs hl (l := [(.rcx, .bin .add .W64 (.lit 96) (.bin .add .W64 (.var 28) (.bin .shl .W64 (.var 22) (.lit 5))))]) (by decide +kernel)
    ev at r6
    exact .done _ (.inl (C.to G hl.2.2 C1 r1 r2 r3 r4 ⟨r5, r6.trans (by word), by omega, by omega⟩))

/-- **The loop of 1** (726). -/
theorem cop1_turn (C : CopA X 726 i (E1 v (linOf X.t.coeffs).length i) u σ' v e gv rv gs st) : Eventually (step1 Host.exe) (fun st' ↦ CopA X 726 (i + 1) (E1 v (linOf X.t.coeffs).length (i + 1)) u σ' v e gv rv gs st' ∨ CopA X 733 (i + 1) (Ezs (linOf X.t.coeffs).length (i + 1)) u σ' v e gv rv gs st') st := by
  obtain ⟨c, hdx, hcx, h8, hsi, hdi, hci, hlt⟩ := C.ext
  have hN := lin_lt G
  refine copy_walk (A := copA1T) (K := 1) (pre := [off v.ptr (32 * i), off u.ptr (8 * (([] : List Nat).length + i)), u.ptr, BitVec.ofNat 64 i, BitVec.ofNat 64 c, BitVec.ofNat 64 (8 * (i - c)), BitVec.ofNat 64 (linOf X.t.coeffs).length, gv.ptr, BitVec.ofNat 64 gs.length, off v.ptr (32 * c), BitVec.ofNat 64 (8 * (((linOf X.t.coeffs).length - c) % 4)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) G C.copy (by omega) (by decide) rfl wCopA1 rfl rfl rfl rfl rfl rfl C.pc rfl
    ⟨C.rax, hdx, hcx, h8, hsi, C.r14, C.r13, C.r12, hdi, trivial⟩ ⟨by ev; rw [← BitVec.ofNat_mul]; exact off_congr (by simp only [List.length_nil]; omega), by ev; rw [← BitVec.ofNat_mul, off_add]; exact off_congr (by omega), trivial⟩ ⟨⟨by decide +kernel, fun st1 hl C1 ↦ ?_⟩, ⟨by decide +kernel, fun st1 hl C1 ↦ ?_⟩, trivial⟩
  all_goals
    obtain ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, -⟩ := leaf_regs hl (l := [(.rax, .var 21), (.r14, .var 25), (.r13, .var 26), (.r12, .var 27), (.rdx, .bin .add .W64 (.var 22) (.lit 1)), (.rcx, .var 23), (.rdi, .var 28), (.rsi, .var 29), (.r8, .bin .add .W64 (.lit 8) (.var 24))]) (by decide +kernel)
    obtain ⟨c1, -⟩ := hl.2.1
    ev at r1 r2 r3 r4 r5 r6 r7 r8 r9 c1
    rw [← BitVec.ofNat_add, num_eq (by omega) (by omega)] at c1
  · exact .done _ (.inl (C.to G hl.2.2 C1.1 r1 r2 r3 r4 ⟨c, r5.trans (by word), r6, r9.trans (by word), r8, r7, by omega, by omega⟩))
  · exact .done _ (.inr (C.to G hl.2.2 C1.1 r1 r2 r3 r4 ⟨c, r5.trans (by word), r6, by omega, by omega⟩))

/-- **The loop of 1 begins** (713), or is not taken. -/
theorem cop1s_turn (C : CopA X 713 i (E1s (linOf X.t.coeffs).length i) u σ' v e gv rv gs st) : Eventually (step1 Host.exe) (fun st' ↦ CopA X 726 i (E1 v (linOf X.t.coeffs).length i) u σ' v e gv rv gs st' ∨ CopA X 733 i (Ezs (linOf X.t.coeffs).length i) u σ' v e gv rv gs st') st := by
  obtain ⟨hcx, hlt⟩ := C.ext
  have hN := lin_lt G
  have B := C.copy.parts.bld
  refine form_walk (A := copA1sT) (vs := [0, 0, u.ptr, BitVec.ofNat 64 i, 0, 0, BitVec.ofNat 64 (linOf X.t.coeffs).length, gv.ptr, BitVec.ofNat 64 gs.length, v.ptr]) (rs := []) (bs := []) G (B.kept G) B.body.rbp wCopA1s rfl trivial trivial C.pc rfl ⟨C.rax, hcx, C.r14, C.r13, C.r12, trivial⟩
    ⟨frame_in G.H rfl (.of C.copy.parts.lin.ptr rfl), trivial⟩ trivial trivial (fun _ h ↦ by cases h) rfl rfl ⟨trivial, trivial, trivial⟩ B.reach
    ⟨⟨8, [], depth X.c.m0, by omega, .inl ⟨by decide +kernel, fun st1 hl hr1 k1 s1 ↦ ?_⟩⟩, ⟨8, [], depth X.c.m0, by omega, .inl ⟨by decide +kernel, fun st1 hl hr1 k1 s1 ↦ ?_⟩⟩, trivial⟩
  all_goals
    obtain ⟨r1, r2, r3, r4, r5, r6, -⟩ := leaf_regs hl (l := [(.rax, .var 21), (.r14, .var 25), (.r13, .var 26), (.r12, .var 27), (.rdx, .var 22), (.rcx, .var 22)]) (by decide +kernel)
    have C1 := C.copy.quiet G s1 k1 hr1
    obtain ⟨c1, -⟩ := hl.2.1
    have h4 : (Sym.bin .and .W32 (.bin .sub .W32 (.un .trunc .W32 (.var 25)) (.var 22)) (.lit 3)).eval (copA1sT.envAt X.k (gh X.c [0, 0, u.ptr, BitVec.ofNat 64 i, 0, 0, BitVec.ofNat 64 (linOf X.t.coeffs).length, gv.ptr, BitVec.ofNat 64 gs.length, v.ptr]) st.data) = BitVec.ofNat 64 (((linOf X.t.coeffs).length - i) % 4) := left4 (by omega)
    have c1 := (congrArg (fun x ↦ CmpOp.eq.apply .W32 x (BitVec.ofNat 64 0)) h4).symm.trans c1
    rw [eq32 (by omega)] at c1
    ev at r1 r2 r3 r4 r5 r6 c1
  · exact .done _ (.inr (C.to G hl.2.2 C1 r1 r2 r3 r4 ⟨i, r5, r6, by omega, hlt⟩))
  · obtain ⟨r7, r8, r9, -⟩ := leaf_regs hl (l := [(.rdi, .bin .add .W64 (.var 28) (.bin .shl .W64 (.var 22) (.lit 5))), (.r8, .lit 0), (.rsi, .bin .shl .W32 (.bin .and .W32 (.bin .sub .W32 (.un .trunc .W32 (.var 25)) (.var 22)) (.lit 3)) (.lit 3))]) (by decide +kernel)
    have r9 := r9.trans ((congrArg (fun x ↦ BinOp.shl.apply .W32 x (BitVec.ofNat 64 3)) h4).trans (shl8 (by omega)))
    ev at r7 r8
    exact .done _ (.inl (C.to G hl.2.2 C1 r1 r2 r3 r4 ⟨i, r5, r6, r8.trans (by word), r9, r7.trans (by word), le_rfl, by omega⟩))

/-- **The loop of 4** (701). -/
theorem cop4_turn (C : CopA X 701 i (E4 v (linOf X.t.coeffs).length i) u σ' v e gv rv gs st) : Eventually (step1 Host.exe) (fun st' ↦ CopA X 701 (i + 4) (E4 v (linOf X.t.coeffs).length (i + 4)) u σ' v e gv rv gs st' ∨ CopA X 713 (i + 4) (E1s (linOf X.t.coeffs).length (i + 4)) u σ' v e gv rv gs st') st := by
  obtain ⟨hdx, hcx, hsi, hle, hmod⟩ := C.ext
  have hN := lin_lt G
  obtain ⟨t1, t2, t3, t4⟩ := tl_le (k := 4) (n := (linOf X.t.coeffs).length) (by decide) (by omega)
  unfold E4
  generalize tl 4 (linOf X.t.coeffs).length = w at *
  refine copy_walk (A := copA4T) (K := 4) (pre := [off v.ptr (32 * i), off u.ptr (8 * (([] : List Nat).length + i)), u.ptr, BitVec.ofNat 64 i, BitVec.ofNat 64 ((linOf X.t.coeffs).length - w), 0, BitVec.ofNat 64 (linOf X.t.coeffs).length, gv.ptr, BitVec.ofNat 64 gs.length, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) G C.copy (by omega) (by decide) rfl wCopA4 rfl rfl rfl rfl rfl rfl C.pc rfl
    ⟨C.rax, hdx, hcx, C.r14, C.r13, C.r12, hsi.trans (by ev), trivial⟩ ⟨by ev; rw [← BitVec.ofNat_mul]; exact off_congr (by simp only [List.length_nil]; omega), trivial⟩ ⟨⟨by decide +kernel, fun st1 hl C1 ↦ ?_⟩, ⟨by decide +kernel, fun st1 hl C1 ↦ ?_⟩, trivial⟩
  all_goals
    obtain ⟨r1, r2, r3, r4, r5, r6, r7, -⟩ := leaf_regs hl (l := [(.rax, .var 21), (.r14, .var 25), (.r13, .var 26), (.r12, .var 27), (.rdx, .bin .add .W64 (.lit 4) (.var 22)), (.rcx, .var 23), (.rsi, .ptr 1 128)]) (by decide +kernel)
    obtain ⟨c1, -⟩ := hl.2.1
    ev at r1 r2 r3 r4 r5 r6 r7 c1
    rw [← BitVec.ofNat_add, num_eq (by omega) (by omega)] at c1
  · exact .done _ (.inl (C.to G hl.2.2 C1.1 r1 r2 r3 r4 ⟨r5.trans (by word), by assumption, r7.trans (by word), by omega, by omega⟩))
  · exact .done _ (.inr (C.to G hl.2.2 C1.1 r1 r2 r3 r4 ⟨r6.trans (by word), by omega⟩))

/-- **The loop of 4 begins** (689). -/
theorem cop4s_turn (C : CopA X 689 i (E4s (linOf X.t.coeffs).length i) u σ' v e gv rv gs st) : Eventually (step1 Host.exe) (CopA X 701 i (E4 v (linOf X.t.coeffs).length i) u σ' v e gv rv gs) st := by
  obtain ⟨hcx, hlt, hmod⟩ := C.ext
  have hN := lin_lt G
  have B := C.copy.parts.bld
  refine form_walk (A := copA4sT) (vs := [0, 0, u.ptr, BitVec.ofNat 64 i, 0, 0, BitVec.ofNat 64 (linOf X.t.coeffs).length, gv.ptr, BitVec.ofNat 64 gs.length, v.ptr]) (rs := []) (bs := []) G (B.kept G) B.body.rbp wCopA4s rfl trivial trivial C.pc rfl ⟨C.rax, hcx, C.r14, C.r13, C.r12, trivial⟩
    ⟨frame_in G.H rfl (.of C.copy.parts.lin.ptr rfl), trivial⟩ trivial trivial (fun _ h ↦ by cases h) rfl rfl ⟨trivial, trivial⟩ B.reach
    ⟨⟨8, [], depth X.c.m0, by omega, .inl ⟨by decide +kernel, fun st1 hl hr1 k1 s1 ↦ ?_⟩⟩, trivial⟩
  obtain ⟨r1, r2, r3, r4, r5, r7, r6, -⟩ := leaf_regs hl (l := [(.rax, .var 21), (.r14, .var 25), (.r13, .var 26), (.r12, .var 27), (.rdx, .var 22), (.rsi, .bin .add .W64 (.var 28) (.bin .shl .W64 (.var 22) (.lit 5))),
    (.rcx, .bin .sub .W64 (.var 25) (.ite (.cmp .eq .W32 (.bin .and .W32 (.un .trunc .W32 (.var 25)) (.lit 3)) (.lit 0)) (.lit 4) (.bin .and .W32 (.un .trunc .W32 (.var 25)) (.lit 3))))]) (by decide +kernel)
  obtain ⟨t1, t2, t3, t4⟩ := tl_le (k := 4) (n := (linOf X.t.coeffs).length) (by decide) (by omega)
  have r6 := r6.trans (congrArg₂ (BinOp.sub.apply .W64) rfl (tail_eval (x := .var 25) (n := (linOf X.t.coeffs).length) (j := 2) rfl (by decide)))
  rw [sub64] at r6
  ev at r1 r2 r3 r4 r5 r7
  exact .done _ (C.to G hl.2.2 (C.copy.quiet G s1 k1 hr1) r1 r2 r3 r4 ⟨r5, r6.trans (num_sub t3 (by omega)), r7.trans (by word), by omega, hmod⟩)

/-- **The loop of 16** (654). -/
theorem cop16_turn (C : CopA X 654 i (E16 v (linOf X.t.coeffs).length i) u σ' v e gv rv gs st) : Eventually (step1 Host.exe) (fun st' ↦ CopA X 654 (i + 16) (E16 v (linOf X.t.coeffs).length (i + 16)) u σ' v e gv rv gs st' ∨ CopA X 689 (i + 16) (E4s (linOf X.t.coeffs).length (i + 16)) u σ' v e gv rv gs st' ∨
    CopA X 713 (i + 16) (E1s (linOf X.t.coeffs).length (i + 16)) u σ' v e gv rv gs st') st := by
  obtain ⟨hdi, hcx, hdx, hsi, hle, hmod⟩ := C.ext
  have hN := lin_lt G
  obtain ⟨t1, t2, t3, t4⟩ := tl_le (k := 16) (n := (linOf X.t.coeffs).length) (by decide) (by omega)
  unfold E16
  generalize tl 16 (linOf X.t.coeffs).length = w at *
  refine copy_walk (A := copA16T) (K := 16) (pre := [off v.ptr (32 * i), off u.ptr (8 * (([] : List Nat).length + i)), u.ptr, BitVec.ofNat 64 i, BitVec.ofNat 64 ((linOf X.t.coeffs).length - w), BitVec.ofNat 64 w, BitVec.ofNat 64 (linOf X.t.coeffs).length, gv.ptr, BitVec.ofNat 64 gs.length, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) G C.copy (by omega) (by decide) rfl wCopA16 rfl rfl rfl rfl rfl rfl C.pc rfl
    ⟨C.rax, hdi, hcx, hdx, C.r14, C.r13, C.r12, hsi.trans (by ev; word), trivial⟩ ⟨by ev; rw [← BitVec.ofNat_mul]; exact off_congr (by simp only [List.length_nil]; omega), trivial⟩ ⟨⟨by decide +kernel, fun st1 hl C1 ↦ ?_⟩, ⟨by decide +kernel, fun st1 hl C1 ↦ ?_⟩, ⟨by decide +kernel, fun st1 hl C1 ↦ ?_⟩, trivial⟩
  all_goals
    obtain ⟨r1, r2, r3, r4, r5, r6, r7, r8, -⟩ := leaf_regs hl (l := [(.rax, .var 21), (.r14, .var 25), (.r13, .var 26), (.r12, .var 27), (.rdi, .bin .add .W64 (.lit 16) (.var 22)), (.rcx, .var 23), (.rdx, .var 24), (.rsi, .ptr 1 896)]) (by decide +kernel)
    ev at r1 r2 r3 r4 r5 r6 r7 r8
  · obtain ⟨c1, -⟩ := hl.2.1
    ev at c1
    rw [← BitVec.ofNat_add, num_eq (by omega) (by omega)] at c1
    exact .done _ (.inl (C.to G hl.2.2 C1.1 r1 r2 r3 r4 ⟨r5.trans (by word), r6, r7, r8.trans (by word), by omega, by omega⟩))
  all_goals
    obtain ⟨c2, c1, -⟩ := hl.2.1
    have c2 := (ult32 (a := w) (b := 5) (by omega) (by decide)).symm.trans c2
    ev at c1 c2
    rw [← BitVec.ofNat_add, num_eq (by omega) (by omega)] at c1
  · exact .done _ (.inr (.inr (C.to G hl.2.2 C1.1 r1 r2 r3 r4 ⟨r6.trans (by word), by omega⟩)))
  · exact .done _ (.inr (.inl (C.to G hl.2.2 C1.1 r1 r2 r3 r4 ⟨r6.trans (by word), by omega, by omega⟩)))

/-! ## The loops -/

/-- All columns are copied. -/
abbrev Copied (X : Ctx) (u v e gv : VecHdr) (rv : List VecHdr) (gs : List (Nat × Lin)) (σ' : RtState) (st : MachineState) : Prop := CopA X 756 (linOf X.t.coeffs).length (fun _ ↦ True) u σ' v e gv rv gs st

theorem copz_loop (C : CopA X 743 i (Ez v (linOf X.t.coeffs).length i) u σ' v e gv rv gs st) : Eventually (step1 Host.exe) (Copied X u v e gv rv gs σ') st :=
  loop_down (Inv := fun n st ↦ ∃ i, n = (linOf X.t.coeffs).length - i ∧ CopA X 743 i (Ez v (linOf X.t.coeffs).length i) u σ' v e gv rv gs st) (fun n st ⟨i, hn, C⟩ ↦ (copz_turn G C).mono fun _ hx ↦ hx.imp (fun C2 ↦ ⟨(linOf X.t.coeffs).length - (i + 4), by have := C.ext.2.2.1; omega, i + 4, rfl, C2⟩) id) _ st ⟨i, rfl, C⟩

theorem cop1s_loop (C : CopA X 713 i (E1s (linOf X.t.coeffs).length i) u σ' v e gv rv gs st) : Eventually (step1 Host.exe) (Copied X u v e gv rv gs σ') st := by
  have end4 : ∀ {i st}, CopA X 733 i (Ezs (linOf X.t.coeffs).length i) u σ' v e gv rv gs st → Eventually (step1 Host.exe) (Copied X u v e gv rv gs σ') st := fun C ↦ (copzs_turn G C).bind fun _ hx ↦ hx.elim (copz_loop G) fun h ↦ .done _ h
  refine (cop1s_turn G C).bind fun st1 hx ↦ hx.elim (fun C1 ↦ ?_) end4
  exact (loop_down (Inv := fun n st ↦ ∃ i, n = (linOf X.t.coeffs).length - i ∧ CopA X 726 i (E1 v (linOf X.t.coeffs).length i) u σ' v e gv rv gs st) (Q := fun st ↦ ∃ i, CopA X 733 i (Ezs (linOf X.t.coeffs).length i) u σ' v e gv rv gs st)
    (fun n st ⟨i, hn, C⟩ ↦ (cop1_turn G C).mono fun _ hx ↦ hx.imp (fun C2 ↦ ⟨(linOf X.t.coeffs).length - (i + 1), by obtain ⟨c, -, -, -, -, -, h1, h⟩ := C.ext; omega, i + 1, rfl, C2⟩) fun h ↦ ⟨_, h⟩) _ st1 ⟨i, rfl, C1⟩).bind fun _ ⟨_, C2⟩ ↦ end4 C2

theorem cop4s_loop (C : CopA X 689 i (E4s (linOf X.t.coeffs).length i) u σ' v e gv rv gs st) : Eventually (step1 Host.exe) (Copied X u v e gv rv gs σ') st :=
  (cop4s_turn G C).bind fun st1 C1 ↦ (loop_down (Inv := fun n st ↦ ∃ i, n = (linOf X.t.coeffs).length - i ∧ CopA X 701 i (E4 v (linOf X.t.coeffs).length i) u σ' v e gv rv gs st) (Q := fun st ↦ ∃ i, CopA X 713 i (E1s (linOf X.t.coeffs).length i) u σ' v e gv rv gs st)
    (fun n st ⟨i, hn, C⟩ ↦ (cop4_turn G C).mono fun _ hx ↦ hx.imp (fun C2 ↦ ⟨(linOf X.t.coeffs).length - (i + 4), by have := C.ext.2.2.2.1; omega, i + 4, rfl, C2⟩) fun h ↦ ⟨_, h⟩) _ st1 ⟨i, rfl, C1⟩).bind fun _ ⟨_, C2⟩ ↦ cop1s_loop G C2

theorem cop16_loop (C : CopA X 654 i (E16 v (linOf X.t.coeffs).length i) u σ' v e gv rv gs st) : Eventually (step1 Host.exe) (Copied X u v e gv rv gs σ') st :=
  (loop_down (Inv := fun n st ↦ ∃ i, n = (linOf X.t.coeffs).length - i ∧ CopA X 654 i (E16 v (linOf X.t.coeffs).length i) u σ' v e gv rv gs st) (Q := fun st ↦ (∃ i, CopA X 689 i (E4s (linOf X.t.coeffs).length i) u σ' v e gv rv gs st) ∨ ∃ i, CopA X 713 i (E1s (linOf X.t.coeffs).length i) u σ' v e gv rv gs st)
    (fun n st ⟨i, hn, C⟩ ↦ (cop16_turn G C).mono fun _ hx ↦ hx.imp (fun C2 ↦ ⟨(linOf X.t.coeffs).length - (i + 16), by have := C.ext.2.2.2.2.1; omega, i + 16, rfl, C2⟩) fun h ↦ h.imp (fun h ↦ ⟨_, h⟩) fun h ↦ ⟨_, h⟩) _ st ⟨i, rfl, C⟩).bind
    fun _ hx ↦ hx.elim (fun ⟨_, h⟩ ↦ cop4s_loop G h) fun ⟨_, h⟩ ↦ cop1s_loop G h

/-! ## The buffer -/

/-- **The linear part's columns** (282 or 635 to 756). -/
public theorem used_lin (F : Callees X Sm Sr) (C : GroupsDone X σ' v e gv rv gs st) : Goes X (fun st' ↦ ∃ σ' u, LinUsed X u σ' v e gv rv gs st') st := by
  obtain ⟨hpc, B, hL, hE, hG, -, -, h14, h13, h12⟩ := C
  have hN := lin_lt G
  have hk := B.kept G
  have P : Parts X [] σ' v e gv rv gs st := ⟨B, hL, hE, hG⟩
  rcases hpc with ⟨hpc, hne⟩ | ⟨hpc, h0⟩
  swap
  · refine form_walk (A := noLinT) (vs := [0, 0, 0, 0, 0, 0, BitVec.ofNat 64 (linOf X.t.coeffs).length, gv.ptr, BitVec.ofNat 64 gs.length]) (rs := []) (bs := []) G hk B.body.rbp wNoLin rfl trivial trivial hpc rfl ⟨h14, h13, h12, trivial⟩ trivial trivial trivial (fun _ h ↦ by cases h) rfl rfl ⟨trivial, trivial⟩ B.reach
      ⟨⟨8, [], depth X.c.m0, by omega, .inl ⟨by decide +kernel, fun st1 hl hr1 k1 s1 ↦ ?_⟩⟩, trivial⟩
    obtain ⟨r1, r2, r3, r4, -⟩ := leaf_regs hl (l := [(.rax, .lit 8), (.r14, .var 25), (.r13, .var 26), (.r12, .var 27)]) (by decide +kernel)
    ev at r1 r2 r3 r4
    exact .done _ (.inl ⟨σ', ⟨0, 8⟩, hl.2.2, P.quiet G s1 k1 hr1, by rw [h0]; exact .nil rfl rfl, by rw [h0]; rfl, r1, r2, r3, r4⟩)
  have hpos : 0 < (linOf X.t.coeffs).length := List.length_pos_iff.mpr hne
  have hsy : "malloc" ∈ runtimeSyms := by decide +kernel
  refine form_walk (A := usedT) (vs := [gotAddr "malloc", BitVec.ofNat 64 (linOf X.t.coeffs).length, gv.ptr, BitVec.ofNat 64 gs.length]) (rs := [(gotAddr "malloc", 8)]) (bs := []) G hk B.body.rbp wUsed rfl ⟨got_seen G.H hk hsy, trivial⟩ ⟨trivial, trivial⟩ hpc rfl ⟨h14, h13, h12, trivial⟩
    ⟨?_, trivial⟩ ⟨rfl, trivial⟩ trivial (fun _ h ↦ by cases h) rfl rfl ⟨rfl, trivial⟩ B.reach ⟨⟨0, [(1376, 1384)], depth X.c.m0 + 8, by omega, .inl ⟨by decide +kernel, fun st1 hl hr1 k1 s1 ↦ ?_⟩⟩, trivial⟩
  · show ByteWord st.data.dmem (gotAddr "malloc" + BitVec.ofNat 64 0) 8 (Kraken.Labels.label! "malloc").toBitVec
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
    exact got_label hk hsy
  obtain ⟨r1, r2, r3, r4, -⟩ := leaf_regs hl (l := [(.rdi, .bin .mul .W64 (.var 20) (.lit 8)), (.r14, .var 20), (.r13, .var 21), (.r12, .var 22)]) (by decide +kernel)
  ev at r1 r2 r3 r4
  rw [← BitVec.ofNat_mul] at r1
  refine malloc_step (n := 8 * (linOf X.t.coeffs).length) G.H F.malloc F.libc k1 hl.2.2.1 (by rw [r1, ofNat_word (by omega)]; omega) (by omega) hr1 fun st2 σ2 own2 hown k2 a2 ↦ ?_
  have s2 := s1.trans (Stay.after a2) fun _ h ↦ h
  have b2 := s2.rbp.trans B.body.rbp
  have hpc2 : st2.pc = Host.addrOf (X.k + 287) := a2.pc.trans hl.2.2.2
  have q := fun {r x} (hc : calleeSaved r = true) (h : reg st1.data r = x) ↦ (a2.regs r hc).trans h
  have P2 := fun {tmp} (k : KeptC X.c (depth X.c.m0) σ2 X.lines (X.own (tmp ++ grpBlocks v e gv rv)) st2.data) ↦ P.step (tmp' := tmp) G s2 k (parts_sub (tmp := [])) a2.reach
  rcases hown with ⟨h0, rfl, why⟩ | ⟨h0, hal, rfl⟩
  · refine form_walk (A := usedGotT) (vs := [0, BitVec.ofNat 64 (linOf X.t.coeffs).length, gv.ptr, BitVec.ofNat 64 gs.length, 0, v.ptr]) (rs := []) (bs := []) G k2 b2 wUsedGot rfl trivial trivial hpc2 rfl ⟨q rfl r2, q rfl r3, q rfl r4, h0, trivial⟩ ⟨frame_in G.H rfl (.of (P2 (tmp := []) k2).lin.ptr rfl), trivial⟩ trivial
      trivial (fun _ h ↦ by cases h) rfl rfl ⟨rfl, trivial, trivial, trivial, trivial, trivial⟩ (Reaches.refl _)
      ⟨⟨0, [], depth X.c.m0 + 8, by omega, .inl ⟨by decide +kernel, fun st3 hl3 hr3 k3 s3 ↦ ?_⟩⟩, ⟨8, [], depth X.c.m0, by omega, .inl ⟨by decide +kernel, fun st3 hl3 hr3 k3 s3 ↦ ?_⟩⟩, ⟨8, [], depth X.c.m0, by omega, .inl ⟨by decide +kernel, fun st3 hl3 hr3 k3 s3 ↦ ?_⟩⟩,
        ⟨8, [], depth X.c.m0, by omega, .inl ⟨by decide +kernel, fun st3 hl3 hr3 k3 s3 ↦ ?_⟩⟩, ⟨8, [], depth X.c.m0, by omega, .inl ⟨by decide +kernel, fun st3 hl3 hr3 k3 s3 ↦ ?_⟩⟩, trivial⟩
    · obtain ⟨q1, -⟩ := leaf_regs hl3 (l := [(.rdi, .lit 8)]) (by decide +kernel)
      have hx : RefusedExit st3 := refused_raw hl3.2.2.1 (by rw [show reg st3.data .rdi = 8#64 from q1]; decide) why
      exact .done _ (.inr (refused_of (form_sites _ (.tail _ (.head _))) rfl hx (hl.2.2.2 ▸ a2.answered (· = 0) h0 st3 hr3)))
    · have c := hl3.2.1.2.1
      ev at c
      exact absurd rfl c
    · have c := hl3.2.1.2.2.2.1
      ev at c
      exact absurd rfl c
    · have c := hl3.2.1.2.2.2.1
      ev at c
      exact absurd rfl c
    · have c := hl3.2.1.2.2.1
      ev at c
      exact absurd rfl c
  have hp0 : ∃ p, reg st2.data .rax = p := ⟨_, rfl⟩
  obtain ⟨p, hp⟩ := hp0
  rw [hp] at h0 hal k2
  have hc : (BitVec.ofNat 64 (linOf X.t.coeffs).length).toNat = (linOf X.t.coeffs).length := ofNat_word (by omega)
  have hbl : (⟨BitVec.ofNat 64 (linOf X.t.coeffs).length, p⟩ : VecHdr).block 8 = [(p, 8 * (linOf X.t.coeffs).length)] := by rw [block_pos (by show 0 < (BitVec.ofNat 64 (linOf X.t.coeffs).length).toNat; omega)]; show [(p, 8 * (BitVec.ofNat 64 (linOf X.t.coeffs).length).toNat)] = _; rw [hc]
  have k2' : KeptC X.c (depth X.c.m0) σ2 X.lines (X.own ((⟨BitVec.ofNat 64 (linOf X.t.coeffs).length, p⟩ : VecHdr).block 8 ++ grpBlocks v e gv rv)) st2.data := by rw [hbl]; exact k2
  have P3 := P2 k2'
  have C2 : Copying X 0 ⟨BitVec.ofNat 64 (linOf X.t.coeffs).length, p⟩ v [] (linOf X.t.coeffs) σ2 v e gv rv gs st2 := ⟨P3, fun b h ↦ List.mem_append_left _ h, P3.lin.buf, by show 0 + _ ≤ (BitVec.ofNat 64 (linOf X.t.coeffs).length).toNat; omega,
    ⟨Nat.zero_le _, by show 8 * 1 * (BitVec.ofNat 64 (linOf X.t.coeffs).length).toNat < 2 ^ 63; omega, h0, hal 3 (by decide) (by omega), fun _ h ↦ absurd h (Nat.not_lt_zero _)⟩, Nat.zero_le _⟩
  have fin : ∀ {st}, Copied X ⟨BitVec.ofNat 64 (linOf X.t.coeffs).length, p⟩ v e gv rv gs σ2 st → ∃ σ' u, LinUsed X u σ' v e gv rv gs st := fun {st} h ↦ ⟨σ2, _, h.pc, h.copy.parts, by have := h.copy.buf; rwa [List.take_length] at this, rfl, h.rax, h.r14, h.r13, h.r12⟩
  refine form_walk (A := usedGotT) (vs := [0, BitVec.ofNat 64 (linOf X.t.coeffs).length, gv.ptr, BitVec.ofNat 64 gs.length, p, v.ptr]) (rs := []) (bs := []) G k2' b2 wUsedGot rfl trivial trivial hpc2 rfl ⟨q rfl r2, q rfl r3, q rfl r4, hp, trivial⟩ ⟨frame_in G.H rfl (.of P3.lin.ptr rfl), trivial⟩ trivial
    trivial (fun _ h ↦ by cases h) rfl rfl ⟨rfl, trivial, trivial, trivial, trivial, trivial⟩ a2.reach
    ⟨⟨0, [], depth X.c.m0 + 8, by omega, .inl ⟨by decide +kernel, fun st3 hl3 hr3 k3 s3 ↦ ?_⟩⟩, ⟨8, [], depth X.c.m0, by omega, .inl ⟨by decide +kernel, fun st3 hl3 hr3 k3 s3 ↦ ?_⟩⟩, ⟨8, [], depth X.c.m0, by omega, .inl ⟨by decide +kernel, fun st3 hl3 hr3 k3 s3 ↦ ?_⟩⟩,
      ⟨8, [], depth X.c.m0, by omega, .inl ⟨by decide +kernel, fun st3 hl3 hr3 k3 s3 ↦ ?_⟩⟩, ⟨8, [], depth X.c.m0, by omega, .inl ⟨by decide +kernel, fun st3 hl3 hr3 k3 s3 ↦ ?_⟩⟩, trivial⟩
  · obtain ⟨c1, -⟩ := hl3.2.1
    ev at c1
    exact absurd c1 h0
  all_goals
    have C3 := C2.quiet G s3 k3 hr3
    obtain ⟨z1, z2, z3, z4, -⟩ := leaf_regs hl3 (l := [(.rax, .var 23), (.r14, .var 20), (.r13, .var 21), (.r12, .var 22)]) (by decide +kernel)
    ev at z1 z2 z3 z4
    have mk := fun {j E} (hpc : st3.pc = Host.addrOf (X.k + j)) (hE : E st3.data) ↦ (⟨hpc, C3, rfl, z1, z2, z3, z4, hE⟩ : CopA X j 0 E ⟨BitVec.ofNat 64 (linOf X.t.coeffs).length, p⟩ σ2 v e gv rv gs st3)
  · obtain ⟨z5, -⟩ := leaf_regs hl3 (l := [(.rcx, .lit 0)]) (by decide +kernel)
    exact (cop1s_loop G (mk hl3.2.2 ⟨z5, hpos⟩)).mono fun _ h ↦ .inl (fin h)
  · obtain ⟨z5, z6, z7, z8, -⟩ := leaf_regs hl3 (l := [(.rdi, .lit 0), (.rsi, .bin .add .W64 (.lit 384) (.var 24)),
      (.rcx, .bin .sub .W64 (.var 20) (.ite (.cmp .eq .W32 (.bin .and .W32 (.un .trunc .W32 (.var 20)) (.lit 15)) (.lit 0)) (.lit 16) (.bin .and .W32 (.un .trunc .W32 (.var 20)) (.lit 15)))),
      (.rdx, .ite (.cmp .eq .W32 (.bin .and .W32 (.un .trunc .W32 (.var 20)) (.lit 15)) (.lit 0)) (.lit 16) (.bin .and .W32 (.un .trunc .W32 (.var 20)) (.lit 15)))]) (by decide +kernel)
    obtain ⟨c1, -⟩ := hl3.2.1
    ev at z6 c1
    rw [ofNat_word (by omega), show (17#64 : BitVec 64).toNat = 17 from rfl] at c1
    obtain ⟨t1, t2, t3, t4⟩ := tl_le (k := 16) (n := (linOf X.t.coeffs).length) (by decide) (by omega)
    have te := fun env h ↦ tail_eval (env := env) (x := .var 20) (n := (linOf X.t.coeffs).length) (j := 4) h (by decide)
    have z8 := z8.trans (te _ rfl)
    have z7 := z7.trans (congrArg₂ (BinOp.sub.apply .W64) rfl (te _ rfl))
    rw [sub64] at z7
    exact (cop16_loop G (mk hl3.2.2 ⟨z5, z7.trans (num_sub t3 (by omega)), z8, z6.trans (add_num.trans (off_congr (by omega))), by omega, rfl⟩)).mono fun _ h ↦ .inl (fin h)
  · obtain ⟨z5, -⟩ := leaf_regs hl3 (l := [(.rcx, .lit 0)]) (by decide +kernel)
    obtain ⟨-, -, c1, -⟩ := hl3.2.1
    ev at c1
    rw [ofNat_word (by omega), show (5#64 : BitVec 64).toNat = 5 from rfl] at c1
    exact (cop4s_loop G (mk hl3.2.2 ⟨z5, by omega, rfl⟩)).mono fun _ h ↦ .inl (fin h)
  · obtain ⟨z5, -⟩ := leaf_regs hl3 (l := [(.rcx, .lit 0)]) (by decide +kernel)
    exact (cop1s_loop G (mk hl3.2.2 ⟨z5, hpos⟩)).mono fun _ h ↦ .inl (fin h)

#guard_axioms used_lin

end

end ProverAsm.Bus.X64.Table.Prove.Form
