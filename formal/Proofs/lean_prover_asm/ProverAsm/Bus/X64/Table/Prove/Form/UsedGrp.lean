module

public import ProverAsm.Bus.X64.Table.Prove.Form.Copy
public import ProverAsm.Bus.X64.Table.Prove.Form.ColWalks
import all ProverAsm.Bus.X64.Table.Prove.Form.ColWalks
import ProverAsm.Bus.X64.Kit
import ProverAsm.Bus.X64.BodyKit.Ev
import ProverAsm.Runtime.X64.Reach
import ProverAsm.Heavy

/-!
# The columns that a form uses: the right factor of a group (795 to 767)

`right_copied`: the columns of group `g`'s right factor are copied to the end of the list, 16, then 4, then 1 at a time (829, 877, 901), then 4 at a time by scalar moves (932). If the two blocks overlapped the code would take the scalar loops at once; both ways are proved, so the test needs no meaning.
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

/-- `-a`, as the code counts down. -/
@[irreducible] def nb (a : Nat) : BitVec 64 := -BitVec.ofNat 64 a

/-- **`i` columns of group `g`'s right factor are copied** after the columns `L0`, the machine at directive `j`, with `E` of the other registers. -/
structure CopB [Host] (X : Ctx) (j g i : Nat) (E : MachineData → Prop) (u : VecHdr) (L0 : List Nat) (σ' : RtState) (v e gv : VecHdr) (rv : List VecHdr) (gs : List (Nat × Lin)) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (X.k + j)
  lt : g < gs.length
  copy : Copying X i u (rv.getD g default) L0 (gs.getD g default).2 σ' v e gv rv gs st
  hdr : HdrAt X st.data 704 u
  rax : reg st.data .rax = u.ptr
  r13 : reg st.data .r13 = off gv.ptr (32 * g)
  r12 : reg st.data .r12 = off gv.ptr (32 * gs.length)
  ext : E st.data

/-- The registers at the start of the copy of `n` columns from `s` to `u` after `a`. -/
def EBs (s _u : BitVec 64) (a n _i : Nat) (m : MachineData) : Prop := reg m .r14 = s ∧ reg m .r15 = BitVec.ofNat 64 n ∧ reg m .rbx = BitVec.ofNat 64 a ∧ 0 < n

/-- The right factor's columns are copied. -/
abbrev Right [Host] (X : Ctx) (g : Nat) (u : VecHdr) (L0 : List Nat) (σ' : RtState) (v e gv : VecHdr) (rv : List VecHdr) (gs : List (Nat × Lin)) (st : MachineState) : Prop :=
  CopB X 767 g (gs.getD g default).2.length (fun m ↦ reg m .rbx = BitVec.ofNat 64 (L0.length + (gs.getD g default).2.length)) u L0 σ' v e gv rv gs st

end

section
variable (s u : BitVec 64) (a n i : Nat) (m : MachineData)

/-- The registers of the loop of 16. -/
def EB16 : Prop := (reg m .r14 = s ∧ reg m .r15 = BitVec.ofNat 64 (n) ∧ reg m .rbx = BitVec.ofNat 64 (a)) ∧ reg m .r10 = BitVec.ofNat 64 (i) ∧ reg m .rdx = BitVec.ofNat 64 (n - tl 16 n) ∧ reg m .rdi = BitVec.ofNat 64 (tl 16 n) ∧ reg m .rcx = BitVec.ofNat 64 (a + (n - tl 16 n)) ∧ reg m .rsi = off u (8 * a) ∧ reg m .r8 = off u (8 * a + 96) ∧
  reg m .r9 = off s (32 * i + 384) ∧ i + 16 ≤ n - tl 16 n ∧ i % 16 = 0
/-- Of the start of the loop of 4. -/
def EB4s : Prop := (reg m .r14 = s ∧ reg m .r15 = BitVec.ofNat 64 (n) ∧ reg m .rbx = BitVec.ofNat 64 (a)) ∧ reg m .rdx = BitVec.ofNat 64 (i) ∧ reg m .rsi = off u (8 * a) ∧ i + 4 < n ∧ i % 4 = 0
/-- Of the loop of 4. -/
def EB4 : Prop := (reg m .r14 = s ∧ reg m .r15 = BitVec.ofNat 64 (n) ∧ reg m .rbx = BitVec.ofNat 64 (a + (n - tl 4 n))) ∧ reg m .rcx = BitVec.ofNat 64 (i) ∧ reg m .rdx = BitVec.ofNat 64 (n - tl 4 n) ∧ reg m .rsi = off u (8 * a) ∧ reg m .rdi = off s (32 * i) ∧ i + 4 ≤ n - tl 4 n ∧ i % 4 = 0
/-- Of the start of the loop of 1. -/
def EB1s (s _u : BitVec 64) (a n i : Nat) (m : MachineData) : Prop := (reg m .r14 = s ∧ reg m .r15 = BitVec.ofNat 64 (n)) ∧ reg m .rcx = BitVec.ofNat 64 (a + i) ∧ reg m .rdx = BitVec.ofNat 64 (i) ∧ i < n
/-- Of the loop of 1, which began at `c` columns. -/
def EB1 : Prop := ∃ c, (reg m .r14 = s ∧ reg m .r15 = BitVec.ofNat 64 (n)) ∧ reg m .rcx = BitVec.ofNat 64 (a + c) ∧ reg m .rdx = BitVec.ofNat 64 (c) ∧ reg m .r8 = off s (32 * i) ∧ reg m .rdi = off u (8 * (a + i)) ∧ reg m .r9 = nb (i - c) ∧ reg m .rsi = nb ((n - c) % 4) ∧ c ≤ i ∧ i < c + (n - c) % 4
/-- Of the start of the last loop. -/
def EBzs (s _u : BitVec 64) (a n i : Nat) (m : MachineData) : Prop := (reg m .r14 = s ∧ reg m .r15 = BitVec.ofNat 64 (n)) ∧ reg m .rcx = BitVec.ofNat 64 (a + i) ∧ reg m .rdi = BitVec.ofNat 64 (i) ∧ i + 4 ≤ n ∧ (n - i) % 4 = 0
/-- Of the last loop, which began at `c` columns. -/
def EBz : Prop := ∃ c, reg m .r14 = off s (32 * c) ∧ reg m .rcx = BitVec.ofNat 64 (a + c) ∧ reg m .rdx = off u (8 * (a + c)) ∧ reg m .rdi = BitVec.ofNat 64 (24 + 8 * (i - c)) ∧ reg m .r8 = nb (i - c) ∧ reg m .rsi = nb (n - c) ∧ c ≤ i ∧ i + 4 ≤ n ∧ (n - i) % 4 = 0
end

/-! ## Negated numbers -/

section
variable {a b : Nat}

theorem nb_zero : BitVec.ofNat 64 0 = nb 0 := by unfold nb; rfl

theorem nb_nat (h0 : 0 < a) (ha : a < 2 ^ 63) : (nb a).toNat = 2 ^ 64 - a := by
  unfold nb
  rw [BitVec.toNat_neg, ofNat_word (by omega)]
  omega

theorem nb_nat0 (ha : a < 2 ^ 63) : (nb a).toNat = (2 ^ 64 - a) % 2 ^ 64 := by
  unfold nb
  rw [BitVec.toNat_neg, ofNat_word (by omega)]

theorem nb_eq (ha : a < 2 ^ 63) (hb : b < 2 ^ 63) : nb a = nb b ↔ a = b := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h]⟩
  have h := congrArg BitVec.toNat h
  rw [nb_nat0 ha, nb_nat0 hb] at h
  omega

theorem nb_succ (ha : a < 2 ^ 62) : nb a - 1#64 = nb (a + 1) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub, nb_nat0 (by omega), nb_nat0 (by omega), show (1#64 : BitVec 64).toNat = 1 from rfl]
  omega

theorem nb_four (ha : a < 2 ^ 62) : 18446744073709551612#64 + nb a = nb (a + 4) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, nb_nat0 (by omega), nb_nat0 (by omega), show (18446744073709551612#64 : BitVec 64).toNat = 18446744073709551612 from rfl]
  omega

theorem sub_nb (ha : a < 2 ^ 62) (hb : b < 2 ^ 62) : BitVec.ofNat 64 a - nb b = BitVec.ofNat 64 (a + b) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub, nb_nat0 (by omega), ofNat_word (by omega), ofNat_word (by omega)]
  omega

theorem nb_sub (h : a ≤ b) (hb : b < 2 ^ 62) : BitVec.ofNat 64 a - BitVec.ofNat 64 b = nb (b - a) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub, nb_nat0 (by omega), ofNat_word (by omega), ofNat_word (by omega)]
  omega

theorem nb_neg : UnOp.neg.apply .W64 (BitVec.ofNat 64 a) = nb a := by
  unfold nb
  show BitVec.setWidth 64 (-BitVec.setWidth 64 (BitVec.ofNat 64 a)) = _
  simp only [BitVec.setWidth_eq]

/-- The code's test whether 4 or more are left. -/
theorem nb_few (h0 : 0 < a) (ha : a < 2 ^ 62) : (¬(nb a).toNat < (18446744073709551612#64 : BitVec 64).toNat ∧ ¬nb a = 18446744073709551612#64) ↔ a < 4 := by
  have e : 18446744073709551612#64 = nb 4 := by unfold nb; rfl
  rw [e, nb_eq (by omega) (by decide), nb_nat h0 (by omega), nb_nat (by decide) (by decide)]
  omega

end

section
variable [Host] {X : Ctx} {σ' : RtState} {st : MachineState} {u v e gv : VecHdr} {rv : List VecHdr} {gs : List (Nat × Lin)} {L0 : List Nat} {g i : Nat}

theorem CopB.to {j j' i' : Nat} {E E' : MachineData → Prop} {st' : MachineState} {L : List (Nat × Nat)} {bs : List (BitVec 64 × Nat)} (C : CopB X j g i E u L0 σ' v e gv rv gs st) (hpc : st'.pc = Host.addrOf (X.k + j')) (hc : Copying X i' u (rv.getD g default) L0 (gs.getD g default).2 σ' v e gv rv gs st')
    (hs : Stay X.c L bs st.data st'.data) (hL : clearAll L [704, 712] = true) (h1 : reg st'.data .rax = u.ptr) (h2 : reg st'.data .r13 = off gv.ptr (32 * g)) (h3 : reg st'.data .r12 = off gv.ptr (32 * gs.length)) (h5 : E' st'.data) :
    CopB X j' g i' E' u L0 σ' v e gv rv gs st' := ⟨hpc, C.lt, hc, C.hdr.stay hs hL, h1, h2, h3, h5⟩

theorem CopB.sizes {j : Nat} {E : MachineData → Prop} (C : CopB X j g i E u L0 σ' v e gv rv gs st) : L0.length + (gs.getD g default).2.length ≤ u.cap.toNat ∧ u.cap.toNat < 2 ^ 60 ∧ (gs.getD g default).2.length < 2 ^ 58 ∧ i ≤ (gs.getD g default).2.length := by
  have h1 := C.copy.room
  have h2 := C.copy.buf.size
  have h3 := C.copy.src.le
  have h4 := C.copy.src.size
  exact ⟨h1, by omega, by omega, C.copy.le⟩

variable (G : Good X)
include G

/-- **The last loop** (932): 4 columns by scalar moves. -/
theorem bz_turn (C : CopB X 932 g (i) (EBz (rv.getD g default).ptr u.ptr L0.length (gs.getD g default).2.length (i)) u L0 σ' v e gv rv gs st) : Eventually (step1 Host.exe) (fun st' ↦ CopB X 932 g (i + 4) (EBz (rv.getD g default).ptr u.ptr L0.length (gs.getD g default).2.length (i + 4)) u L0 σ' v e gv rv gs st' ∨ CopB X 767 g ((gs.getD g default).2.length) (fun m ↦ reg m .rbx = BitVec.ofNat 64 (L0.length + (gs.getD g default).2.length)) u L0 σ' v e gv rv gs st') st := by
  obtain ⟨c, h14, hcx, hdx, hdi, h8, hsi, hci, hle, hmod⟩ := C.ext
  obtain ⟨b1, b2, b3, b4⟩ := C.sizes
  refine copy_walk (A := copBzT) (K := 4) (pre := [off (rv.getD g default).ptr (32 * i), off u.ptr (8 * (L0.length + i)), u.ptr, 0, 0, nb (i - c), BitVec.ofNat 64 (gs.getD g default).2.length, off gv.ptr (32 * g), off gv.ptr (32 * gs.length), off (rv.getD g default).ptr (32 * c), 0, BitVec.ofNat 64 (L0.length + c), off u.ptr (8 * (L0.length + c)), nb ((gs.getD g default).2.length - c), BitVec.ofNat 64 (24 + 8 * (i - c)), 0, 0, 0, 0, 0, 0]) G C.copy (hle) (by decide) rfl wCopBz rfl rfl rfl rfl rfl rfl C.pc rfl
    ⟨C.rax, C.r13, C.r12, h14, hcx, h8, hsi, hdx, hdi, trivial⟩ ⟨by ev; word, by ev; rw [← BitVec.ofNat_mul]; word, trivial⟩ ⟨⟨by decide +kernel, fun st1 hl C1 ↦ ?_⟩, ⟨by decide +kernel, fun st1 hl C1 ↦ ?_⟩, trivial⟩
  all_goals
    obtain ⟨r1, r2, r3, r4, r6, r7, -⟩ := leaf_regs hl (l := [(.rax, .var 21), (.r13, .var 26), (.r12, .var 27), (.r14, .var 28), (.r8, .bin .add .W64 (.lit 18446744073709551612) (.var 24)), (.rsi, .var 32)]) (by decide +kernel)
    obtain ⟨c1, -⟩ := hl.2.1
    ev at r1 r2 r3 r4 r6 r7 c1
    rw [nb_four (by omega)] at r6 c1
    rw [nb_eq (by omega) (by omega)] at c1
  · obtain ⟨r5, r8, r9, -⟩ := leaf_regs hl (l := [(.rdx, .var 31), (.rcx, .var 30), (.rdi, .bin .add .W64 (.lit 32) (.var 33))]) (by decide +kernel)
    ev at r5 r8 r9
    exact .done _ (.inl (C.to hl.2.2 C1.1 C1.2 rfl r1 r2 r3 ⟨c, r4, r8, r5, r9.trans (by word), r6.trans (by congr 1; omega), r7, by omega, by omega, by omega⟩))
  · obtain ⟨r5, -⟩ := leaf_regs hl (l := [(.rbx, .bin .sub .W64 (.var 30) (.bin .add .W64 (.lit 18446744073709551612) (.var 24)))]) (by decide +kernel)
    ev at r5
    rw [nb_four (by omega), sub_nb (by omega) (by omega)] at r5
    refine .done _ (.inr (C.to hl.2.2 ?_ C1.2 rfl r1 r2 r3 (r5.trans (by word))))
    rw [show (gs.getD g default).2.length = i + 4 by omega]; exact C1.1

/-- **The last loop begins** (923). -/
theorem bzs_turn (C : CopB X 923 g (i) (EBzs (rv.getD g default).ptr u.ptr L0.length (gs.getD g default).2.length (i)) u L0 σ' v e gv rv gs st) : Eventually (step1 Host.exe) (CopB X 932 g (i) (EBz (rv.getD g default).ptr u.ptr L0.length (gs.getD g default).2.length (i)) u L0 σ' v e gv rv gs) st := by
  obtain ⟨⟨h14, h15⟩, hcx, hdi, hle, hmod⟩ := C.ext
  obtain ⟨b1, b2, b3, b4⟩ := C.sizes
  have B := C.copy.parts.bld
  refine form_walk (A := copBzsT) (vs := [0, 0, u.ptr, BitVec.ofNat 64 (i), 0, 0, BitVec.ofNat 64 (gs.getD g default).2.length, off gv.ptr (32 * g), off gv.ptr (32 * gs.length), (rv.getD g default).ptr, 0, BitVec.ofNat 64 (L0.length + i), 0, 0, 0]) (rs := []) (bs := []) G (B.kept G) B.body.rbp wCopBzs rfl trivial trivial C.pc rfl ⟨C.rax, h15, C.r13, C.r12, h14, hdi, hcx, trivial⟩
    trivial trivial trivial (fun _ h ↦ by cases h) rfl rfl ⟨trivial, trivial⟩ B.reach
    ⟨⟨8, [], depth X.c.m0, by omega, .inl ⟨by decide +kernel, fun st1 hl hr1 k1 s1 ↦ ?_⟩⟩, trivial⟩
  obtain ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, -⟩ := leaf_regs hl (l := [(.rax, .var 21), (.r13, .var 26), (.r12, .var 27), (.r14, .bin .add .W64 (.bin .shl .W64 (.var 22) (.lit 5)) (.var 28)), (.rcx, .var 30), (.rdx, .bin .add .W64 (.var 21) (.bin .mul .W64 (.var 30) (.lit 8))), (.rdi, .lit 24), (.rsi, .bin .sub .W64 (.var 22) (.var 25)), (.r8, .lit 0)]) (by decide +kernel)
  ev at r1 r2 r3 r4 r5 r6 r7 r8
  rw [nb_sub (by omega) (by omega)] at r8
  rw [num_shl, add_num] at r4
  rw [← BitVec.ofNat_mul] at r6
  exact .done _ (C.to hl.2.2 (C.copy.quiet G s1 k1 hr1) s1 rfl r1 r2 r3 ⟨i, r4.trans (by word), r5, r6.trans (by word), r7.trans (by rw [Nat.sub_self]), (r9.trans nb_zero).trans (by rw [Nat.sub_self]), r8, le_rfl, hle, hmod⟩)

/-- **The loop of 1** (901). -/
theorem b1_turn (C : CopB X 901 g (i) (EB1 (rv.getD g default).ptr u.ptr L0.length (gs.getD g default).2.length (i)) u L0 σ' v e gv rv gs st) : Eventually (step1 Host.exe) (fun st' ↦ CopB X 901 g (i + 1) (EB1 (rv.getD g default).ptr u.ptr L0.length (gs.getD g default).2.length (i + 1)) u L0 σ' v e gv rv gs st' ∨ CopB X 923 g (i + 1) (EBzs (rv.getD g default).ptr u.ptr L0.length (gs.getD g default).2.length (i + 1)) u L0 σ' v e gv rv gs st' ∨ CopB X 767 g ((gs.getD g default).2.length) (fun m ↦ reg m .rbx = BitVec.ofNat 64 (L0.length + (gs.getD g default).2.length)) u L0 σ' v e gv rv gs st') st := by
  obtain ⟨c, ⟨h14, h15⟩, hcx, hdx, h8, hdi, h9, hsi, hci, hlt⟩ := C.ext
  obtain ⟨b1, b2, b3, b4⟩ := C.sizes
  refine copy_walk (A := copB1T) (K := 1) (pre := [off (rv.getD g default).ptr (32 * i), off u.ptr (8 * (L0.length + i)), u.ptr, 0, BitVec.ofNat 64 (c), nb (i - c), BitVec.ofNat 64 (gs.getD g default).2.length, off gv.ptr (32 * g), off gv.ptr (32 * gs.length), (rv.getD g default).ptr, 0, BitVec.ofNat 64 (L0.length + c), 0, nb (((gs.getD g default).2.length - c) % 4), 0, 0, 0, 0, 0, 0, 0]) G C.copy (by omega) (by decide) rfl wCopB1 rfl rfl rfl rfl rfl rfl C.pc rfl
    ⟨C.rax, h15, C.r13, C.r12, h14, hdx, hcx, h9, hsi, h8.trans (by ev), hdi.trans (by ev), trivial⟩ trivial ⟨⟨by decide +kernel, fun st1 hl C1 ↦ ?_⟩, ⟨by decide +kernel, fun st1 hl C1 ↦ ?_⟩, ⟨by decide +kernel, fun st1 hl C1 ↦ ?_⟩, trivial⟩
  all_goals
    obtain ⟨r1, r2, r3, r4, r5, -⟩ := leaf_regs hl (l := [(.rax, .var 21), (.r13, .var 26), (.r12, .var 27), (.r14, .var 28), (.r15, .var 25)]) (by decide +kernel)
    ev at r1 r2 r3 r4 r5
  · obtain ⟨r6, r7, r8, r9, r10, r11, -⟩ := leaf_regs hl (l := [(.rcx, .var 30), (.rdx, .var 23), (.r8, .ptr 1 32), (.rdi, .ptr 2 8), (.r9, .bin .sub .W64 (.var 24) (.lit 1)), (.rsi, .var 32)]) (by decide +kernel)
    obtain ⟨c1, -⟩ := hl.2.1
    ev at r6 r7 r8 r9 r10 r11 c1
    rw [nb_succ (by omega)] at r10 c1
    rw [nb_eq (by omega) (by omega)] at c1
    exact .done _ (.inl (C.to hl.2.2 C1.1 C1.2 rfl r1 r2 r3 ⟨c, ⟨r4, r5⟩, r6, r7, r8.trans (by word), r9.trans (by word), r10.trans (by congr 1; omega), r11, by omega, by omega⟩))
  all_goals
    obtain ⟨c2, c1, -⟩ := hl.2.1
    ev at c1 c2
    rw [nb_succ (by omega), nb_eq (by omega) (by omega)] at c1
    rw [nb_sub (by omega) (by omega)] at c2
  · have c2 := (nb_few (by omega) (by omega)).mp c2
    obtain ⟨r6, -⟩ := leaf_regs hl (l := [(.rbx, .bin .sub .W64 (.var 30) (.bin .sub .W64 (.var 24) (.lit 1)))]) (by decide +kernel)
    ev at r6
    rw [nb_succ (by omega), sub_nb (by omega) (by omega)] at r6
    refine .done _ (.inr (.inr (C.to hl.2.2 ?_ C1.2 rfl r1 r2 r3 (r6.trans (by word)))))
    rw [show (gs.getD g default).2.length = i + 1 by omega]; exact C1.1
  · have c2 := (nb_few (a := (gs.getD g default).2.length - c) (by omega) (by omega)).not.mp fun h ↦ c2.elim h.1 h.2
    obtain ⟨r6, r7, -⟩ := leaf_regs hl (l := [(.rcx, .bin .sub .W64 (.var 30) (.bin .sub .W64 (.var 24) (.lit 1))), (.rdi, .bin .sub .W64 (.var 23) (.bin .sub .W64 (.var 24) (.lit 1)))]) (by decide +kernel)
    ev at r6 r7
    rw [nb_succ (by omega), sub_nb (by omega) (by omega)] at r6 r7
    exact .done _ (.inr (.inl (C.to hl.2.2 C1.1 C1.2 rfl r1 r2 r3 ⟨⟨r4, r5⟩, r6.trans (by word), r7.trans (by word), by omega, by omega⟩)))

/-- **The loop of 1 begins** (890), or is not taken. -/
theorem b1s_turn (C : CopB X 890 g (i) (EB1s (rv.getD g default).ptr u.ptr L0.length (gs.getD g default).2.length (i)) u L0 σ' v e gv rv gs st) : Eventually (step1 Host.exe) (fun st' ↦ CopB X 901 g (i) (EB1 (rv.getD g default).ptr u.ptr L0.length (gs.getD g default).2.length (i)) u L0 σ' v e gv rv gs st' ∨ CopB X 923 g (i) (EBzs (rv.getD g default).ptr u.ptr L0.length (gs.getD g default).2.length (i)) u L0 σ' v e gv rv gs st') st := by
  obtain ⟨⟨h14, h15⟩, hcx, hdx, hlt⟩ := C.ext
  obtain ⟨b1, b2, b3, b4⟩ := C.sizes
  have B := C.copy.parts.bld
  refine form_walk (A := copB1sT) (vs := [0, 0, u.ptr, BitVec.ofNat 64 (i), 0, 0, BitVec.ofNat 64 (gs.getD g default).2.length, off gv.ptr (32 * g), off gv.ptr (32 * gs.length), (rv.getD g default).ptr, 0, BitVec.ofNat 64 (L0.length + i), 0, 0, 0]) (rs := []) (bs := []) G (B.kept G) B.body.rbp wCopB1s rfl trivial trivial C.pc rfl ⟨C.rax, h15, C.r13, C.r12, h14, hdx, hcx, trivial⟩
    trivial trivial trivial (fun _ h ↦ by cases h) rfl rfl ⟨trivial, trivial, trivial, trivial⟩ B.reach
    ⟨⟨8, [], depth X.c.m0, by omega, .inl ⟨by decide +kernel, fun st1 hl hr1 k1 s1 ↦ ?_⟩⟩, ⟨8, [], depth X.c.m0, by omega, .inl ⟨by decide +kernel, fun st1 hl hr1 k1 s1 ↦ ?_⟩⟩, ⟨8, [], depth X.c.m0, by omega, .inl ⟨by decide +kernel, fun st1 hl hr1 k1 s1 ↦ ?_⟩⟩, trivial⟩
  all_goals
    obtain ⟨r1, r2, r3, r4, r5, r6, -⟩ := leaf_regs hl (l := [(.rax, .var 21), (.r13, .var 26), (.r12, .var 27), (.r14, .var 28), (.r15, .var 25), (.rcx, .var 30)]) (by decide +kernel)
    have C1 := C.copy.quiet G s1 k1 hr1
    have h4 : (Sym.bin .and .W32 (.bin .sub .W32 (.un .trunc .W32 (.var 25)) (.var 22)) (.lit 3)).eval (copB1sT.envAt X.k (gh X.c [0, 0, u.ptr, BitVec.ofNat 64 (i), 0, 0, BitVec.ofNat 64 (gs.getD g default).2.length, off gv.ptr (32 * g), off gv.ptr (32 * gs.length), (rv.getD g default).ptr, 0, BitVec.ofNat 64 (L0.length + i), 0, 0, 0]) st.data) = BitVec.ofNat 64 (((gs.getD g default).2.length - i) % 4) := left4 (by omega)
    ev at r1 r2 r3 r4 r5 r6
  · obtain ⟨c2, c1, -⟩ := hl.2.1
    have c1 := (congrArg (fun x ↦ CmpOp.eq.apply .W32 x (BitVec.ofNat 64 0)) h4).symm.trans c1
    rw [eq32 (by omega)] at c1
    ev at c1 c2
    rw [nb_sub (by omega) (by omega)] at c2
    have c2 := (nb_few (by omega) (by omega)).mp c2
    omega
  · obtain ⟨c2, c1, -⟩ := hl.2.1
    have c1 := (congrArg (fun x ↦ CmpOp.eq.apply .W32 x (BitVec.ofNat 64 0)) h4).symm.trans c1
    rw [eq32 (by omega)] at c1
    obtain ⟨r7, -⟩ := leaf_regs hl (l := [(.rdi, .var 22)]) (by decide +kernel)
    ev at c1 r7
    exact .done _ (.inr (C.to hl.2.2 C1 s1 rfl r1 r2 r3 ⟨⟨r4, r5⟩, r6, r7, by omega, c1⟩))
  · obtain ⟨c1, -⟩ := hl.2.1
    have c1 := (congrArg (fun x ↦ CmpOp.eq.apply .W32 x (BitVec.ofNat 64 0)) h4).symm.trans c1
    rw [eq32 (by omega)] at c1
    obtain ⟨r7, r8, r9, r10, r11, -⟩ := leaf_regs hl (l := [(.rdx, .var 22), (.rdi, .bin .add .W64 (.var 21) (.bin .mul .W64 (.var 30) (.lit 8))), (.r8, .bin .add .W64 (.var 28) (.bin .shl .W64 (.var 22) (.lit 5))), (.r9, .lit 0), (.rsi, .un .neg .W64 (.bin .and .W32 (.bin .sub .W32 (.un .trunc .W32 (.var 25)) (.var 22)) (.lit 3)))]) (by decide +kernel)
    have r11 := r11.trans ((congrArg (UnOp.neg.apply .W64) h4).trans nb_neg)
    ev at c1 r7 r8 r9
    rw [← BitVec.ofNat_mul] at r8
    exact .done _ (.inl (C.to hl.2.2 C1 s1 rfl r1 r2 r3 ⟨i, ⟨r4, r5⟩, r6, r7, r9.trans (by word), r8.trans (by word), (r10.trans nb_zero).trans (by rw [Nat.sub_self]), r11, le_rfl, by omega⟩))

/-- **The loop of 4** (877). -/
theorem b4_turn (C : CopB X 877 g (i) (EB4 (rv.getD g default).ptr u.ptr L0.length (gs.getD g default).2.length (i)) u L0 σ' v e gv rv gs st) : Eventually (step1 Host.exe) (fun st' ↦ CopB X 877 g (i + 4) (EB4 (rv.getD g default).ptr u.ptr L0.length (gs.getD g default).2.length (i + 4)) u L0 σ' v e gv rv gs st' ∨ CopB X 890 g (i + 4) (EB1s (rv.getD g default).ptr u.ptr L0.length (gs.getD g default).2.length (i + 4)) u L0 σ' v e gv rv gs st') st := by
  obtain ⟨⟨h14, h15, hbx⟩, hcx, hdx, hsi, hdi, hle, hmod⟩ := C.ext
  obtain ⟨b1, b2, b3, b4⟩ := C.sizes
  obtain ⟨t1, t2, t3, t4⟩ := tl_le (k := 4) (n := (gs.getD g default).2.length) (by decide) (by omega)
  unfold EB4
  generalize tl 4 (gs.getD g default).2.length = w at *
  refine copy_walk (A := copB4T) (K := 4) (pre := [off (rv.getD g default).ptr (32 * i), off u.ptr (8 * (L0.length + i)), u.ptr, BitVec.ofNat 64 (i), BitVec.ofNat 64 ((gs.getD g default).2.length - w), 0, BitVec.ofNat 64 (gs.getD g default).2.length, off gv.ptr (32 * g), off gv.ptr (32 * gs.length), (rv.getD g default).ptr, 0, BitVec.ofNat 64 (L0.length + ((gs.getD g default).2.length - w)), off u.ptr (8 * L0.length), 0, 0, 0, 0, 0, 0, 0, 0]) G C.copy (by omega) (by decide) rfl wCopB4 rfl rfl rfl rfl rfl rfl C.pc rfl
    ⟨C.rax, h15, C.r13, C.r12, h14, hbx, hcx, hdx, hsi, hdi.trans (by ev), trivial⟩ ⟨by ev; rw [← BitVec.ofNat_mul]; word, trivial⟩ ⟨⟨by decide +kernel, fun st1 hl C1 ↦ ?_⟩, ⟨by decide +kernel, fun st1 hl C1 ↦ ?_⟩, trivial⟩
  all_goals
    obtain ⟨r1, r2, r3, r4, r5, -⟩ := leaf_regs hl (l := [(.rax, .var 21), (.r13, .var 26), (.r12, .var 27), (.r14, .var 28), (.r15, .var 25)]) (by decide +kernel)
    obtain ⟨c1, -⟩ := hl.2.1
    ev at r1 r2 r3 r4 r5 c1
    rw [← BitVec.ofNat_add, num_eq (by omega) (by omega)] at c1
  · obtain ⟨r6, r7, r8, r9, r10, -⟩ := leaf_regs hl (l := [(.rbx, .var 30), (.rcx, .bin .add .W64 (.lit 4) (.var 22)), (.rdx, .var 23), (.rsi, .var 31), (.rdi, .ptr 1 128)]) (by decide +kernel)
    ev at r6 r7 r8 r9 r10
    exact .done _ (.inl (C.to hl.2.2 C1.1 C1.2 rfl r1 r2 r3 ⟨⟨r4, r5, r6⟩, r7.trans (by word), r8, r9, r10.trans (by word), by omega, by omega⟩))
  · obtain ⟨r6, r7, -⟩ := leaf_regs hl (l := [(.rcx, .var 30), (.rdx, .var 23)]) (by decide +kernel)
    ev at r6 r7
    exact .done _ (.inr (C.to hl.2.2 C1.1 C1.2 rfl r1 r2 r3 ⟨⟨r4, r5⟩, r6.trans (by word), r7.trans (by word), by omega⟩))

/-- **The loop of 4 begins** (864). -/
theorem b4s_turn (C : CopB X 864 g (i) (EB4s (rv.getD g default).ptr u.ptr L0.length (gs.getD g default).2.length (i)) u L0 σ' v e gv rv gs st) : Eventually (step1 Host.exe) (CopB X 877 g (i) (EB4 (rv.getD g default).ptr u.ptr L0.length (gs.getD g default).2.length (i)) u L0 σ' v e gv rv gs) st := by
  obtain ⟨⟨h14, h15, hbx⟩, hdx, hsi, hlt, hmod⟩ := C.ext
  obtain ⟨b1, b2, b3, b4⟩ := C.sizes
  have B := C.copy.parts.bld
  refine form_walk (A := copB4sT) (vs := [0, 0, u.ptr, BitVec.ofNat 64 (i), 0, 0, BitVec.ofNat 64 (gs.getD g default).2.length, off gv.ptr (32 * g), off gv.ptr (32 * gs.length), (rv.getD g default).ptr, BitVec.ofNat 64 (L0.length), 0, off u.ptr (8 * L0.length), 0, 0]) (rs := []) (bs := []) G (B.kept G) B.body.rbp wCopB4s rfl trivial trivial C.pc rfl ⟨C.rax, h15, C.r13, C.r12, h14, hbx, hdx, hsi, trivial⟩
    trivial trivial trivial (fun _ h ↦ by cases h) rfl rfl ⟨trivial, trivial⟩ B.reach
    ⟨⟨8, [], depth X.c.m0, by omega, .inl ⟨by decide +kernel, fun st1 hl hr1 k1 s1 ↦ ?_⟩⟩, trivial⟩
  obtain ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, -⟩ := leaf_regs hl (l := [(.rax, .var 21), (.r13, .var 26), (.r12, .var 27), (.r14, .var 28), (.r15, .var 25), (.rcx, .var 22), (.rsi, .var 31), (.rdi, .bin .add .W64 (.var 28) (.bin .shl .W64 (.var 22) (.lit 5))), (.rdx, .bin .sub .W64 (.var 25) (.ite (.cmp .eq .W32 (.bin .and .W32 (.un .trunc .W32 (.var 25)) (.lit 3)) (.lit 0)) (.lit 4) (.bin .and .W32 (.un .trunc .W32 (.var 25)) (.lit 3)))), (.rbx, .bin .add .W64 (.bin .sub .W64 (.var 25) (.ite (.cmp .eq .W32 (.bin .and .W32 (.un .trunc .W32 (.var 25)) (.lit 3)) (.lit 0)) (.lit 4) (.bin .and .W32 (.un .trunc .W32 (.var 25)) (.lit 3)))) (.var 29))]) (by decide +kernel)
  obtain ⟨t1, t2, t3, t4⟩ := tl_le (k := 4) (n := (gs.getD g default).2.length) (by decide) (by omega)
  have te := tail_eval (env := copB4sT.envAt X.k (gh X.c [0, 0, u.ptr, BitVec.ofNat 64 (i), 0, 0, BitVec.ofNat 64 (gs.getD g default).2.length, off gv.ptr (32 * g), off gv.ptr (32 * gs.length), (rv.getD g default).ptr, BitVec.ofNat 64 (L0.length), 0, off u.ptr (8 * L0.length), 0, 0]) st.data) (x := .var 25) (n := (gs.getD g default).2.length) (j := 2) rfl (by decide)
  have hs := (congrArg₂ (BinOp.sub.apply .W64) rfl te).trans ((sub64 _ _).trans (num_sub t3 (by omega)))
  have r9 := r9.trans hs
  have r10 := r10.trans ((congrArg₂ (BinOp.add.apply .W64) hs rfl).trans (add64 _ _))
  ev at r1 r2 r3 r4 r5 r6 r7 r8 r10
  exact .done _ (C.to hl.2.2 (C.copy.quiet G s1 k1 hr1) s1 rfl r1 r2 r3 ⟨⟨r4, r5, r10.trans (((BitVec.ofNat_add _ _).symm).trans (num_congr (by rw [show (2 : Nat) ^ 2 = 4 from rfl]; omega)))⟩, r6, r9, r7, r8.trans (by word), by omega, hmod⟩)

/-- **The loop of 16** (829). -/
theorem b16_turn (C : CopB X 829 g (i) (EB16 (rv.getD g default).ptr u.ptr L0.length (gs.getD g default).2.length (i)) u L0 σ' v e gv rv gs st) : Eventually (step1 Host.exe) (fun st' ↦ CopB X 829 g (i + 16) (EB16 (rv.getD g default).ptr u.ptr L0.length (gs.getD g default).2.length (i + 16)) u L0 σ' v e gv rv gs st' ∨ CopB X 864 g (i + 16) (EB4s (rv.getD g default).ptr u.ptr L0.length (gs.getD g default).2.length (i + 16)) u L0 σ' v e gv rv gs st' ∨ CopB X 890 g (i + 16) (EB1s (rv.getD g default).ptr u.ptr L0.length (gs.getD g default).2.length (i + 16)) u L0 σ' v e gv rv gs st') st := by
  obtain ⟨⟨h14, h15, hbx⟩, h10, hdx, hdi, hcx, hsi, h8, h9, hle, hmod⟩ := C.ext
  obtain ⟨b1, b2, b3, b4⟩ := C.sizes
  obtain ⟨t1, t2, t3, t4⟩ := tl_le (k := 16) (n := (gs.getD g default).2.length) (by decide) (by omega)
  unfold EB16
  generalize tl 16 (gs.getD g default).2.length = w at *
  refine copy_walk (A := copB16T) (K := 16) (pre := [off (rv.getD g default).ptr (32 * i), off u.ptr (8 * (L0.length + i)), u.ptr, BitVec.ofNat 64 (i), BitVec.ofNat 64 ((gs.getD g default).2.length - w), BitVec.ofNat 64 (w), BitVec.ofNat 64 (gs.getD g default).2.length, off gv.ptr (32 * g), off gv.ptr (32 * gs.length), (rv.getD g default).ptr, BitVec.ofNat 64 (L0.length), BitVec.ofNat 64 (L0.length + ((gs.getD g default).2.length - w)), off u.ptr (8 * L0.length), off u.ptr (8 * L0.length + 96), 0, 0, 0, 0, 0, 0, 0]) G C.copy (by omega) (by decide) rfl wCopB16 rfl rfl rfl rfl rfl rfl C.pc rfl
    ⟨C.rax, h15, C.r13, C.r12, h14, hbx, h10, hdx, hdi, hcx, hsi, h8, h9.trans (by ev; word), trivial⟩ ⟨by ev; rw [← BitVec.ofNat_mul]; word, trivial⟩ ⟨⟨by decide +kernel, fun st1 hl C1 ↦ ?_⟩, ⟨by decide +kernel, fun st1 hl C1 ↦ ?_⟩, ⟨by decide +kernel, fun st1 hl C1 ↦ ?_⟩, trivial⟩
  all_goals
    obtain ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, -⟩ := leaf_regs hl (l := [(.rax, .var 21), (.r13, .var 26), (.r12, .var 27), (.r14, .var 28), (.r15, .var 25), (.rbx, .var 29), (.r10, .bin .add .W64 (.lit 16) (.var 22)), (.rdx, .var 23), (.rdi, .var 24), (.rcx, .var 30), (.rsi, .var 31), (.r8, .var 32)]) (by decide +kernel)
    ev at r1 r2 r3 r4 r5 r6 r7 r8 r9 r10 r11 r12
  · obtain ⟨r13, -⟩ := leaf_regs hl (l := [(.r9, .ptr 1 896)]) (by decide +kernel)
    obtain ⟨c1, -⟩ := hl.2.1
    ev at r13 c1
    rw [← BitVec.ofNat_add, num_eq (by omega) (by omega)] at c1
    exact .done _ (.inl (C.to hl.2.2 C1.1 C1.2 rfl r1 r2 r3 ⟨⟨r4, r5, r6⟩, r7.trans (by word), r8, r9, r10, r11, r12, r13.trans (by word), by omega, by omega⟩))
  all_goals
    obtain ⟨c2, c1, -⟩ := hl.2.1
    have c2 := (ult32 (a := w) (b := 5) (by omega) (by decide)).symm.trans c2
    ev at c1 c2
    rw [← BitVec.ofNat_add, num_eq (by omega) (by omega)] at c1
  · exact .done _ (.inr (.inr (C.to hl.2.2 C1.1 C1.2 rfl r1 r2 r3 ⟨⟨r4, r5⟩, r10.trans (by word), r8.trans (by word), by omega⟩)))
  · exact .done _ (.inr (.inl (C.to hl.2.2 C1.1 C1.2 rfl r1 r2 r3 ⟨⟨r4, r5, r6⟩, r8.trans (by word), r11, by omega, by omega⟩)))

/-- **Few columns** (807). -/
theorem bf_turn (C : CopB X 807 g (0) (EBs (rv.getD g default).ptr u.ptr L0.length (gs.getD g default).2.length (0)) u L0 σ' v e gv rv gs st) : Eventually (step1 Host.exe) (CopB X 890 g (0) (EB1s (rv.getD g default).ptr u.ptr L0.length (gs.getD g default).2.length (0)) u L0 σ' v e gv rv gs) st := by
  obtain ⟨h14, h15, hbx, hpos⟩ := C.ext
  obtain ⟨b1, b2, b3, b4⟩ := C.sizes
  have B := C.copy.parts.bld
  refine form_walk (A := copBfT) (vs := [0, 0, u.ptr, 0, 0, 0, BitVec.ofNat 64 (gs.getD g default).2.length, off gv.ptr (32 * g), off gv.ptr (32 * gs.length), (rv.getD g default).ptr, BitVec.ofNat 64 (L0.length), 0, 0, 0, 0]) (rs := []) (bs := []) G (B.kept G) B.body.rbp wCopBf rfl trivial trivial C.pc rfl ⟨C.rax, h15, C.r13, C.r12, h14, hbx, trivial⟩
    trivial trivial trivial (fun _ h ↦ by cases h) rfl rfl ⟨trivial, trivial⟩ B.reach
    ⟨⟨8, [], depth X.c.m0, by omega, .inl ⟨by decide +kernel, fun st1 hl hr1 k1 s1 ↦ ?_⟩⟩, trivial⟩
  obtain ⟨r1, r2, r3, r4, r5, r6, r7, -⟩ := leaf_regs hl (l := [(.rax, .var 21), (.r13, .var 26), (.r12, .var 27), (.r14, .var 28), (.r15, .var 25), (.rcx, .var 29), (.rdx, .lit 0)]) (by decide +kernel)
  ev at r1 r2 r3 r4 r5 r6
  exact .done _ (C.to hl.2.2 (C.copy.quiet G s1 k1 hr1) s1 rfl r1 r2 r3 ⟨⟨r4, r5⟩, r6, r7, hpos⟩)

/-- **Five columns or more** (795). -/
theorem b_turn (h5 : 5 ≤ (gs.getD g default).2.length) (C : CopB X 795 g (0) (EBs (rv.getD g default).ptr u.ptr L0.length (gs.getD g default).2.length (0)) u L0 σ' v e gv rv gs st) : Eventually (step1 Host.exe) (fun st' ↦ CopB X 829 g (0) (EB16 (rv.getD g default).ptr u.ptr L0.length (gs.getD g default).2.length (0)) u L0 σ' v e gv rv gs st' ∨ CopB X 864 g (0) (EB4s (rv.getD g default).ptr u.ptr L0.length (gs.getD g default).2.length (0)) u L0 σ' v e gv rv gs st' ∨ CopB X 807 g (0) (EBs (rv.getD g default).ptr u.ptr L0.length (gs.getD g default).2.length (0)) u L0 σ' v e gv rv gs st') st := by
  obtain ⟨h14, h15, hbx, hpos⟩ := C.ext
  obtain ⟨b1, b2, b3, b4⟩ := C.sizes
  have B := C.copy.parts.bld
  refine form_walk (A := copBT) (vs := [0, 0, u.ptr, 0, 0, 0, BitVec.ofNat 64 ((gs.getD g default).2.length), off gv.ptr (32 * g), off gv.ptr (32 * gs.length), (rv.getD g default).ptr, BitVec.ofNat 64 (L0.length), 0, 0, 0, 0]) (rs := []) (bs := []) G (B.kept G) B.body.rbp wCopB rfl trivial trivial C.pc rfl ⟨C.rax, h15, C.r13, C.r12, h14, hbx, trivial⟩
    trivial trivial trivial (fun _ h ↦ by cases h) rfl rfl ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩ B.reach
    ⟨⟨8, [], depth X.c.m0, by omega, .inl ⟨by decide +kernel, fun st1 hl hr1 k1 s1 ↦ ?_⟩⟩, ⟨8, [], depth X.c.m0, by omega, .inl ⟨by decide +kernel, fun st1 hl hr1 k1 s1 ↦ ?_⟩⟩, ⟨8, [], depth X.c.m0, by omega, .inl ⟨by decide +kernel, fun st1 hl hr1 k1 s1 ↦ ?_⟩⟩, ⟨8, [], depth X.c.m0, by omega, .inl ⟨by decide +kernel, fun st1 hl hr1 k1 s1 ↦ ?_⟩⟩, ⟨8, [], depth X.c.m0, by omega, .inl ⟨by decide +kernel, fun st1 hl hr1 k1 s1 ↦ ?_⟩⟩, trivial⟩
  all_goals
    obtain ⟨r1, r2, r3, r4, r5, r6, r7, -⟩ := leaf_regs hl (l := [(.rax, .var 21), (.r13, .var 26), (.r12, .var 27), (.r14, .var 28), (.r15, .var 25), (.rbx, .var 29), (.rsi, .bin .add .W64 (.var 21) (.bin .mul .W64 (.var 29) (.lit 8)))]) (by decide +kernel)
    have C1 := C.copy.quiet G s1 k1 hr1
    ev at r1 r2 r3 r4 r5 r6 r7
    rw [← BitVec.ofNat_mul] at r7
  rotate_left 4
  · exact .done _ (.inr (.inr (C.to hl.2.2 C1 s1 rfl r1 r2 r3 ⟨r4, r5, r6, hpos⟩)))
  all_goals
    obtain ⟨c1, -⟩ := hl.2.1
    ev at c1
    rw [ofNat_word (by omega), show (17#64 : BitVec 64).toNat = 17 from rfl] at c1
  all_goals first
    | obtain ⟨r8, -⟩ := leaf_regs hl (l := [(.rdx, .lit 0)]) (by decide +kernel)
      exact .done _ (.inr (.inl (C.to hl.2.2 C1 s1 rfl r1 r2 r3 ⟨⟨r4, r5, r6⟩, r8, r7.trans (by word), by omega, rfl⟩)))
    | obtain ⟨t1, t2, t3, t4⟩ := tl_le (k := 16) (n := (gs.getD g default).2.length) (by decide) (by omega)
      have te := tail_eval (env := copBT.envAt X.k (gh X.c [0, 0, u.ptr, 0, 0, 0, BitVec.ofNat 64 ((gs.getD g default).2.length), off gv.ptr (32 * g), off gv.ptr (32 * gs.length), (rv.getD g default).ptr, BitVec.ofNat 64 (L0.length), 0, 0, 0, 0]) st.data) (x := .var 25) (n := (gs.getD g default).2.length) (j := 4) rfl (by decide)
      have hs := (congrArg₂ (BinOp.sub.apply .W64) rfl te).trans ((sub64 _ _).trans (num_sub t3 (by omega)))
      obtain ⟨r8, r9, r10, r11, r12, r13, -⟩ := leaf_regs hl (l := [(.r10, .lit 0), (.rdx, .bin .sub .W64 (.var 25) (.ite (.cmp .eq .W32 (.bin .and .W32 (.un .trunc .W32 (.var 25)) (.lit 15)) (.lit 0)) (.lit 16) (.bin .and .W32 (.un .trunc .W32 (.var 25)) (.lit 15)))), (.rdi, (.ite (.cmp .eq .W32 (.bin .and .W32 (.un .trunc .W32 (.var 25)) (.lit 15)) (.lit 0)) (.lit 16) (.bin .and .W32 (.un .trunc .W32 (.var 25)) (.lit 15)))), (.rcx, .bin .add .W64 (.var 29) (.bin .sub .W64 (.var 25) (.ite (.cmp .eq .W32 (.bin .and .W32 (.un .trunc .W32 (.var 25)) (.lit 15)) (.lit 0)) (.lit 16) (.bin .and .W32 (.un .trunc .W32 (.var 25)) (.lit 15))))),
        (.r8, .bin .add .W64 (.lit 96) (.bin .add .W64 (.var 21) (.bin .mul .W64 (.var 29) (.lit 8)))), (.r9, .bin .add .W64 (.var 28) (.lit 384))]) (by decide +kernel)
      have r11 := r11.trans ((congrArg₂ (BinOp.add.apply .W64) rfl hs).trans (add64 _ _))
      ev at r12 r13 r11
      rw [← BitVec.ofNat_mul] at r12
      refine .done _ (.inl (C.to hl.2.2 C1 s1 rfl r1 r2 r3 ⟨⟨r4, r5, r6⟩, r8, r9.trans hs, r10.trans te, r11.trans (by word), r7.trans (by word), r12.trans (by word), r13.trans (by word), by omega, rfl⟩))

/-! ## The loops -/

theorem bzs_loop (C : CopB X 923 g i (EBzs (rv.getD g default).ptr u.ptr L0.length (gs.getD g default).2.length i) u L0 σ' v e gv rv gs st) : Eventually (step1 Host.exe) (Right X g u L0 σ' v e gv rv gs) st :=
  (bzs_turn G C).bind fun st1 C1 ↦ loop_down (Inv := fun n st ↦ ∃ i, n = (gs.getD g default).2.length - i ∧ CopB X 932 g i (EBz (rv.getD g default).ptr u.ptr L0.length (gs.getD g default).2.length i) u L0 σ' v e gv rv gs st)
    (fun n st ⟨i, hn, C⟩ ↦ (bz_turn G C).mono fun _ hx ↦ hx.imp (fun C2 ↦ ⟨(gs.getD g default).2.length - (i + 4), by obtain ⟨c, -, -, -, -, -, -, -, h, -⟩ := C.ext; omega, i + 4, rfl, C2⟩) id) _ st1 ⟨i, rfl, C1⟩

theorem b1s_loop (C : CopB X 890 g i (EB1s (rv.getD g default).ptr u.ptr L0.length (gs.getD g default).2.length i) u L0 σ' v e gv rv gs st) : Eventually (step1 Host.exe) (Right X g u L0 σ' v e gv rv gs) st := by
  refine (b1s_turn G C).bind fun st1 hx ↦ hx.elim (fun C1 ↦ ?_) (bzs_loop G)
  exact (loop_down (Inv := fun n st ↦ ∃ i, n = (gs.getD g default).2.length - i ∧ CopB X 901 g i (EB1 (rv.getD g default).ptr u.ptr L0.length (gs.getD g default).2.length i) u L0 σ' v e gv rv gs st)
    (Q := fun st ↦ (∃ i, CopB X 923 g i (EBzs (rv.getD g default).ptr u.ptr L0.length (gs.getD g default).2.length i) u L0 σ' v e gv rv gs st) ∨ Right X g u L0 σ' v e gv rv gs st)
    (fun n st ⟨i, hn, C⟩ ↦ (b1_turn G C).mono fun _ hx ↦ hx.imp (fun C2 ↦ ⟨(gs.getD g default).2.length - (i + 1), by obtain ⟨c, -, -, -, -, -, -, -, h1, h⟩ := C.ext; omega, i + 1, rfl, C2⟩) fun h ↦ h.imp_left fun h ↦ ⟨_, h⟩) _ st1 ⟨i, rfl, C1⟩).bind
    fun _ hx ↦ hx.elim (fun ⟨_, C2⟩ ↦ bzs_loop G C2) fun h ↦ .done _ h

theorem b4s_loop (C : CopB X 864 g i (EB4s (rv.getD g default).ptr u.ptr L0.length (gs.getD g default).2.length i) u L0 σ' v e gv rv gs st) : Eventually (step1 Host.exe) (Right X g u L0 σ' v e gv rv gs) st :=
  (b4s_turn G C).bind fun st1 C1 ↦ (loop_down (Inv := fun n st ↦ ∃ i, n = (gs.getD g default).2.length - i ∧ CopB X 877 g i (EB4 (rv.getD g default).ptr u.ptr L0.length (gs.getD g default).2.length i) u L0 σ' v e gv rv gs st) (Q := fun st ↦ ∃ i, CopB X 890 g i (EB1s (rv.getD g default).ptr u.ptr L0.length (gs.getD g default).2.length i) u L0 σ' v e gv rv gs st)
    (fun n st ⟨i, hn, C⟩ ↦ (b4_turn G C).mono fun _ hx ↦ hx.imp (fun C2 ↦ ⟨(gs.getD g default).2.length - (i + 4), by have := C.ext.2.2.2.2.2.1; omega, i + 4, rfl, C2⟩) fun h ↦ ⟨_, h⟩) _ st1 ⟨i, rfl, C1⟩).bind fun _ ⟨_, C2⟩ ↦ b1s_loop G C2

theorem b16_loop (C : CopB X 829 g i (EB16 (rv.getD g default).ptr u.ptr L0.length (gs.getD g default).2.length i) u L0 σ' v e gv rv gs st) : Eventually (step1 Host.exe) (Right X g u L0 σ' v e gv rv gs) st :=
  (loop_down (Inv := fun n st ↦ ∃ i, n = (gs.getD g default).2.length - i ∧ CopB X 829 g i (EB16 (rv.getD g default).ptr u.ptr L0.length (gs.getD g default).2.length i) u L0 σ' v e gv rv gs st)
    (Q := fun st ↦ (∃ i, CopB X 864 g i (EB4s (rv.getD g default).ptr u.ptr L0.length (gs.getD g default).2.length i) u L0 σ' v e gv rv gs st) ∨ ∃ i, CopB X 890 g i (EB1s (rv.getD g default).ptr u.ptr L0.length (gs.getD g default).2.length i) u L0 σ' v e gv rv gs st)
    (fun n st ⟨i, hn, C⟩ ↦ (b16_turn G C).mono fun _ hx ↦ hx.imp (fun C2 ↦ ⟨(gs.getD g default).2.length - (i + 16), by have := C.ext.2.2.2.2.2.2.2.2.1; omega, i + 16, rfl, C2⟩) fun h ↦ h.imp (fun h ↦ ⟨_, h⟩) fun h ↦ ⟨_, h⟩) _ st ⟨i, rfl, C⟩).bind
    fun _ hx ↦ hx.elim (fun ⟨_, h⟩ ↦ b4s_loop G h) fun ⟨_, h⟩ ↦ b1s_loop G h

/-- **Few columns** (807 to 767). -/
public theorem right_few (C : CopB X 807 g 0 (EBs (rv.getD g default).ptr u.ptr L0.length (gs.getD g default).2.length 0) u L0 σ' v e gv rv gs st) : Eventually (step1 Host.exe) (Right X g u L0 σ' v e gv rv gs) st := (bf_turn G C).bind fun _ h ↦ b1s_loop G h

/-- **Five or more** (795 to 767). -/
public theorem right_many (h5 : 5 ≤ (gs.getD g default).2.length) (C : CopB X 795 g 0 (EBs (rv.getD g default).ptr u.ptr L0.length (gs.getD g default).2.length 0) u L0 σ' v e gv rv gs st) : Eventually (step1 Host.exe) (Right X g u L0 σ' v e gv rv gs) st :=
  (b_turn G h5 C).bind fun _ h ↦ h.elim (b16_loop G) fun h ↦ h.elim (b4s_loop G) (right_few G)

#guard_axioms right_few
#guard_axioms right_many

end

end ProverAsm.Bus.X64.Table.Prove.Form
