module

public import ProverAsm.Bus.X64.Table.Prove.Form.Sort
public import ProverAsm.Bus.X64.Table.Prove.Form.DupWalks
import all ProverAsm.Bus.X64.Table.Prove.Form.DupWalks
import all ProverAsm.Bus.X64.Table.Prove.Form.CopyWalks
import ProverAsm.Bus.X64.Table.Prove.Form.Eight
import ProverAsm.Bus.X64.Kit
import ProverAsm.Bus.X64.BodyKit.Ev
import ProverAsm.Runtime.X64.Reach
import ProverAsm.Heavy

/-!
# The repeats among the sorted columns go (1058 to 969)

The code looks for the first repeat (1064). From there on it has `w + 1` columns kept, `r` read, and takes two a turn (1156 to 1152); one alone before, if the number is odd (1135). `dup_part`: from `Sorted` to the list without its repeats. `used_part`: all of the list `used`, from `GroupsDone` on.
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


/-- The registers that the loops keep, with RCX. -/
def EDu (u : VecHdr) (n w : Nat) (m : MachineData) : Prop := reg m .rax = BitVec.ofNat 64 n ∧ reg m .rdx = u.ptr ∧ reg m .rcx = BitVec.ofNat 64 (w + 1)

/-- The code's test of the last bit of `a - b`. -/
theorem odd32 {a b : Nat} (h : b ≤ a) : CmpOp.eq.apply .W8 (BinOp.and.apply .W8 (BinOp.sub.apply .W32 (UnOp.trunc.apply .W32 (BitVec.ofNat 64 a)) (BitVec.ofNat 64 b)) (BitVec.ofNat 64 1)) (BitVec.ofNat 64 0) = decide ((a - b) % 2 = 0) := by
  have e : BinOp.sub.apply .W32 (UnOp.trunc.apply .W32 (BitVec.ofNat 64 a)) (BitVec.ofNat 64 b) = BitVec.ofNat 64 ((a - b) % 2 ^ 32) := by
    apply BitVec.eq_of_toNat_eq
    show (BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.ofNat 64 a))) - BitVec.setWidth 32 (BitVec.ofNat 64 b))).toNat = _
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_sub]
    omega
  rw [e, even8]
  exact decide_eq_decide.mpr (by omega)

section
variable [Host] {X : Ctx} {σ' : RtState} {st : MachineState} {u v e gv : VecHdr} {rv : List VecHdr} {gs : List (Nat × Lin)} {S M : List Nat} {w r : Nat}

variable (G : Good X) (hS : ∀ i, S.getD i 0 < 2 ^ 52)
include G hS

omit [Host] G in
theorem Dup.small (h : Dup S (w + 1) r M) : M.getD w 0 < 2 ^ 52 := by
  have : M.getD w 0 = S.getD (r - 1) 0 := h.last
  rw [this]; exact hS _

omit [Host] G in
theorem Dup.small' (h : Dup S (w + 1) r M) {i : Nat} (hi : r ≤ i) (hl : i < M.length) : M.getD i 0 < 2 ^ 52 := by
  have hl : i < S.length := by rw [← h.1]; exact hl
  rw [h.get hi hl, ← getD_eq' hl]; exact hS _

/-- The list is done. -/
abbrev DupDone (X : Ctx) (S : List Nat) (v e gv : VecHdr) (rv : List VecHdr) (gs : List (Nat × Lin)) (st : MachineState) : Prop := ∃ σ' u, Lst X 969 (fun _ ↦ True) u (dedupSorted S) σ' v e gv rv gs st

/-- **The `Vec`'s length is set** (1149). -/
theorem dup11_turn (C : Lst X 1149 (EDu u M.length w) u (M) σ' v e gv rv gs st) (hD : Dup S (w + 1) S.length M) : Eventually (step1 Host.exe) (DupDone X S v e gv rv gs) st := by
  obtain ⟨hax, hdx, hcx⟩ := C.ext
  have hsz := C.sizes
  have B := C.parts.bld
  obtain ⟨e1, e2⟩ := hD.all
  have hw : w + 1 ≤ M.length := by have := hD.2.2.2.2.1; rw [← hD.1] at this; exact this
  refine form_walk (A := dup11T) (vs := [0, BitVec.ofNat 64 (M.length), u.ptr, BitVec.ofNat 64 (w + 1), 0, 0, 0, 0, 0, 0, 0, reg X.c.m0 .r8, X.P.tables]) (rs := []) (bs := []) G (B.kept G) B.body.rbp wDup11 rfl trivial trivial C.pc rfl ⟨C.r14, C.r15, hax, hdx, hcx, trivial⟩ trivial trivial trivial (fun _ h ↦ by cases h) rfl rfl ⟨trivial, trivial⟩ B.reach
    ⟨⟨8, [(720, 728)], depth X.c.m0, by omega, .inl ⟨by decide +kernel, fun st1 hl hr1 k1 s1 ↦ ?_⟩⟩, trivial⟩
  obtain ⟨r1, r2, -⟩ := leaf_regs hl (l := [(.r14, .var 30), (.r15, .var 31)]) (by decide +kernel)
  obtain ⟨w1, -⟩ := leaf_fws G.H rfl hl (l := [(720, .var 22)]) (by decide +kernel)
  ev at r1 r2 w1
  rw [ofNat_word (by omega)] at w1
  have hb : Buf st1.data.dmem u 1 oneR (dedupSorted S ++ M.drop (w + 1)) := e1 ▸ C.buf.same fun b hx ↦ s1.blocks.same (by simp only [List.mem_append]; tauto) le_rfl
  exact .done _ ⟨σ', u, hl.2.2, C.parts.quiet G s1 k1 hr1, C.hdr.stay s1, hb.head, e2 ▸ w1, r1, r2, trivial⟩

/-- What two columns come to: `r` read. -/
def DupMore (X : Ctx) (S : List Nat) (r : Nat) (u v e gv : VecHdr) (rv : List VecHdr) (gs : List (Nat × Lin)) (σ' : RtState) (st : MachineState) : Prop :=
  ∃ w M, Lst X 1156 (fun m ↦ EDu u M.length w m ∧ reg m .rsi = BitVec.ofNat 64 (r)) u (M) σ' v e gv rv gs st ∧ Dup S (w + 1) r M ∧ w + 1 < r ∧ r + 2 ≤ S.length ∧ (S.length - r) % 2 = 0

/-- **Are there two more?** (1152). -/
theorem dup10_turn (C : Lst X 1152 (fun m ↦ EDu u M.length w m ∧ reg m .rsi = BitVec.ofNat 64 (r)) u (M) σ' v e gv rv gs st) (hD : Dup S (w + 1) (r + 2) M) (hw : w + 1 < r + 2) (h2 : (S.length - r) % 2 = 0) :
    Eventually (step1 Host.exe) (fun st' ↦ DupMore X S (r + 2) u v e gv rv gs σ' st' ∨ DupDone X S v e gv rv gs st') st := by
  obtain ⟨⟨hax, hdx, hcx⟩, hsi⟩ := C.ext
  have hsz := C.sizes
  have hl0 := hD.1
  have hr0 := hD.2.2.2.2.2
  refine lst_walk (A := dup10T) (vs := [0, BitVec.ofNat 64 (M.length), u.ptr, BitVec.ofNat 64 (w + 1), BitVec.ofNat 64 (r), 0, 0, 0, 0, 0, 0, reg X.c.m0 .r8, X.P.tables]) (rs := []) G C wDup10 rfl trivial trivial rfl rfl rfl rfl ⟨hax, hdx, hcx, hsi, trivial⟩ trivial rfl trivial rfl rfl ⟨trivial, trivial, trivial⟩
    ⟨.inl ⟨by decide +kernel, fun st1 hl mk ↦ ?_⟩, .inl ⟨by decide +kernel, fun st1 hl mk ↦ ?_⟩, trivial⟩
  all_goals
    obtain ⟨c1, -⟩ := hl.2.1
    obtain ⟨r1, r2, r3, -⟩ := leaf_regs hl (l := [(.rax, .var 20), (.rdx, .var 21), (.rcx, .var 22)]) (by decide +kernel)
    ev at c1 r1 r2 r3
    rw [← BitVec.ofNat_add, num_eq (by omega) (by omega)] at c1
  · exact (dup11_turn G hS (mk hl.2.2 ⟨r1, r2, r3⟩) (by rw [show S.length = r + 2 by omega]; exact hD)).mono fun _ h ↦ .inr h
  · obtain ⟨r4, -⟩ := leaf_regs hl (l := [(.rsi, .bin .add .W64 (.lit 2) (.var 23))]) (by decide +kernel)
    ev at r4
    exact .done _ (.inl ⟨w, M, mk hl.2.2 ⟨⟨r1, r2, r3⟩, r4.trans (by word)⟩, hD, hw, by omega, by omega⟩)

/-- **The second of two is kept** (1170). -/
theorem dup9_turn (C : Lst X 1170 (fun m ↦ (EDu u M.length w m ∧ reg m .rsi = BitVec.ofNat 64 (r)) ∧ reg m .rdi = BitVec.ofNat 64 (M.getD (r + 1) 0)) u (M) σ' v e gv rv gs st) (hD : Dup S (w + 1) (r + 1) M) (hr : r + 1 < S.length) (hne : M.getD (r + 1) 0 ≠ M.getD w 0) (hw : w + 1 < r + 1) (h2 : (S.length - r) % 2 = 0) :
    Eventually (step1 Host.exe) (fun st' ↦ DupMore X S (r + 2) u v e gv rv gs σ' st' ∨ DupDone X S v e gv rv gs st') st := by
  obtain ⟨⟨⟨hax, hdx, hcx⟩, hsi⟩, hdi⟩ := C.ext
  have hsz := C.sizes
  have hl0 := hD.1
  refine lst_walk (A := dup9T) (vs := [at8 u (w + 1), BitVec.ofNat 64 (M.length), u.ptr, BitVec.ofNat 64 (w + 1), BitVec.ofNat 64 (r), 0, BitVec.ofNat 64 (M.getD (r + 1) 0), 0, 0, 0, 0, reg X.c.m0 .r8, X.P.tables]) (rs := [(at8 u (w + 1), 8)]) G C wDup9 rfl ⟨⟨w + 1, 1, rfl, by decide, by omega⟩, trivial⟩ ⟨trivial, trivial⟩ rfl rfl rfl rfl ⟨hax, hdx, hcx, hsi, hdi, trivial⟩ trivial rfl ⟨by ev; rw [← BitVec.ofNat_mul]; word, trivial⟩ rfl rfl ⟨trivial, trivial⟩
    ⟨.inr (.inl ⟨w + 1, 1, 0, M.getD (r + 1) 0, .var 25, rfl, by omega, by decide, by decide +kernel, rfl, fun st1 hl mk ↦ ?_⟩), trivial⟩
  obtain ⟨r1, r2, r3, r4, -⟩ := leaf_regs hl (l := [(.rax, .var 20), (.rdx, .var 21), (.rcx, .bin .add .W64 (.var 22) (.lit 1)), (.rsi, .var 23)]) (by decide +kernel)
  ev at r1 r2 r3 r4
  exact dup10_turn G hS (mk hl.2.2 (by rw [List.length_set]; exact ⟨⟨r1, r2, r3.trans (by word)⟩, r4⟩)) (hD.fresh hr hne rfl) (by omega) h2

/-- **The second of two** (1167). -/
theorem dup7_turn (C : Lst X 1167 (fun m ↦ EDu u M.length w m ∧ reg m .rsi = BitVec.ofNat 64 (r)) u (M) σ' v e gv rv gs st) (hD : Dup S (w + 1) (r + 1) M) (hr : r + 1 < S.length) (hw : w + 1 < r + 1) (h2 : (S.length - r) % 2 = 0) :
    Eventually (step1 Host.exe) (fun st' ↦ DupMore X S (r + 2) u v e gv rv gs σ' st' ∨ DupDone X S v e gv rv gs st') st := by
  obtain ⟨⟨hax, hdx, hcx⟩, hsi⟩ := C.ext
  have hsz := C.sizes
  have hl0 := hD.1
  have b1 := hD.small hS
  have b2 := hD.small' hS (i := r + 1) le_rfl (by omega)
  refine lst_walk (A := dup7T) (vs := [at8 u w, BitVec.ofNat 64 (M.length), u.ptr, BitVec.ofNat 64 (w + 1), BitVec.ofNat 64 (r), BitVec.ofNat 64 (M.getD w 0), BitVec.ofNat 64 (M.getD (r + 1) 0), at8 u (r + 1), 0, 0, 0, reg X.c.m0 .r8, X.P.tables]) (rs := [(at8 u w, 8), (at8 u (r + 1), 8)]) G C wDup7 rfl ⟨⟨w, 1, rfl, by decide, by omega⟩, ⟨r + 1, 1, rfl, by decide, by omega⟩, trivial⟩ ⟨⟨.inl (by decide), trivial⟩, trivial, trivial⟩ rfl rfl rfl rfl ⟨hax, hdx, hcx, hsi, trivial⟩ ⟨C.word (a := w) (b := 0) (by omega) rfl, C.word (a := r + 1) (b := 0) (by omega) rfl, trivial⟩ rfl ⟨by ev; rw [← BitVec.ofNat_mul]; word, by ev; rw [← BitVec.ofNat_mul]; exact (add_num.symm.trans (BitVec.add_comm _ _)).symm.trans ((off_congr (by omega)).trans (back8 (p := u.ptr) (a := 8 * r)).symm), trivial⟩ rfl rfl ⟨trivial, trivial, trivial⟩
    ⟨.inl ⟨by decide +kernel, fun st1 hl mk ↦ ?_⟩, .inl ⟨by decide +kernel, fun st1 hl mk ↦ ?_⟩, trivial⟩
  all_goals
    obtain ⟨c1, -⟩ := hl.2.1
    obtain ⟨r1, r2, r3, r4, -⟩ := leaf_regs hl (l := [(.rax, .var 20), (.rdx, .var 21), (.rcx, .var 22), (.rsi, .var 23)]) (by decide +kernel)
    ev at c1 r1 r2 r3 r4
    rw [num_eq (by omega) (by omega)] at c1
  · exact dup10_turn G hS (mk hl.2.2 ⟨⟨r1, r2, r3⟩, r4⟩) (hD.same hr c1) (by omega) h2
  · obtain ⟨r5, -⟩ := leaf_regs hl (l := [(.rdi, .var 25)]) (by decide +kernel)
    ev at r5
    exact dup9_turn G hS (mk hl.2.2 ⟨⟨⟨r1, r2, r3⟩, r4⟩, r5⟩) hD hr c1 hw h2

/-- **The second of two** (1160). -/
theorem dup8_turn (C : Lst X 1160 (fun m ↦ EDu u M.length w m ∧ reg m .rsi = BitVec.ofNat 64 (r)) u (M) σ' v e gv rv gs st) (hD : Dup S (w + 1) (r + 1) M) (hr : r + 1 < S.length) (hw : w + 1 < r + 1) (h2 : (S.length - r) % 2 = 0) :
    Eventually (step1 Host.exe) (fun st' ↦ DupMore X S (r + 2) u v e gv rv gs σ' st' ∨ DupDone X S v e gv rv gs st') st := by
  obtain ⟨⟨hax, hdx, hcx⟩, hsi⟩ := C.ext
  have hsz := C.sizes
  have hl0 := hD.1
  have b1 := hD.small hS
  have b2 := hD.small' hS (i := r + 1) le_rfl (by omega)
  refine lst_walk (A := dup8T) (vs := [at8 u w, BitVec.ofNat 64 (M.length), u.ptr, BitVec.ofNat 64 (w + 1), BitVec.ofNat 64 (r), BitVec.ofNat 64 (M.getD w 0), BitVec.ofNat 64 (M.getD (r + 1) 0), at8 u (r + 1), 0, 0, 0, reg X.c.m0 .r8, X.P.tables]) (rs := [(at8 u w, 8), (at8 u (r + 1), 8)]) G C wDup8 rfl ⟨⟨w, 1, rfl, by decide, by omega⟩, ⟨r + 1, 1, rfl, by decide, by omega⟩, trivial⟩ ⟨⟨.inl (by decide), trivial⟩, trivial, trivial⟩ rfl rfl rfl rfl ⟨hax, hdx, hcx, hsi, trivial⟩ ⟨C.word (a := w) (b := 0) (by omega) rfl, C.word (a := r + 1) (b := 0) (by omega) rfl, trivial⟩ rfl ⟨by ev; rw [← BitVec.ofNat_mul]; word, by ev; rw [← BitVec.ofNat_mul]; exact (add_num.symm.trans (BitVec.add_comm _ _)).symm.trans ((off_congr (by omega)).trans (back8 (p := u.ptr) (a := 8 * r)).symm), trivial⟩ rfl rfl ⟨trivial, trivial, trivial⟩
    ⟨.inl ⟨by decide +kernel, fun st1 hl mk ↦ ?_⟩, .inl ⟨by decide +kernel, fun st1 hl mk ↦ ?_⟩, trivial⟩
  all_goals
    obtain ⟨c1, -⟩ := hl.2.1
    obtain ⟨r1, r2, r3, r4, -⟩ := leaf_regs hl (l := [(.rax, .var 20), (.rdx, .var 21), (.rcx, .var 22), (.rsi, .var 23)]) (by decide +kernel)
    ev at c1 r1 r2 r3 r4
    rw [num_eq (by omega) (by omega)] at c1
  · exact dup10_turn G hS (mk hl.2.2 ⟨⟨r1, r2, r3⟩, r4⟩) (hD.same hr c1) (by omega) h2
  · obtain ⟨r5, -⟩ := leaf_regs hl (l := [(.rdi, .var 25)]) (by decide +kernel)
    ev at r5
    exact dup9_turn G hS (mk hl.2.2 ⟨⟨⟨r1, r2, r3⟩, r4⟩, r5⟩) hD hr c1 hw h2

/-- **The first of two is kept** (1164). -/
theorem dup6_turn (C : Lst X 1164 (fun m ↦ (EDu u M.length w m ∧ reg m .rsi = BitVec.ofNat 64 (r)) ∧ reg m .rdi = BitVec.ofNat 64 (M.getD r 0)) u (M) σ' v e gv rv gs st) (hD : Dup S (w + 1) r M) (hr : r + 1 < S.length) (hne : M.getD r 0 ≠ M.getD w 0) (hw : w + 1 < r) (h2 : (S.length - r) % 2 = 0) :
    Eventually (step1 Host.exe) (fun st' ↦ DupMore X S (r + 2) u v e gv rv gs σ' st' ∨ DupDone X S v e gv rv gs st') st := by
  obtain ⟨⟨⟨hax, hdx, hcx⟩, hsi⟩, hdi⟩ := C.ext
  have hsz := C.sizes
  have hl0 := hD.1
  refine lst_walk (A := dup6T) (vs := [at8 u (w + 1), BitVec.ofNat 64 (M.length), u.ptr, BitVec.ofNat 64 (w + 1), BitVec.ofNat 64 (r), 0, BitVec.ofNat 64 (M.getD r 0), 0, 0, 0, 0, reg X.c.m0 .r8, X.P.tables]) (rs := [(at8 u (w + 1), 8)]) G C wDup6 rfl ⟨⟨w + 1, 1, rfl, by decide, by omega⟩, trivial⟩ ⟨trivial, trivial⟩ rfl rfl rfl rfl ⟨hax, hdx, hcx, hsi, hdi, trivial⟩ trivial rfl ⟨by ev; rw [← BitVec.ofNat_mul]; word, trivial⟩ rfl rfl ⟨trivial, trivial⟩
    ⟨.inr (.inl ⟨w + 1, 1, 0, M.getD r 0, .var 25, rfl, by omega, by decide, by decide +kernel, rfl, fun st1 hl mk ↦ ?_⟩), trivial⟩
  obtain ⟨r1, r2, r3, r4, -⟩ := leaf_regs hl (l := [(.rax, .var 20), (.rdx, .var 21), (.rcx, .bin .add .W64 (.var 22) (.lit 1)), (.rsi, .var 23)]) (by decide +kernel)
  ev at r1 r2 r3 r4
  exact dup7_turn G hS (mk hl.2.2 (by rw [List.length_set]; exact ⟨⟨r1, r2, r3.trans (by word)⟩, r4⟩)) (hD.fresh (by omega) hne rfl) hr (by omega) h2

/-- **The first of two** (1156). -/
theorem dup5_turn (C : DupMore X S r u v e gv rv gs σ' st) : Eventually (step1 Host.exe) (fun st' ↦ DupMore X S (r + 2) u v e gv rv gs σ' st' ∨ DupDone X S v e gv rv gs st') st := by
  obtain ⟨w, M, C, hD, hw, hr, h2⟩ := C
  obtain ⟨⟨hax, hdx, hcx⟩, hsi⟩ := C.ext
  have hsz := C.sizes
  have hl0 := hD.1
  have b1 := hD.small hS
  have b2 := hD.small' hS (i := r) le_rfl (by omega)
  refine lst_walk (A := dup5T) (vs := [at8 u w, BitVec.ofNat 64 (M.length), u.ptr, BitVec.ofNat 64 (w + 1), BitVec.ofNat 64 (r), BitVec.ofNat 64 (M.getD w 0), BitVec.ofNat 64 (M.getD r 0), at8 u r, 0, 0, 0, reg X.c.m0 .r8, X.P.tables]) (rs := [(at8 u w, 16), (at8 u r, 16)]) G C wDup5 rfl ⟨⟨w, 2, rfl, by decide, by omega⟩, ⟨r, 2, rfl, by decide, by omega⟩, trivial⟩ ⟨⟨.inl (by decide), trivial⟩, trivial, trivial⟩ rfl rfl rfl rfl ⟨hax, hdx, hcx, hsi, trivial⟩ ⟨C.word (a := w) (b := 0) (by omega) rfl, C.word (a := r) (b := 0) (by omega) rfl, trivial⟩ rfl ⟨by ev; rw [← BitVec.ofNat_mul]; word, by ev; rw [← BitVec.ofNat_mul]; word, trivial⟩ rfl rfl ⟨trivial, trivial, trivial⟩
    ⟨.inl ⟨by decide +kernel, fun st1 hl mk ↦ ?_⟩, .inl ⟨by decide +kernel, fun st1 hl mk ↦ ?_⟩, trivial⟩
  all_goals
    obtain ⟨c1, -⟩ := hl.2.1
    obtain ⟨r1, r2, r3, r4, -⟩ := leaf_regs hl (l := [(.rax, .var 20), (.rdx, .var 21), (.rcx, .var 22), (.rsi, .var 23)]) (by decide +kernel)
    ev at c1 r1 r2 r3 r4
    rw [num_eq (by omega) (by omega)] at c1
  · obtain ⟨r5, -⟩ := leaf_regs hl (l := [(.rdi, .var 25)]) (by decide +kernel)
    ev at r5
    exact dup6_turn G hS (mk hl.2.2 ⟨⟨⟨r1, r2, r3⟩, r4⟩, r5⟩) hD (by omega) c1 hw h2
  · exact dup8_turn G hS (mk hl.2.2 ⟨⟨r1, r2, r3⟩, r4⟩) (hD.same (by omega) c1) (by omega) (by omega) h2

/-- **The repeats from the first on** (1156 to 969). -/
theorem dup_loop (C : DupMore X S r u v e gv rv gs σ' st) : Eventually (step1 Host.exe) (DupDone X S v e gv rv gs) st :=
  loop_down (Inv := fun n st ↦ ∃ r, n = S.length - r ∧ DupMore X S r u v e gv rv gs σ' st) (fun n st ⟨r, hn, C⟩ ↦ (dup5_turn G hS C).mono fun _ hx ↦ hx.imp (fun C2 ↦ ⟨S.length - (r + 2), by obtain ⟨_, _, -, -, -, h, -⟩ := C; omega, r + 2, rfl, C2⟩) id) _ st ⟨r, rfl, C⟩

/-- **Is there more after the first one or two?** (1145). `a + 1` is the place of the first repeat. -/
theorem dup4_turn {a : Nat} (C : Lst X 1145 (fun m ↦ (EDu u M.length w m ∧ reg m .rsi = BitVec.ofNat 64 (r)) ∧ reg m .rdi = BitVec.ofNat 64 (a)) u (M) σ' v e gv rv gs st) (hD : Dup S (w + 1) r M) (hw : w + 1 < r) (h2 : (S.length - r) % 2 = 0) (h3 : r = a + 3 ∨ r = a + 2 ∧ r < S.length) :
    Eventually (step1 Host.exe) (DupDone X S v e gv rv gs) st := by
  obtain ⟨⟨⟨hax, hdx, hcx⟩, hsi⟩, hdi⟩ := C.ext
  have hsz := C.sizes
  have hl0 := hD.1
  have hr0 := hD.2.2.2.2.2
  refine lst_walk (A := dup4T) (vs := [0, BitVec.ofNat 64 (M.length), u.ptr, BitVec.ofNat 64 (w + 1), BitVec.ofNat 64 (r), 0, 0, 0, BitVec.ofNat 64 (a), 0, 0, reg X.c.m0 .r8, X.P.tables]) (rs := []) G C wDup4 rfl trivial trivial rfl rfl rfl rfl ⟨hax, hdx, hcx, hsi, hdi, trivial⟩ trivial rfl trivial rfl rfl ⟨trivial, trivial, trivial⟩
    ⟨.inl ⟨by decide +kernel, fun st1 hl mk ↦ ?_⟩, .inl ⟨by decide +kernel, fun st1 hl mk ↦ ?_⟩, trivial⟩
  all_goals
    obtain ⟨c1, -⟩ := hl.2.1
    obtain ⟨r1, r2, r3, r4, -⟩ := leaf_regs hl (l := [(.rax, .var 20), (.rdx, .var 21), (.rcx, .var 22), (.rsi, .var 23)]) (by decide +kernel)
    ev at c1 r1 r2 r3 r4
    rw [BitVec.add_comm, num_dec (k := 3) rfl (by omega), num_eq (by omega) (by omega)] at c1
  · exact dup_loop G hS ⟨w, M, mk hl.2.2 ⟨⟨r1, r2, r3⟩, r4⟩, hD, hw, by omega, h2⟩
  · exact dup11_turn G hS (mk hl.2.2 ⟨r1, r2, r3⟩) (by rw [show S.length = r by omega]; exact hD)

/-- **One is taken alone** (1135). -/
theorem dup3_turn (C : Lst X 1135 (fun m ↦ EDu u M.length w m ∧ reg m .rdi = BitVec.ofNat 64 (w)) u (M) σ' v e gv rv gs st) (hD : Dup S (w + 1) (w + 2) M) (hr : w + 2 < S.length) (h2 : (S.length - w) % 2 = 1) : Eventually (step1 Host.exe) (DupDone X S v e gv rv gs) st := by
  obtain ⟨⟨hax, hdx, hcx⟩, hdi⟩ := C.ext
  have hsz := C.sizes
  have hl0 := hD.1
  have b1 := hD.small hS
  have b2 := hD.small' hS (i := w + 2) le_rfl (by omega)
  refine lst_walk (A := dup3T) (vs := [at8 u w, BitVec.ofNat 64 (M.length), u.ptr, BitVec.ofNat 64 (w + 1), 0, BitVec.ofNat 64 (M.getD w 0), BitVec.ofNat 64 (M.getD (w + 2) 0), 0, BitVec.ofNat 64 (w), 0, 0, reg X.c.m0 .r8, X.P.tables]) (rs := [(at8 u w, 24)]) G C wDup3 rfl ⟨⟨w, 3, rfl, by decide, by omega⟩, trivial⟩ ⟨trivial, trivial⟩ rfl rfl rfl rfl ⟨hax, hdx, hcx, hdi, trivial⟩ ⟨C.word (a := w) (b := 0) (by omega) rfl, C.word (a := w) (b := 2) (by omega) rfl, trivial⟩ rfl ⟨by ev; rw [← BitVec.ofNat_mul]; word, trivial⟩ rfl rfl ⟨trivial, trivial, trivial⟩
    ⟨.inl ⟨by decide +kernel, fun st1 hl mk ↦ ?_⟩, .inr (.inl ⟨w, 3, 1, M.getD (w + 2) 0, .var 25, rfl, by omega, by decide, by decide +kernel, rfl, fun st1 hl mk ↦ ?_⟩), trivial⟩
  all_goals
    obtain ⟨c1, -⟩ := hl.2.1
    obtain ⟨r1, r2, r4, r5, -⟩ := leaf_regs hl (l := [(.rax, .var 20), (.rdx, .var 21), (.rsi, .bin .add .W64 (.lit 2) (.var 22)), (.rdi, .var 27)]) (by decide +kernel)
    ev at c1 r1 r2 r4 r5
    rw [num_eq (by omega) (by omega)] at c1
  · obtain ⟨r3, -⟩ := leaf_regs hl (l := [(.rcx, .var 22)]) (by decide +kernel)
    ev at r3
    exact dup4_turn G hS (r := w + 3) (a := w) (mk hl.2.2 ⟨⟨⟨r1, r2, r3⟩, r4.trans (by word)⟩, r5⟩) (hD.same hr c1) (by omega) (by omega) (.inl rfl)
  · obtain ⟨r3, -⟩ := leaf_regs hl (l := [(.rcx, .bin .add .W64 (.var 22) (.lit 1))]) (by decide +kernel)
    ev at r3
    exact dup4_turn G hS (w := w + 1) (r := w + 3) (a := w) (mk hl.2.2 (by rw [List.length_set]; exact ⟨⟨⟨r1, r2, r3.trans (by word)⟩, r4.trans (by word)⟩, r5⟩)) (hD.fresh hr c1 rfl) (by omega) (by omega) (.inl rfl)

/-- **The first repeat** (1127). -/
theorem dup2_turn (C : Lst X 1127 (fun m ↦ EDu u M.length w m ∧ reg m .rsi = BitVec.ofNat 64 (w + 2)) u (M) σ' v e gv rv gs st) (hD : Dup S (w + 1) (w + 2) M) : Eventually (step1 Host.exe) (DupDone X S v e gv rv gs) st := by
  obtain ⟨⟨hax, hdx, hcx⟩, hsi⟩ := C.ext
  have hsz := C.sizes
  have hl0 := hD.1
  have hr0 := hD.2.2.2.2.2
  refine lst_walk (A := dup2T) (vs := [0, BitVec.ofNat 64 (M.length), u.ptr, BitVec.ofNat 64 (w + 1), BitVec.ofNat 64 (w + 2), 0, 0, 0, 0, 0, 0, reg X.c.m0 .r8, X.P.tables]) (rs := []) G C wDup2 rfl trivial trivial rfl rfl rfl rfl ⟨hax, hdx, hcx, hsi, trivial⟩ trivial rfl trivial rfl rfl ⟨trivial, trivial, trivial, trivial⟩
    ⟨.inl ⟨by decide +kernel, fun st1 hl mk ↦ ?_⟩, .inl ⟨by decide +kernel, fun st1 hl mk ↦ ?_⟩, .inl ⟨by decide +kernel, fun st1 hl mk ↦ ?_⟩, trivial⟩
  all_goals
    obtain ⟨r1, r2, r3, r4, -⟩ := leaf_regs hl (l := [(.rax, .var 20), (.rdx, .var 21), (.rcx, .var 22), (.rsi, .var 23)]) (by decide +kernel)
    ev at r1 r2 r3 r4
  · obtain ⟨c1, -⟩ := hl.2.1
    ev at c1
    rw [ofNat_word (by omega), ofNat_word (by omega)] at c1
    exact dup11_turn G hS (mk hl.2.2 ⟨r1, r2, r3⟩) (by rw [show S.length = w + 2 by omega]; exact hD)
  all_goals
    obtain ⟨c2, c1, -⟩ := hl.2.1
    obtain ⟨r5, -⟩ := leaf_regs hl (l := [(.rdi, .bin .add .W64 (.var 22) (.lit 18446744073709551615))]) (by decide +kernel)
    have e5 : BitVec.ofNat 64 (w + 1) + BitVec.ofNat 64 18446744073709551615 = BitVec.ofNat 64 w := (BitVec.add_comm _ _).trans (num_dec (k := 1) rfl (by omega))
    have c2 := (congrArg (fun x ↦ CmpOp.eq.apply .W8 (BinOp.and.apply .W8 (BinOp.sub.apply .W32 (UnOp.trunc.apply .W32 (BitVec.ofNat 64 M.length)) x) (BitVec.ofNat 64 1)) (BitVec.ofNat 64 0)) ((add64 _ _).trans e5)).symm.trans c2
    rw [odd32 (by omega)] at c2
    ev at c1 c2 r5
    have r5 := r5.trans e5
    rw [ofNat_word (by omega), ofNat_word (by omega)] at c1
  · exact dup4_turn G hS (r := w + 2) (a := w) (mk hl.2.2 ⟨⟨⟨r1, r2, r3⟩, r4⟩, r5⟩) hD (by omega) (by omega) (.inr ⟨rfl, by omega⟩)
  · exact dup3_turn G hS (mk hl.2.2 ⟨⟨r1, r2, r3⟩, r5⟩) hD (by omega) (by omega)

/-- **Is the next one a repeat?** (1064). -/
theorem dup1_turn (C : Lst X 1064 (EDu u M.length w) u (M) σ' v e gv rv gs st) (hD : Dup S (w + 1) (w + 1) M) (hr : w + 1 < S.length) : Eventually (step1 Host.exe) (fun st' ↦ (Lst X 1064 (EDu u M.length (w + 1)) u (M) σ' v e gv rv gs st' ∧ Dup S (w + 2) (w + 2) M ∧ w + 2 < S.length) ∨ DupDone X S v e gv rv gs st') st := by
  obtain ⟨hax, hdx, hcx⟩ := C.ext
  have hsz := C.sizes
  have hl0 := hD.1
  have b1 := hD.small hS
  have b2 := hD.small' hS (i := w + 1) le_rfl (by omega)
  refine lst_walk (A := dup1T) (vs := [at8 u w, BitVec.ofNat 64 (M.length), u.ptr, BitVec.ofNat 64 (w + 1), 0, BitVec.ofNat 64 (M.getD w 0), BitVec.ofNat 64 (M.getD (w + 1) 0), 0, 0, 0, 0, reg X.c.m0 .r8, X.P.tables]) (rs := [(at8 u w, 16)]) G C wDup1 rfl ⟨⟨w, 2, rfl, by decide, by omega⟩, trivial⟩ ⟨trivial, trivial⟩ rfl rfl rfl rfl ⟨hax, hdx, hcx, trivial⟩ ⟨C.word (a := w) (b := 0) (by omega) rfl, C.word (a := w) (b := 1) (by omega) rfl, trivial⟩ rfl ⟨by ev; rw [← BitVec.ofNat_mul]; word, trivial⟩ rfl rfl ⟨trivial, trivial, trivial, trivial⟩
    ⟨.inl ⟨by decide +kernel, fun st1 hl mk ↦ ?_⟩, .inl ⟨by decide +kernel, fun st1 hl mk ↦ ?_⟩, .inl ⟨by decide +kernel, fun st1 hl mk ↦ ?_⟩, trivial⟩
  · obtain ⟨c1, -⟩ := hl.2.1
    obtain ⟨r1, r2, r3, r4, -⟩ := leaf_regs hl (l := [(.rax, .var 20), (.rdx, .var 21), (.rcx, .var 22), (.rsi, .bin .add .W64 (.var 22) (.lit 1))]) (by decide +kernel)
    ev at c1 r1 r2 r3 r4
    rw [num_eq (by omega) (by omega)] at c1
    exact (dup2_turn G hS (mk hl.2.2 ⟨⟨r1, r2, r3⟩, r4.trans (by word)⟩) (hD.same hr c1)).mono fun _ h ↦ .inr h
  all_goals
    obtain ⟨c2, c1, -⟩ := hl.2.1
    obtain ⟨r1, r2, r3, -⟩ := leaf_regs hl (l := [(.rax, .var 20), (.rdx, .var 21), (.rcx, .bin .add .W64 (.var 22) (.lit 1))]) (by decide +kernel)
    ev at c1 c2 r1 r2 r3
    rw [num_eq (by omega) (by omega)] at c1
    rw [← BitVec.ofNat_add, num_eq (by omega) (by omega)] at c2
    have hK := hD.keep hr c1
  · exact .done _ (.inl ⟨mk hl.2.2 ⟨r1, r2, r3.trans (by word)⟩, hK, by omega⟩)
  · have hK : Dup S (w + 1 + 1) S.length M := by rw [show S.length = w + 1 + 1 by omega]; exact hK
    obtain ⟨e1, e2⟩ := hK.all
    have e3 : M = dedupSorted S := by rw [List.drop_of_length_le (by omega), List.append_nil] at e1; exact e1
    exact .done _ (.inr ⟨σ', u, e3 ▸ mk hl.2.2 trivial⟩)

omit hS in
/-- **The repeats go** (1058 to 969). -/
theorem dup_part (hS : ∀ x ∈ S, x < 2 ^ 52) (C : Lst X 1058 (fun _ ↦ True) u (S) σ' v e gv rv gs st) (h2 : 2 ≤ S.length) : Eventually (step1 Host.exe) (DupDone X S v e gv rv gs) st := by
  have hS' : ∀ i, S.getD i 0 < 2 ^ 52 := fun i ↦ by
    by_cases h : i < S.length
    · rw [getD_eq' h]; exact hS _ (List.getElem_mem h)
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; decide
  have hsz := C.sizes
  refine lst_walk (A := dup0T) (vs := [0, BitVec.ofNat 64 (S.length), u.ptr, 0, 0, 0, 0, 0, 0, 0, 0, reg X.c.m0 .r8, X.P.tables]) (rs := []) G C wDup0 rfl trivial trivial rfl rfl rfl rfl trivial ⟨frame_in G.H rfl (.ofNat C.len), frame_in G.H rfl (.of C.hdr.2 rfl), trivial⟩ rfl trivial rfl rfl ⟨trivial, trivial, trivial⟩
    ⟨.inl ⟨by decide +kernel, fun st1 hl mk ↦ ?_⟩, .inl ⟨by decide +kernel, fun st1 hl mk ↦ ?_⟩, trivial⟩
  all_goals
    obtain ⟨c1, -⟩ := hl.2.1
    ev at c1
    rw [ofNat_word (by omega), show (2#64 : BitVec 64).toNat = 2 from rfl] at c1
  · omega
  · obtain ⟨r1, r2, r3, -⟩ := leaf_regs hl (l := [(.rax, .var 20), (.rdx, .var 21), (.rcx, .lit 1)]) (by decide +kernel)
    ev at r1 r2 r3
    exact loop_down (Inv := fun n st ↦ ∃ w, n = S.length - w ∧ Lst X 1064 (EDu u S.length w) u (S) σ' v e gv rv gs st ∧ Dup S (w + 1) (w + 1) S ∧ w + 1 < S.length) (fun n st ⟨w, hn, C, hD, hr⟩ ↦
      (dup1_turn G hS' C hD hr).mono fun _ hx ↦ hx.imp (fun ⟨C2, h3, h4⟩ ↦ ⟨S.length - (w + 1), by omega, w + 1, rfl, C2, h3, h4⟩) id) _ st1 ⟨0, rfl, mk hl.2.2 ⟨r1, r2, r3⟩, .start (by omega), by omega⟩

end

/-! ## The whole list -/

@[expose] public section

/-- The columns that the form uses. -/
abbrev Ctx.used (X : Ctx) (gs : List (Nat × Lin)) : List Nat := dedupSorted ((usedCols (linOf X.t.coeffs) gs).mergeSort fun a b ↦ decide (a ≤ b))

/-- **The form is built** (969), all but its record. -/
def UsedDone [Host] (X : Ctx) (v e : VecHdr) (st : MachineState) : Prop :=
  ∃ σ' u gv rv gs, Lst X 969 (fun _ ↦ True) u (X.used gs) σ' v e gv rv gs st ∧ gs = groupLoop X.n (edgesOf X.t.prods).length (edgesOf X.t.prods)

end

section
variable [Host] {X : Ctx} {σ' : RtState} {st : MachineState} {v e gv : VecHdr} {rv : List VecHdr} {gs : List (Nat × Lin)} {Sm Sr : Nat}

/-- **No edge is left** (277): the groups are none. -/
public theorem no_edges (G : Good X) (C : NoEdges X σ' v e st) : Eventually (step1 Host.exe) (GroupsDone X σ' v e ⟨0, 8⟩ [] []) st := by
  obtain ⟨hpc, B, hL, hE, hsm, ⟨hg, hg2⟩, h0, h14⟩ := C
  have hN := lin_lt G
  have eo : v.block 32 ++ e.block 40 = grpBlocks v e ⟨0, 8⟩ [] := by rw [grpBlocks, show (⟨0, 8⟩ : VecHdr).block 32 = [] from rfl]; simp
  have hb' : ∀ b ∈ v.block 32, b ∈ v.block 32 ++ e.block 40 ++ X.P.tabs ++ X.pv.block 1 := fun _ h ↦ List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ h))
  refine form_walk (A := noEdgeT) (vs := [0, BitVec.ofNat 64 ((linOf X.t.coeffs).length)]) (rs := []) (bs := []) G (B.kept G) B.body.rbp wNoEdge rfl trivial trivial hpc rfl ⟨h14, trivial⟩ trivial trivial trivial (fun _ h ↦ by cases h) rfl rfl ⟨trivial, trivial, trivial⟩ B.reach
    ⟨⟨8, [], depth X.c.m0, by omega, .inl ⟨by decide +kernel, fun st1 hl hr1 k1 s1 ↦ ?_⟩⟩, ⟨8, [], depth X.c.m0, by omega, .inl ⟨by decide +kernel, fun st1 hl hr1 k1 s1 ↦ ?_⟩⟩, trivial⟩
  all_goals
    obtain ⟨c1, -⟩ := hl.2.1
    obtain ⟨r1, r2, r3, -⟩ := leaf_regs hl (l := [(.r14, .var 20), (.r13, .lit 8), (.r12, .lit 0)]) (by decide +kernel)
    ev at c1 r1
    rw [num_eq (by omega) (by decide)] at c1
    refine .done _ ⟨?_, eo ▸ B.step G s1 k1 rest_sub hr1, hL.stay s1 hb', hE.stay s1, ⟨hg.stay s1, s1.word (os := [1168]) (by decide +kernel) (.head _) hg2, rfl, .nil rfl rfl, fun _ h ↦ absurd h (Nat.not_lt_zero _)⟩, by rw [h0]; rfl, by decide, r1, r2, r3⟩
  · exact .inr ⟨hl.2.2, List.length_eq_zero_iff.mp c1⟩
  · exact .inl ⟨hl.2.2, fun h ↦ c1 (by rw [h]; rfl)⟩

/-- **The list of the columns used** (282 or 635 to 969). -/
public theorem used_part (G : Good X) (F : Callees X Sm Sr) {Ss : Nat} (hs : UsizeSorts X.c.rt Ss) (hSs : Ss + 3840 + 112 ≤ X.c.S) (C : GroupsDone X σ' v e gv rv gs st) : Goes X (UsedDone X v e) st := by
  have ha := C.all
  have hU := cols_lt G ha
  refine (used_lin G F C).bind fun _ hx ↦ ?_
  rcases hx with ⟨_, _, C1⟩ | hx
  swap
  · exact .done _ (.inr hx)
  refine (used_cols G F ha C1).bind fun _ hx ↦ ?_
  rcases hx with ⟨σ2, u2, C2⟩ | hx
  swap
  · exact .done _ (.inr hx)
  refine (sort_part G hs hSs ha C2).bind fun _ hx ↦ ?_
  rcases hx with ⟨σ3, u3, S, C3, h1, h2, h3⟩ | ⟨C3, h3⟩
  · refine (dup_part G (fun x hx ↦ hU x (h2.mem_iff.mp hx)) C3 h3).mono fun _ ⟨σ2, u2, C4⟩ ↦ .inl ⟨σ2, u2, gv, rv, gs, ?_, ha⟩
    unfold Ctx.used
    rw [← eq_mergeSort h1 h2]; exact C4
  · refine .done _ (.inl ⟨σ2, u2, gv, rv, gs, ?_, ha⟩)
    unfold Ctx.used
    generalize usedCols (linOf X.t.coeffs) gs = V at *
    have : V.Pairwise (· ≤ ·) ∧ dedupSorted V = V := by
      match V, h3 with
      | [], _ => exact ⟨.nil, rfl⟩
      | [a], _ => exact ⟨List.pairwise_singleton _ _, rfl⟩
    rw [← eq_mergeSort this.1 (.refl _), this.2]
    exact C3

#guard_axioms used_part
#guard_axioms no_edges

end

end ProverAsm.Bus.X64.Table.Prove.Form
