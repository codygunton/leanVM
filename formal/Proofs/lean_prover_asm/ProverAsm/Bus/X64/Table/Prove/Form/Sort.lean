module

public import ProverAsm.Bus.X64.Table.Prove.Form.SortCall
public import ProverAsm.Bus.X64.Table.Prove.Form.SortMath
public import ProverAsm.Bus.X64.Table.Prove.Form.SortWalks
import all ProverAsm.Bus.X64.Table.Prove.Form.SortWalks
import ProverAsm.Bus.X64.Table.Prove.Form.Eight
import ProverAsm.Bus.X64.Kit
import ProverAsm.Bus.X64.BodyKit.Ev
import ProverAsm.Runtime.X64.Reach
import ProverAsm.Heavy

/-!
# The columns are sorted (964 to 1058)

Below 21 columns the code has an insertion sort, which inserts two a turn (1087 to 1087): `k` numbers are sorted, the next goes to its place (1094 to 1110), then the one after it (1110 to 1081). From 21 on it calls `ipnsort`. `sort_part`: from `Unsorted` to `Sorted`.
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

/-- **The list is sorted** (1058). -/
def Sorted [Host] (X : Ctx) (v e gv : VecHdr) (rv : List VecHdr) (gs : List (Nat × Lin)) (st : MachineState) : Prop :=
  ∃ σ' u M, Lst X 1058 (fun _ ↦ True) u M σ' v e gv rv gs st ∧ M.Pairwise (· ≤ ·) ∧ M.Perm (usedCols (linOf X.t.coeffs) gs) ∧ 2 ≤ M.length

end

/-- The registers of the two insertions, `n` numbers, `k` of them sorted before. -/
def EI (u : VecHdr) (n k : Nat) (m : MachineData) : Prop := reg m .rax = u.ptr ∧ reg m .rsi = at8 u n ∧ reg m .rdi = at8 u (k + 1)

/-- The registers at each cut of the insertion of `x` at `q`, where `y` is the number that is compared. -/
def EA (u : VecHdr) (n k : Nat) (m : MachineData) : Prop := EI u n k m ∧ reg m .rcx = at8 u k ∧ reg m .rdx = at8 u (k - 1)
def EB (u : VecHdr) (n k q x y : Nat) (m : MachineData) : Prop := EI u n k m ∧ reg m .rcx = at8 u k ∧ reg m .r11 = at8 u (q + 1) ∧ reg m .r9 = BitVec.ofNat 64 y ∧ reg m .r8 = BitVec.ofNat 64 x ∧ reg m .rdx = at8 u q
def EC (u : VecHdr) (n k q x : Nat) (m : MachineData) : Prop := EI u n k m ∧ reg m .rcx = at8 u k ∧ reg m .r8 = BitVec.ofNat 64 x ∧ reg m .rdx = at8 u q
def EE (u : VecHdr) (n k q x : Nat) (m : MachineData) : Prop := EI u n k m ∧ reg m .rcx = at8 u k ∧ reg m .r8 = BitVec.ofNat 64 x ∧ reg m .r10 = at8 u q
def EF (u : VecHdr) (n k : Nat) (m : MachineData) : Prop := EI u n k m ∧ reg m .rcx = at8 u k
def EG (u : VecHdr) (n k q x y : Nat) (m : MachineData) : Prop := EI u n k m ∧ reg m .rcx = at8 u k ∧ reg m .r10 = at8 u (q + 1) ∧ reg m .r8 = BitVec.ofNat 64 y ∧ reg m .rdx = BitVec.ofNat 64 x
def EH (u : VecHdr) (n k q x : Nat) (m : MachineData) : Prop := EI u n k m ∧ reg m .rcx = at8 u k ∧ reg m .rdx = BitVec.ofNat 64 x ∧ reg m .r9 = at8 u q ∧ reg m .r10 = at8 u (q + 1)
def EJ (u : VecHdr) (n k q x : Nat) (m : MachineData) : Prop := EI u n k m ∧ reg m .rcx = at8 u k ∧ reg m .rdx = BitVec.ofNat 64 x ∧ reg m .r9 = at8 u q

/-- The groups' columns are the edges'. -/
theorem groups_lt {n : Nat} (hn : 0 < n) : ∀ (fuel : Nat) (es : List (Nat × Nat × E)), (∀ y ∈ es, y.1 < n ∧ y.2.1 < n) → ∀ x ∈ (groupLoop n fuel es).flatMap (fun (l, r) ↦ l :: r.map (·.1)), x < n
  | 0, es, _, x, hx => by simp [groupLoop] at hx
  | fuel + 1, es, he, x, hx => by
    unfold groupLoop at hx
    split at hx
    · simp at hx
    · simp only [List.flatMap_cons, List.mem_append, List.mem_cons, List.mem_map] at hx
      rcases hx with (rfl | ⟨y, ⟨z, hz, rfl⟩, rfl⟩) | hx
      · exact (lastMax_argmaxLast _ hn).1
      · have := he z (List.mem_filter.mp hz).1
        unfold partner
        split <;> omega
      · exact groups_lt hn fuel _ (fun y hy ↦ he y (List.mem_filter.mp hy).1) x hx

section

/-- The code's test of a byte's last bit. -/
theorem even8' (n : Nat) : CmpOp.eq.apply .W8 (BinOp.and.apply .W8 (BitVec.ofNat 64 n) (BitVec.ofNat 64 1)) (BitVec.ofNat 64 0) = decide (n % 2 = 0) := even8 n

variable [Host] {X : Ctx} {σ' : RtState} {st : MachineState} {u v e gv : VecHdr} {rv : List VecHdr} {gs : List (Nat × Lin)} {U M : List Nat} {k q x : Nat}

variable (G : Good X) (hU : ∀ x ∈ U, x < 2 ^ 52)
include G hU

/-- **The place is found**: the number is written (1108). -/
theorem insE_turn (C : Lst X 1108 (EE u M.length k q x) u (M) σ' v e gv rv gs st) (hI : Ins U k q x M) (hx : q = 0 ∨ M.getD (q - 1) 0 ≤ x) : Eventually (step1 Host.exe) (fun st' ↦ ∃ M', Lst X 1110 (EF u M'.length k) u (M') σ' v e gv rv gs st' ∧ SrtTo U (k + 1) M') st := by
  obtain ⟨⟨hax, hsi, hdi⟩, hcx, h8, h10⟩ := C.ext
  have hln := hI.len
  refine lst_walk (A := insET) (vs := [at8 u q, 0, u.ptr, 0, BitVec.ofNat 64 (x), at8 u M.length, at8 u (k + 1), 0, at8 u k, 0, 0, reg X.c.m0 .r8, X.P.tables]) (rs := [(at8 u q, 8)]) G C wInsE rfl ⟨⟨q, 1, rfl, by decide, by omega⟩, trivial⟩ ⟨trivial, trivial⟩ rfl rfl rfl rfl ⟨hax, hsi, hdi, hcx, h8, h10.trans (by ev), trivial⟩ trivial rfl trivial rfl rfl ⟨trivial, trivial⟩
    ⟨.inr (.inl ⟨q, 1, 0, x, .var 23, rfl, by omega, by decide, by decide +kernel, rfl, fun st1 hl mk ↦ ?_⟩), trivial⟩
  obtain ⟨r1, r2, r3, r4, -⟩ := leaf_regs hl (l := [(.rax, .var 21), (.rsi, .var 24), (.rdi, .var 25), (.rcx, .var 27)]) (by decide +kernel)
  ev at r1 r2 r3 r4
  exact .done _ ⟨_, mk hl.2.2 (by rw [List.length_set]; exact ⟨⟨r1, r2, r3⟩, r4⟩), by have := hI.done hx; exact this⟩

/-- **The place is the first** (1106). -/
theorem insD_turn (C : Lst X 1106 (EF u M.length k) u (M) σ' v e gv rv gs st) (h8 : reg st.data .r8 = BitVec.ofNat 64 (x)) : Eventually (step1 Host.exe) (Lst X 1108 (EE u M.length k 0 x) u (M) σ' v e gv rv gs) st := by
  obtain ⟨⟨hax, hsi, hdi⟩, hcx⟩ := C.ext
  refine lst_walk (A := insDT) (vs := [0, 0, u.ptr, 0, BitVec.ofNat 64 (x), at8 u M.length, at8 u (k + 1), 0, at8 u k, 0, 0, reg X.c.m0 .r8, X.P.tables]) (rs := []) G C wInsD rfl trivial trivial rfl rfl rfl rfl ⟨hax, hsi, hdi, hcx, h8, trivial⟩ trivial rfl trivial rfl rfl ⟨trivial, trivial⟩
    ⟨.inl ⟨by decide +kernel, fun st1 hl mk ↦ ?_⟩, trivial⟩
  obtain ⟨r1, r2, r3, r4, r5, r6, -⟩ := leaf_regs hl (l := [(.rax, .var 21), (.rsi, .var 24), (.rdi, .var 25), (.rcx, .var 27), (.r8, .var 23), (.r10, .var 21)]) (by decide +kernel)
  ev at r1 r2 r3 r4 r5 r6
  exact .done _ (mk hl.2.2 ⟨⟨r1, r2, r3⟩, r4, r5, r6.trans off_zero.symm⟩)

/-- **The next one is compared** (1098). -/
theorem insC_turn (C : Lst X 1098 (EC u M.length k (q + 1) x) u (M) σ' v e gv rv gs st) (hI : Ins U k (q + 1) x M) : Eventually (step1 Host.exe) (fun st' ↦ (Lst X 1094 (EB u M.length k q x (M.getD q 0)) u (M) σ' v e gv rv gs st' ∧ x ≤ M.getD q 0) ∨ Lst X 1108 (EE u M.length k (q + 1) x) u (M) σ' v e gv rv gs st' ∧ M.getD q 0 ≤ x) st := by
  obtain ⟨⟨hax, hsi, hdi⟩, hcx, h8, hdx⟩ := C.ext
  have hln := hI.len
  have b1 := hU _ hI.x_mem
  have b2 := hU _ hI.get
  refine lst_walk (A := insCT) (vs := [at8 u q, 0, u.ptr, BitVec.ofNat 64 (M.getD q 0), BitVec.ofNat 64 (x), at8 u M.length, at8 u (k + 1), 0, at8 u k, 0, 0, reg X.c.m0 .r8, X.P.tables]) (rs := [(at8 u q, 8)]) G C wInsC rfl ⟨⟨q, 1, rfl, by decide, by omega⟩, trivial⟩ ⟨trivial, trivial⟩ rfl rfl rfl rfl ⟨hax, hsi, hdi, hcx, h8, hdx.trans (by ev; word), trivial⟩ ⟨C.word (a := q) (b := 0) (by omega) rfl, trivial⟩ rfl trivial rfl rfl ⟨trivial, trivial, trivial⟩
    ⟨.inl ⟨by decide +kernel, fun st1 hl mk ↦ ?_⟩, .inl ⟨by decide +kernel, fun st1 hl mk ↦ ?_⟩, trivial⟩
  all_goals
    obtain ⟨r1, r2, r3, r4, r5, -⟩ := leaf_regs hl (l := [(.rax, .var 21), (.rsi, .var 24), (.rdi, .var 25), (.rcx, .var 27), (.r8, .var 23)]) (by decide +kernel)
    obtain ⟨c1, -⟩ := hl.2.1
    ev at r1 r2 r3 r4 r5 c1
    rw [ofNat_word (by omega), ofNat_word (by omega)] at c1
  · obtain ⟨r6, r7, r8, -⟩ := leaf_regs hl (l := [(.r11, .ptr 1 8), (.r9, .var 22), (.rdx, .ptr 1 0)]) (by decide +kernel)
    ev at r6 r7 r8
    exact .done _ (.inl ⟨mk hl.2.2 ⟨⟨r1, r2, r3⟩, r4, r6.trans (by word), r7, r5, r8⟩, by omega⟩)
  · obtain ⟨r6, -⟩ := leaf_regs hl (l := [(.r10, .ptr 1 8)]) (by decide +kernel)
    ev at r6
    exact .done _ (.inr ⟨mk hl.2.2 ⟨⟨r1, r2, r3⟩, r4, r5, r6.trans (by word)⟩, by omega⟩)

/-- **A greater one moves up** (1094), and so on, until the number is written (1110). -/
theorem insB_loop : ∀ (q : Nat) {M : List Nat} {st : MachineState}, Lst X 1094 (EB u M.length k q x (M.getD q 0)) u (M) σ' v e gv rv gs st → Ins U k (q + 1) x M → x ≤ M.getD q 0 →
    Eventually (step1 Host.exe) (fun st' ↦ ∃ M', Lst X 1110 (EF u M'.length k) u (M') σ' v e gv rv gs st' ∧ SrtTo U (k + 1) M') st := fun q ↦ by
  induction q with
  | zero => ?_
  | succ q ih => ?_
  all_goals
    intro M st C hI hlt
    obtain ⟨⟨hax, hsi, hdi⟩, hcx, h11, h9, h8, hdx⟩ := C.ext
    have hln := hI.len
    have hsz := C.sizes
    have hS := hI.shift hlt
  · refine lst_walk (A := insBT) (vs := [at8 u (0 + 1), 0, u.ptr, BitVec.ofNat 64 (M.getD (0) 0), BitVec.ofNat 64 (x), at8 u M.length, at8 u (k + 1), at8 u (0), at8 u k, 0, 0, reg X.c.m0 .r8, X.P.tables]) (rs := [(at8 u (0 + 1), 8)]) G C wInsB rfl ⟨⟨0 + 1, 1, rfl, by decide, by omega⟩, trivial⟩ ⟨trivial, trivial⟩ rfl rfl rfl rfl ⟨hax, hsi, hdi, hcx, h11.trans (by ev), h9, h8, hdx, trivial⟩ trivial rfl trivial rfl rfl ⟨trivial, trivial, trivial⟩
      ⟨.inr (.inl ⟨0 + 1, 1, 0, M.getD (0) 0, .var 22, rfl, by omega, by decide, by decide +kernel, rfl, fun st1 hl mk ↦ ?_⟩), .inr (.inl ⟨0 + 1, 1, 0, M.getD (0) 0, .var 22, rfl, by omega, by decide, by decide +kernel, rfl, fun st1 hl mk ↦ ?_⟩), trivial⟩
    all_goals
      obtain ⟨r1, r2, r3, r4, r5, -⟩ := leaf_regs hl (l := [(.rax, .var 21), (.rsi, .var 24), (.rdi, .var 25), (.rcx, .var 27), (.r8, .var 23)]) (by decide +kernel)
      obtain ⟨c1, -⟩ := hl.2.1
      ev at r1 r2 r3 r4 r5 c1
    · refine (insD_turn G hU (x := x) (mk hl.2.2 (by rw [List.length_set]; exact ⟨⟨r1, r2, r3⟩, r4⟩)) r5).bind fun _ C2 ↦ insE_turn G hU C2 hS (.inl rfl)
    · exact absurd off_zero c1
  · refine lst_walk (A := insBT) (vs := [at8 u (q + 1 + 1), 0, u.ptr, BitVec.ofNat 64 (M.getD (q + 1) 0), BitVec.ofNat 64 (x), at8 u M.length, at8 u (k + 1), at8 u (q + 1), at8 u k, 0, 0, reg X.c.m0 .r8, X.P.tables]) (rs := [(at8 u (q + 1 + 1), 8)]) G C wInsB rfl ⟨⟨q + 1 + 1, 1, rfl, by decide, by omega⟩, trivial⟩ ⟨trivial, trivial⟩ rfl rfl rfl rfl ⟨hax, hsi, hdi, hcx, h11.trans (by ev), h9, h8, hdx, trivial⟩ trivial rfl trivial rfl rfl ⟨trivial, trivial, trivial⟩
      ⟨.inr (.inl ⟨q + 1 + 1, 1, 0, M.getD (q + 1) 0, .var 22, rfl, by omega, by decide, by decide +kernel, rfl, fun st1 hl mk ↦ ?_⟩), .inr (.inl ⟨q + 1 + 1, 1, 0, M.getD (q + 1) 0, .var 22, rfl, by omega, by decide, by decide +kernel, rfl, fun st1 hl mk ↦ ?_⟩), trivial⟩
    all_goals
      obtain ⟨r1, r2, r3, r4, r5, r6, -⟩ := leaf_regs hl (l := [(.rax, .var 21), (.rsi, .var 24), (.rdi, .var 25), (.rcx, .var 27), (.r8, .var 23), (.rdx, .var 26)]) (by decide +kernel)
      obtain ⟨c1, -⟩ := hl.2.1
      ev at r1 r2 r3 r4 r5 r6 c1
    · have c1 := (off_eq (p := u.ptr) (b := 0) (by omega) (by omega)).mp (c1.trans off_zero.symm)
      omega
    · refine (insC_turn G hU (mk hl.2.2 (by rw [List.length_set]; exact ⟨⟨r1, r2, r3⟩, r4, r5, r6⟩)) hS).bind fun _ hx ↦ ?_
      rcases hx with ⟨C2, h2⟩ | ⟨C2, h2⟩
      · exact ih C2 hS h2
      · exact insE_turn G hU C2 hS (.inr h2)

/-- **The first of two** (1087 to 1110). -/
theorem insA_turn (C : Lst X 1087 (EA u M.length (k + 1)) u (M) σ' v e gv rv gs st) (hS : SrtTo U (k + 1) M) (hk : k + 1 < M.length) : Eventually (step1 Host.exe) (fun st' ↦ ∃ M', Lst X 1110 (EF u M'.length (k + 1)) u (M') σ' v e gv rv gs st' ∧ SrtTo U (k + 2) M') st := by
  obtain ⟨⟨hax, hsi, hdi⟩, hcx, hdx⟩ := C.ext
  have b1 := hU _ (hS.mem (i := k) (by omega))
  have b2 := hU _ (hS.mem hk)
  refine lst_walk (A := insAT) (vs := [at8 u k, 0, u.ptr, BitVec.ofNat 64 (M.getD k 0), BitVec.ofNat 64 (M.getD (k + 1) 0), at8 u M.length, at8 u (k + 1 + 1), 0, 0, 0, 0, reg X.c.m0 .r8, X.P.tables]) (rs := [(at8 u k, 16)]) G C wInsA rfl ⟨⟨k, 2, rfl, by decide, by omega⟩, trivial⟩ ⟨trivial, trivial⟩ rfl rfl rfl rfl ⟨hax, hsi, hdi, hdx.trans (by ev; rfl), hcx.trans (by ev; word), trivial⟩ ⟨C.word (a := k) (b := 0) (by omega) rfl, C.word (a := k) (b := 1) (by omega) rfl, trivial⟩ rfl trivial rfl rfl ⟨trivial, trivial, trivial⟩
    ⟨.inl ⟨by decide +kernel, fun st1 hl mk ↦ ?_⟩, .inl ⟨by decide +kernel, fun st1 hl mk ↦ ?_⟩, trivial⟩
  all_goals
    obtain ⟨r1, r2, r3, r4, -⟩ := leaf_regs hl (l := [(.rax, .var 21), (.rsi, .var 24), (.rdi, .var 25), (.rcx, .ptr 1 8)]) (by decide +kernel)
    obtain ⟨c1, -⟩ := hl.2.1
    ev at r1 r2 r3 r4 c1
    rw [ofNat_word (by omega), ofNat_word (by omega)] at c1
    have r4 := r4.trans (show at8 u k + 8#64 = at8 u (k + 1) by word)
  · exact .done _ ⟨M, mk hl.2.2 ⟨⟨r1, r2, r3⟩, r4⟩, hS.more hk (.inr (by show M.getD k 0 ≤ _; omega))⟩
  · obtain ⟨r6, r7, r8, r9, -⟩ := leaf_regs hl (l := [(.r11, .ptr 1 8), (.r9, .var 22), (.rdx, .ptr 1 0), (.r8, .var 23)]) (by decide +kernel)
    ev at r6 r7 r8 r9
    exact insB_loop G hU k (mk hl.2.2 ⟨⟨r1, r2, r3⟩, r4, r6.trans (by word), r7, r9, r8⟩) (hS.ins hk) (by omega)

/-- **The second is written** (1079). -/
theorem insJ_turn (C : Lst X 1079 (EJ u M.length k q x) u (M) σ' v e gv rv gs st) (hI : Ins U (k + 1) q x M) (hx : q = 0 ∨ M.getD (q - 1) 0 ≤ x) : Eventually (step1 Host.exe) (fun st' ↦ ∃ M', Lst X 1081 (EF u M'.length k) u (M') σ' v e gv rv gs st' ∧ SrtTo U (k + 2) M') st := by
  obtain ⟨⟨hax, hsi, hdi⟩, hcx, hdx, h9⟩ := C.ext
  have hln := hI.len
  refine lst_walk (A := insJT) (vs := [at8 u q, 0, u.ptr, 0, BitVec.ofNat 64 (x), at8 u M.length, at8 u (k + 1), 0, at8 u k, 0, 0, reg X.c.m0 .r8, X.P.tables]) (rs := [(at8 u q, 8)]) G C wInsJ rfl ⟨⟨q, 1, rfl, by decide, by omega⟩, trivial⟩ ⟨trivial, trivial⟩ rfl rfl rfl rfl ⟨hax, hsi, hdi, hcx, hdx, h9.trans (by ev), trivial⟩ trivial rfl trivial rfl rfl ⟨trivial, trivial⟩
    ⟨.inr (.inl ⟨q, 1, 0, x, .var 23, rfl, by omega, by decide, by decide +kernel, rfl, fun st1 hl mk ↦ ?_⟩), trivial⟩
  obtain ⟨r1, r2, r3, r4, -⟩ := leaf_regs hl (l := [(.rax, .var 21), (.rsi, .var 24), (.rdi, .var 25), (.rcx, .var 27)]) (by decide +kernel)
  ev at r1 r2 r3 r4
  exact .done _ ⟨_, mk hl.2.2 (by rw [List.length_set]; exact ⟨⟨r1, r2, r3⟩, r4⟩), hI.done hx⟩

/-- **Its place is the first** (1077). -/
theorem insI_turn (C : Lst X 1077 (EF u M.length k) u (M) σ' v e gv rv gs st) (hdx : reg st.data .rdx = BitVec.ofNat 64 (x)) : Eventually (step1 Host.exe) (Lst X 1079 (EJ u M.length k 0 x) u (M) σ' v e gv rv gs) st := by
  obtain ⟨⟨hax, hsi, hdi⟩, hcx⟩ := C.ext
  refine lst_walk (A := insIT) (vs := [0, 0, u.ptr, 0, BitVec.ofNat 64 (x), at8 u M.length, at8 u (k + 1), 0, at8 u k, 0, 0, reg X.c.m0 .r8, X.P.tables]) (rs := []) G C wInsI rfl trivial trivial rfl rfl rfl rfl ⟨hax, hsi, hdi, hcx, hdx, trivial⟩ trivial rfl trivial rfl rfl ⟨trivial, trivial⟩
    ⟨.inl ⟨by decide +kernel, fun st1 hl mk ↦ ?_⟩, trivial⟩
  obtain ⟨r1, r2, r3, r4, r5, r6, -⟩ := leaf_regs hl (l := [(.rax, .var 21), (.rsi, .var 24), (.rdi, .var 25), (.rcx, .var 27), (.rdx, .var 23), (.r9, .var 21)]) (by decide +kernel)
  ev at r1 r2 r3 r4 r5 r6
  exact .done _ (mk hl.2.2 ⟨⟨r1, r2, r3⟩, r4, r5, r6.trans off_zero.symm⟩)

/-- **The next one is compared** (1122). -/
theorem insH_turn (C : Lst X 1122 (EH u M.length k (q + 1) x) u (M) σ' v e gv rv gs st) (hI : Ins U (k + 1) (q + 1) x M) : Eventually (step1 Host.exe) (fun st' ↦ (Lst X 1117 (EG u M.length k q x (M.getD q 0)) u (M) σ' v e gv rv gs st' ∧ x ≤ M.getD q 0) ∨ Lst X 1079 (EJ u M.length k (q + 1) x) u (M) σ' v e gv rv gs st' ∧ M.getD q 0 ≤ x) st := by
  obtain ⟨⟨hax, hsi, hdi⟩, hcx, hdx, h9, h10⟩ := C.ext
  have hln := hI.len
  have b1 := hU _ hI.x_mem
  have b2 := hU _ hI.get
  refine lst_walk (A := insHT) (vs := [at8 u q, 0, u.ptr, BitVec.ofNat 64 (M.getD q 0), BitVec.ofNat 64 (x), at8 u M.length, at8 u (k + 1), 0, at8 u k, 0, 0, reg X.c.m0 .r8, X.P.tables]) (rs := [(at8 u q, 8)]) G C wInsH rfl ⟨⟨q, 1, rfl, by decide, by omega⟩, trivial⟩ ⟨trivial, trivial⟩ rfl rfl rfl rfl ⟨hax, hsi, hdi, hcx, hdx, h9.trans (by ev; word), h10.trans (by ev; word), trivial⟩ ⟨C.word (a := q) (b := 0) (by omega) rfl, trivial⟩ rfl trivial rfl rfl ⟨trivial, trivial, trivial⟩
    ⟨.inl ⟨by decide +kernel, fun st1 hl mk ↦ ?_⟩, .inl ⟨by decide +kernel, fun st1 hl mk ↦ ?_⟩, trivial⟩
  all_goals
    obtain ⟨r1, r2, r3, r4, r5, -⟩ := leaf_regs hl (l := [(.rax, .var 21), (.rsi, .var 24), (.rdi, .var 25), (.rcx, .var 27), (.rdx, .var 23)]) (by decide +kernel)
    obtain ⟨c1, -⟩ := hl.2.1
    ev at r1 r2 r3 r4 r5 c1
    rw [ofNat_word (by omega), ofNat_word (by omega)] at c1
  · obtain ⟨r6, r7, -⟩ := leaf_regs hl (l := [(.r10, .ptr 1 8), (.r8, .var 22)]) (by decide +kernel)
    ev at r6 r7
    exact .done _ (.inl ⟨mk hl.2.2 ⟨⟨r1, r2, r3⟩, r4, r6.trans (by word), r7, r5⟩, by omega⟩)
  · obtain ⟨r6, -⟩ := leaf_regs hl (l := [(.r9, .ptr 1 8)]) (by decide +kernel)
    ev at r6
    exact .done _ (.inr ⟨mk hl.2.2 ⟨⟨r1, r2, r3⟩, r4, r5, r6.trans (by word)⟩, by omega⟩)

/-- **A greater one moves up** (1117), and so on, until the number is written (1081). -/
theorem insG_loop : ∀ (q : Nat) {M : List Nat} {st : MachineState}, Lst X 1117 (EG u M.length k q x (M.getD q 0)) u (M) σ' v e gv rv gs st → Ins U (k + 1) (q + 1) x M → x ≤ M.getD q 0 →
    Eventually (step1 Host.exe) (fun st' ↦ ∃ M', Lst X 1081 (EF u M'.length k) u (M') σ' v e gv rv gs st' ∧ SrtTo U (k + 2) M') st := fun q ↦ by
  induction q with
  | zero => ?_
  | succ q ih => ?_
  all_goals
    intro M st C hI hlt
    obtain ⟨⟨hax, hsi, hdi⟩, hcx, h10, h8, hdx⟩ := C.ext
    have hln := hI.len
    have hsz := C.sizes
    have hS := hI.shift hlt
  · refine lst_walk (A := insGT) (vs := [at8 u (0 + 1), 0, u.ptr, BitVec.ofNat 64 (M.getD (0) 0), BitVec.ofNat 64 (x), at8 u M.length, at8 u (k + 1), 0, at8 u k, 0, 0, reg X.c.m0 .r8, X.P.tables]) (rs := [(at8 u (0 + 1), 8)]) G C wInsG rfl ⟨⟨0 + 1, 1, rfl, by decide, by omega⟩, trivial⟩ ⟨trivial, trivial⟩ rfl rfl rfl rfl ⟨hax, hsi, hdi, hcx, h10.trans (by ev), h8, hdx, trivial⟩ trivial rfl trivial rfl rfl ⟨trivial, trivial, trivial⟩
      ⟨.inr (.inl ⟨0 + 1, 1, 0, M.getD (0) 0, .var 22, rfl, by omega, by decide, by decide +kernel, rfl, fun st1 hl mk ↦ ?_⟩), .inr (.inl ⟨0 + 1, 1, 0, M.getD (0) 0, .var 22, rfl, by omega, by decide, by decide +kernel, rfl, fun st1 hl mk ↦ ?_⟩), trivial⟩
    all_goals
      obtain ⟨r1, r2, r3, r4, r5, -⟩ := leaf_regs hl (l := [(.rax, .var 21), (.rsi, .var 24), (.rdi, .var 25), (.rcx, .var 27), (.rdx, .var 23)]) (by decide +kernel)
      obtain ⟨c1, -⟩ := hl.2.1
      ev at r1 r2 r3 r4 r5 c1
      have e8 : at8 u (0 + 1) + BitVec.ofInt 64 (-8) = u.ptr := (back8 (p := u.ptr) (a := 0)).trans off_zero
    · refine (insI_turn G hU (x := x) (mk hl.2.2 (by rw [List.length_set]; exact ⟨⟨r1, r2, r3⟩, r4⟩)) r5).bind fun _ C2 ↦ insJ_turn G hU C2 hS (.inl rfl)
    · exact absurd e8 c1
  · refine lst_walk (A := insGT) (vs := [at8 u (q + 1 + 1), 0, u.ptr, BitVec.ofNat 64 (M.getD (q + 1) 0), BitVec.ofNat 64 (x), at8 u M.length, at8 u (k + 1), 0, at8 u k, 0, 0, reg X.c.m0 .r8, X.P.tables]) (rs := [(at8 u (q + 1 + 1), 8)]) G C wInsG rfl ⟨⟨q + 1 + 1, 1, rfl, by decide, by omega⟩, trivial⟩ ⟨trivial, trivial⟩ rfl rfl rfl rfl ⟨hax, hsi, hdi, hcx, h10.trans (by ev), h8, hdx, trivial⟩ trivial rfl trivial rfl rfl ⟨trivial, trivial, trivial⟩
      ⟨.inr (.inl ⟨q + 1 + 1, 1, 0, M.getD (q + 1) 0, .var 22, rfl, by omega, by decide, by decide +kernel, rfl, fun st1 hl mk ↦ ?_⟩), .inr (.inl ⟨q + 1 + 1, 1, 0, M.getD (q + 1) 0, .var 22, rfl, by omega, by decide, by decide +kernel, rfl, fun st1 hl mk ↦ ?_⟩), trivial⟩
    all_goals
      obtain ⟨r1, r2, r3, r4, r5, -⟩ := leaf_regs hl (l := [(.rax, .var 21), (.rsi, .var 24), (.rdi, .var 25), (.rcx, .var 27), (.rdx, .var 23)]) (by decide +kernel)
      obtain ⟨r6, r7, -⟩ := leaf_regs hl (l := [(.r9, .ptr 1 (-8)), (.r10, .ptr 1 0)]) (by decide +kernel)
      obtain ⟨c1, -⟩ := hl.2.1
      ev at r1 r2 r3 r4 r5 r7 c1
      have e8 : at8 u (q + 1 + 1) + BitVec.ofInt 64 (-8) = at8 u (q + 1) := back8 (p := u.ptr) (a := 8 * (q + 1))
    · have c1 := (off_eq (p := u.ptr) (b := 0) (by omega) (by omega)).mp ((e8.symm.trans c1).trans off_zero.symm)
      omega
    · refine (insH_turn G hU (mk hl.2.2 (by rw [List.length_set]; exact ⟨⟨r1, r2, r3⟩, r4, r5, r6.trans e8, r7⟩)) hS).bind fun _ hx ↦ ?_
      rcases hx with ⟨C2, h2⟩ | ⟨C2, h2⟩
      · exact ih C2 hS h2
      · exact insJ_turn G hU C2 hS (.inr h2)

/-- **The second of two** (1110 to 1081). -/
theorem insF_turn (C : Lst X 1110 (EF u M.length k) u (M) σ' v e gv rv gs st) (hS : SrtTo U (k + 1) M) (hk : k + 1 < M.length) : Eventually (step1 Host.exe) (fun st' ↦ ∃ M', Lst X 1081 (EF u M'.length k) u (M') σ' v e gv rv gs st' ∧ SrtTo U (k + 2) M') st := by
  obtain ⟨⟨hax, hsi, hdi⟩, hcx⟩ := C.ext
  have b1 := hU _ (hS.mem (i := k) (by omega))
  have b2 := hU _ (hS.mem hk)
  refine lst_walk (A := insFT) (vs := [at8 u k, 0, u.ptr, BitVec.ofNat 64 (M.getD k 0), BitVec.ofNat 64 (M.getD (k + 1) 0), at8 u M.length, at8 u (k + 1), 0, 0, 0, 0, reg X.c.m0 .r8, X.P.tables]) (rs := [(at8 u k, 16)]) G C wInsF rfl ⟨⟨k, 2, rfl, by decide, by omega⟩, trivial⟩ ⟨trivial, trivial⟩ rfl rfl rfl rfl ⟨hax, hsi, hdi, hcx.trans (by ev), trivial⟩ ⟨C.word (a := k) (b := 0) (by omega) rfl, C.word (a := k) (b := 1) (by omega) rfl, trivial⟩ rfl trivial rfl rfl ⟨trivial, trivial, trivial⟩
    ⟨.inl ⟨by decide +kernel, fun st1 hl mk ↦ ?_⟩, .inl ⟨by decide +kernel, fun st1 hl mk ↦ ?_⟩, trivial⟩
  all_goals
    obtain ⟨r1, r2, r3, r4, -⟩ := leaf_regs hl (l := [(.rax, .var 21), (.rsi, .var 24), (.rdi, .var 25), (.rcx, .ptr 1 0)]) (by decide +kernel)
    obtain ⟨c1, -⟩ := hl.2.1
    ev at r1 r2 r3 r4 c1
    rw [ofNat_word (by omega), ofNat_word (by omega)] at c1
  · exact .done _ ⟨M, mk hl.2.2 ⟨⟨r1, r2, r3⟩, r4⟩, hS.more hk (.inr (by show M.getD k 0 ≤ _; omega))⟩
  · obtain ⟨r6, r7, r8, -⟩ := leaf_regs hl (l := [(.r10, .var 25), (.r8, .var 22), (.rdx, .var 23)]) (by decide +kernel)
    ev at r6 r7 r8
    exact insG_loop G hU k (mk hl.2.2 ⟨⟨r1, r2, r3⟩, r4, r6, r7, r8⟩) (hS.ins hk) (by omega)

/-- **The next two, if there are** (1081). -/
theorem insK_turn (C : Lst X 1081 (EF u M.length k) u (M) σ' v e gv rv gs st) (hk : k + 2 ≤ M.length) : Eventually (step1 Host.exe) (fun st' ↦ (Lst X 1087 (EA u M.length (k + 2)) u (M) σ' v e gv rv gs st' ∧ k + 2 < M.length) ∨ Lst X 1058 (fun _ ↦ True) u (M) σ' v e gv rv gs st' ∧ k + 2 = M.length) st := by
  obtain ⟨⟨hax, hsi, hdi⟩, hcx⟩ := C.ext
  have hsz := C.sizes
  refine lst_walk (A := insKT) (vs := [0, 0, u.ptr, 0, 0, at8 u M.length, at8 u (k + 1), 0, at8 u k, 0, 0, reg X.c.m0 .r8, X.P.tables]) (rs := []) G C wInsK rfl trivial trivial rfl rfl rfl rfl ⟨hax, hsi, hdi, hcx, trivial⟩ trivial rfl trivial rfl rfl ⟨trivial, trivial, trivial⟩
    ⟨.inl ⟨by decide +kernel, fun st1 hl mk ↦ ?_⟩, .inl ⟨by decide +kernel, fun st1 hl mk ↦ ?_⟩, trivial⟩
  all_goals
    obtain ⟨c1, -⟩ := hl.2.1
    ev at c1
    rw [show 16#64 + at8 u k = at8 u (k + 2) by word] at c1
    rw [off_eq (by omega) (by omega)] at c1
  · exact .done _ (.inr ⟨mk hl.2.2 trivial, by omega⟩)
  · obtain ⟨r1, r2, r3, r4, r5, -⟩ := leaf_regs hl (l := [(.rax, .var 21), (.rsi, .var 24), (.rdi, .bin .add .W64 (.lit 16) (.var 25)), (.rcx, .bin .add .W64 (.lit 16) (.var 27)), (.rdx, .bin .add .W64 (.var 27) (.lit 8))]) (by decide +kernel)
    ev at r1 r2 r3 r4 r5
    exact .done _ (.inl ⟨mk hl.2.2 ⟨⟨r1, r2, r3.trans (by word)⟩, r4.trans (by word), r5.trans (by word)⟩, by omega⟩)

/-- **All are inserted** (1087 to 1058). -/
theorem ins_loop (C : Lst X 1087 (EA u M.length (k + 1)) u (M) σ' v e gv rv gs st) (hS : SrtTo U (k + 1) M) (hk : k + 1 < M.length) (h2 : (M.length - (k + 1)) % 2 = 0) :
    Eventually (step1 Host.exe) (fun st' ↦ ∃ M', Lst X 1058 (fun _ ↦ True) u (M') σ' v e gv rv gs st' ∧ SrtTo U M'.length M') st := by
  refine loop_down (Inv := fun n st ↦ ∃ k M, n = U.length - k ∧ Lst X 1087 (EA u M.length (k + 1)) u (M) σ' v e gv rv gs st ∧ SrtTo U (k + 1) M ∧ k + 1 < M.length ∧ (M.length - (k + 1)) % 2 = 0) (fun n st ⟨k, M, hn, C, hS, hk, h2⟩ ↦ ?_) _ st ⟨k, M, rfl, C, hS, hk, h2⟩
  have l0 := hS.2.2.length_eq
  refine (insA_turn G hU C hS hk).bind fun _ ⟨M1, C1, h1⟩ ↦ ?_
  have l1 := h1.2.2.length_eq
  refine (insF_turn G hU C1 h1 (by omega)).bind fun _ ⟨M2, C2, h3⟩ ↦ ?_
  have l2 := h3.2.2.length_eq
  refine (insK_turn G hU C2 (by omega)).mono fun _ hx ↦ ?_
  rcases hx with ⟨C3, h4⟩ | ⟨C3, h4⟩
  · exact .inl ⟨U.length - (k + 2), by omega, k + 2, M2, rfl, C3, h3, h4, by omega⟩
  · exact .inr ⟨M2, C3, by rw [← h4]; exact h3⟩

omit hU in
/-- **One or two are sorted** (1055). -/
theorem srt2_turn (hU : ∀ x ∈ U, x < 2 ^ 52) (C : Lst X 1055 (fun m ↦ reg m .rbx = BitVec.ofNat 64 (M.length) ∧ reg m .rax = u.ptr ∧ reg m .rcx = at8 u (k + 1) ∧ reg m .rdx = at8 u k) u (M) σ' v e gv rv gs st) (hS : SrtTo U (k + 1) M) (hk : k + 1 ≤ M.length) (h3 : 2 ≤ M.length) (h4 : (M.length - (k + 1)) % 2 = 0) (h5 : M.length = 2 → k = 1) (h6 : k ≤ 1) :
    Eventually (step1 Host.exe) (fun st' ↦ ∃ M', Lst X 1058 (fun _ ↦ True) u (M') σ' v e gv rv gs st' ∧ SrtTo U M'.length M') st := by
  obtain ⟨hbx, hax, hcx, hdx⟩ := C.ext
  have hsz := C.sizes
  refine lst_walk (A := srt2T) (vs := [0, BitVec.ofNat 64 (M.length), u.ptr, at8 u (k + 1), 0, at8 u k, 0, 0, 0, 0, 0, reg X.c.m0 .r8, X.P.tables]) (rs := []) G C wSrt2 rfl trivial trivial rfl rfl rfl rfl ⟨hbx, hax, hcx, hdx, trivial⟩ trivial rfl trivial rfl rfl ⟨trivial, trivial, trivial⟩
    ⟨.inl ⟨by decide +kernel, fun st1 hl mk ↦ ?_⟩, .inl ⟨by decide +kernel, fun st1 hl mk ↦ ?_⟩, trivial⟩
  all_goals
    obtain ⟨c1, -⟩ := hl.2.1
    ev at c1
    rw [num_eq (by omega) (by decide)] at c1
  · obtain ⟨r1, r2, r3, r4, r5, -⟩ := leaf_regs hl (l := [(.rax, .var 21), (.rsi, .bin .add .W64 (.var 21) (.bin .mul .W64 (.var 20) (.lit 8))), (.rdi, .bin .add .W64 (.var 22) (.lit 8)), (.rcx, .var 22), (.rdx, .var 24)]) (by decide +kernel)
    ev at r1 r2 r3 r4 r5
    rw [← BitVec.ofNat_mul] at r2
    exact ins_loop G hU (mk hl.2.2 ⟨⟨r1, r2.trans (by word), r3.trans (by word)⟩, r4, r5⟩) hS (by omega) h4
  · exact .done _ ⟨M, mk hl.2.2 trivial, by rw [c1]; have := h5 c1; subst this; exact hS⟩

omit hU in
/-- **The sort** (1024 to 1058). -/
theorem srt1_turn {Sr : Nat} (hs : UsizeSorts X.c.rt Sr) (hSr : Sr + 3840 + 112 ≤ X.c.S) (hU : ∀ x ∈ U, x < 2 ^ 52) (C : Lst X 1024 (fun m ↦ reg m .rbx = BitVec.ofNat 64 U.length ∧ reg m .rax = u.ptr) u (U) σ' v e gv rv gs st) (h2 : 2 ≤ U.length) :
    Eventually (step1 Host.exe) (fun st' ↦ ∃ σ' M, Lst X 1058 (fun _ ↦ True) u (M) σ' v e gv rv gs st' ∧ M.Pairwise (· ≤ ·) ∧ M.Perm U) st := by
  obtain ⟨hbx, hax⟩ := C.ext
  have hsz := C.sizes
  have h1 := srtTo_one (M := U) (by omega)
  have b0 := hU _ (h1.mem (i := 0) (by omega))
  have b1 := hU _ (h1.mem (i := 1) (by omega))
  have fin : ∀ {st}, (∃ M', Lst X 1058 (fun _ ↦ True) u (M') σ' v e gv rv gs st ∧ SrtTo U M'.length M') → ∃ σ' M, Lst X 1058 (fun _ ↦ True) u (M) σ' v e gv rv gs st ∧ M.Pairwise (· ≤ ·) ∧ M.Perm U := fun ⟨M', C, h⟩ ↦ ⟨σ', M', C, h.all⟩
  refine lst_walk (A := srt1T) (vs := [0, BitVec.ofNat 64 U.length, at8 u 0, BitVec.ofNat 64 (U.getD 0 0), BitVec.ofNat 64 (U.getD 1 0), 0, 0, 0, 0, 0, 0, reg X.c.m0 .r8, X.P.tables]) (rs := [(at8 u 0, 16)]) G C wSrt1 rfl ⟨⟨0, 2, rfl, by decide, by omega⟩, trivial⟩ ⟨trivial, trivial⟩ rfl rfl rfl rfl ⟨hbx, hax.trans (by ev; exact off_zero.symm), trivial⟩ ⟨C.word (a := 0) (b := 0) (by omega) rfl, C.word (a := 0) (b := 1) (by omega) rfl, trivial⟩ rfl trivial rfl rfl ⟨rfl, trivial, trivial, trivial, trivial⟩
    ⟨.inr (.inr ⟨0, depth X.c.m0 + 8, by omega, by decide +kernel, fun st1 hl hr1 k1 s1 ↦ ?_⟩), .inl ⟨by decide +kernel, fun st1 hl mk ↦ ?_⟩, .inl ⟨by decide +kernel, fun st1 hl mk ↦ ?_⟩, .inr (.inl ⟨0, 2, 1, U.getD 0 0, .var 22, rfl, by omega, by decide, by decide +kernel, rfl, fun st1 hl mk ↦ ?_⟩), trivial⟩
  all_goals
    obtain ⟨r1, -⟩ := leaf_regs hl (l := [(.rbx, .var 20)]) (by decide +kernel)
    ev at r1
  -- `ipnsort`.
  · obtain ⟨c1, -⟩ := hl.2.1
    obtain ⟨d1, d2, r2, r3, -⟩ := leaf_regs hl (l := [(.rdi, .ptr 1 0), (.rsi, .var 20), (.r14, .var 30), (.r15, .var 31)]) (by decide +kernel)
    ev at c1 d1 d2 r2 r3
    rw [ofNat_word (by omega), show (21#64 : BitVec 64).toNat = 21 from rfl] at c1
    have hb1 : Buf st1.data.dmem u 1 oneR U := C.buf.same fun b hx ↦ s1.blocks.same (by simp only [List.mem_append]; tauto) le_rfl
    refine sort_step G hs hSr k1 hb1 (fun x hx ↦ (hU x hx).trans (by decide)) (by omega) hl.2.2.1 (d1.trans off_zero) d2 hr1 fun st2 σ2 M' k2 a2 hb2 hp2 ho2 ↦ ?_
    have s2 := s1.trans (Stay.after a2) parts_sub
    have q := fun {r x} (hc : calleeSaved r = true) (h : reg st1.data r = x) ↦ (a2.regs r hc).trans h
    have C2 : Lst X 1179 (fun _ ↦ True) u M' σ2 v e gv rv gs st2 := ⟨a2.pc.trans hl.2.2.2, C.parts.step G s2 k2 (fun _ h ↦ h) a2.reach, C.hdr.stay s2, hb2, by rw [hp2.length_eq]; exact s2.word (os := [720]) rfl (.head _) C.len, q rfl r2, q rfl r3, trivial⟩
    refine lst_walk (A := srtBackT) (vs := [0, 0, u.ptr, 0, 0, 0, 0, 0, 0, 0, 0, reg X.c.m0 .r8, X.P.tables]) (rs := []) G C2 wSrtBack rfl trivial trivial rfl rfl rfl rfl trivial trivial rfl trivial rfl rfl ⟨trivial, trivial⟩ ⟨.inl ⟨by decide +kernel, fun st3 hl3 mk3 ↦ ?_⟩, trivial⟩
    exact .done _ ⟨σ2, M', mk3 hl3.2.2 trivial, ho2, hp2⟩
  -- An odd number.
  · obtain ⟨c1, -⟩ := hl.2.1
    have c1 := (congrArg (! ·) (even8' U.length)).symm.trans c1
    ev at c1
    obtain ⟨r2, r3, r4, -⟩ := leaf_regs hl (l := [(.rax, .ptr 1 0), (.rcx, .ptr 1 8), (.rdx, .ptr 1 0)]) (by decide +kernel)
    ev at r2 r3 r4
    exact (srt2_turn G (k := 0) hU (mk hl.2.2 ⟨r1, r2.trans off_zero, r3.trans (by word), r4⟩) h1 (by omega) h2 (by omega) (by omega) (by omega)).mono fun _ h ↦ fin h
  all_goals
    obtain ⟨c2, c1, -⟩ := hl.2.1
    have c1 := (congrArg (! ·) (even8' U.length)).symm.trans c1
    ev at c1 c2
    rw [ofNat_word (by omega), ofNat_word (by omega)] at c2
  · obtain ⟨r2, r3, r4, -⟩ := leaf_regs hl (l := [(.rax, .ptr 1 0), (.rcx, .ptr 1 16), (.rdx, .ptr 1 8)]) (by decide +kernel)
    ev at r2 r3 r4
    exact (srt2_turn G (k := 1) hU (mk hl.2.2 ⟨r1, r2.trans off_zero, r3.trans (by word), r4.trans (by word)⟩) (h1.more (by omega) (.inr (by show U.getD 0 0 ≤ _; omega))) (by omega) h2 (by omega) (by omega) (by omega)).mono fun _ h ↦ fin h
  -- The first two change places.
  · obtain ⟨r2, r3, r4, -⟩ := leaf_regs hl (l := [(.rax, .ptr 1 0), (.rcx, .var 23), (.rdx, .ptr 1 8)]) (by decide +kernel)
    ev at r2 r3 r4
    have hI := (h1.ins (by omega)).shift (q := 0) (by omega)
    have hD := hI.done (.inl rfl)
    have C1 := mk (E' := fun m ↦ reg m .rbx = BitVec.ofNat 64 U.length ∧ reg m .rax = at8 u 0 + BitVec.ofInt 64 0 ∧ reg m .rcx = BitVec.ofNat 64 (U.getD 1 0) ∧ reg m .rdx = at8 u 1) hl.2.2 ⟨r1, r2.trans (by ev), r3, r4.trans (by word)⟩
    have e1 : (U.set (0 + 1) (U.getD 0 0)).length = U.length := List.length_set ..
    refine lst_walk (A := srtSwT) (vs := [at8 u 0, BitVec.ofNat 64 U.length, u.ptr, 0, BitVec.ofNat 64 (U.getD 1 0), at8 u 1, 0, 0, 0, 0, 0, reg X.c.m0 .r8, X.P.tables]) (rs := [(at8 u 0, 8)]) G C1 wSrtSw rfl ⟨⟨0, 1, rfl, by decide, by omega⟩, trivial⟩ ⟨trivial, trivial⟩ rfl rfl rfl rfl
      ⟨C1.ext.1, C1.ext.2.1, C1.ext.2.2.1, C1.ext.2.2.2, trivial⟩ trivial rfl trivial rfl rfl ⟨trivial, trivial⟩ ⟨.inr (.inl ⟨0, 1, 0, U.getD 1 0, .var 23, rfl, by omega, by decide, by decide +kernel, rfl, fun st3 hl3 mk3 ↦ ?_⟩), trivial⟩
    obtain ⟨z1, z2, z3, z4, -⟩ := leaf_regs hl3 (l := [(.rbx, .var 20), (.rax, .ptr 1 0), (.rcx, .ptr 1 16), (.rdx, .var 24)]) (by decide +kernel)
    ev at z1 z2 z3 z4
    have e2 : ((U.set (0 + 1) (U.getD 0 0)).set 0 (U.getD 1 0)).length = U.length := by rw [List.length_set, List.length_set]
    exact (srt2_turn G (k := 1) hU (mk3 hl3.2.2 ⟨by rw [e2]; exact z1, z2.trans off_zero, z3.trans (by word), z4⟩) hD (by rw [e2]; omega) (by rw [e2]; omega) (by rw [e2]; omega) (fun _ ↦ rfl) (by omega)).mono fun _ h ↦ fin h

omit hU in
/-- **The columns are below the table's width.** -/
public theorem cols_lt (ha : gs = groupLoop X.n (edgesOf X.t.prods).length (edgesOf X.t.prods)) : ∀ x ∈ usedCols (linOf X.t.coeffs) gs, x < 2 ^ 52 := fun x hx ↦ by
  have hn := G.sizes
  have he : ∀ y ∈ edgesOf X.t.prods, y.1 < X.n ∧ y.2.1 < X.n := fun y hy ↦ (all_facts G).1 y (List.mem_filter.mp (by rwa [edgesOf_eq] at hy)).1
  rcases List.mem_append.mp hx with hx | hx
  · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    exact (linOf_lt y hy).trans hn.2.2.1
  · rw [ha] at hx
    exact (groups_lt hn.2.1 _ _ he x hx).trans hn.2.2.1

omit hU in
/-- **The list is sorted, or too short for it** (964 to 1058 or 969). -/
public theorem sort_part {Sr : Nat} (hs : UsizeSorts X.c.rt Sr) (hSr : Sr + 3840 + 112 ≤ X.c.S) (ha : gs = groupLoop X.n (edgesOf X.t.prods).length (edgesOf X.t.prods)) (C : Unsorted X u σ' v e gv rv gs st) :
    Eventually (step1 Host.exe) (fun st' ↦ Sorted X v e gv rv gs st' ∨ Lst X 969 (fun _ ↦ True) u (usedCols (linOf X.t.coeffs) gs) σ' v e gv rv gs st' ∧ (usedCols (linOf X.t.coeffs) gs).length < 2) st := by
  have hU := cols_lt G ha
  have hT := cols_len G ha
  have B := C.parts.bld
  generalize hV : usedCols (linOf X.t.coeffs) gs = V at *
  have hbuf := C.buf
  have hlen := C.len
  have hbx := C.rbx
  rw [hV] at hbuf hlen hbx
  refine form_walk (A := srt0T) (vs := [0, BitVec.ofNat 64 V.length, u.ptr, 0, 0, 0, 0, 0, 0, 0, 0, reg X.c.m0 .r8, X.P.tables]) (rs := []) (bs := []) G (B.kept G) B.body.rbp wSrt0 rfl trivial trivial C.pc rfl ⟨hbx, C.rax, trivial⟩ ⟨frame_in G.H rfl (.of B.base.words0.ps rfl), frame_in G.H rfl (.of B.base.buf.2.2 rfl), trivial⟩ trivial trivial
    (fun _ h ↦ by cases h) rfl rfl ⟨trivial, trivial, trivial⟩ B.reach ⟨⟨8, [], depth X.c.m0, by omega, .inl ⟨by decide +kernel, fun st1 hl hr1 k1 s1 ↦ ?_⟩⟩, ⟨8, [], depth X.c.m0, by omega, .inl ⟨by decide +kernel, fun st1 hl hr1 k1 s1 ↦ ?_⟩⟩, trivial⟩
  all_goals
    obtain ⟨c1, -⟩ := hl.2.1
    obtain ⟨r1, r2, r3, r4, -⟩ := leaf_regs hl (l := [(.rbx, .var 20), (.rax, .var 21), (.r14, .var 30), (.r15, .var 31)]) (by decide +kernel)
    ev at c1 r1 r2 r3 r4
    rw [ofNat_word (by omega), show (2#64 : BitVec 64).toNat = 2 from rfl] at c1
    have mk := fun {j E} (hpc : st1.pc = Host.addrOf (X.k + j)) (hE : E st1.data) ↦ (⟨hpc, C.parts.quiet G s1 k1 hr1, C.hdr.stay s1, hbuf.same fun b hx ↦ s1.blocks.same (by simp only [List.mem_append]; tauto) le_rfl, s1.word (os := [720]) rfl (.head _) hlen, r3, r4, hE⟩ : Lst X j E u V σ' v e gv rv gs st1)
  · refine (srt1_turn G hs hSr hU (mk hl.2.2 ⟨r1, r2⟩) (by omega)).mono fun _ ⟨σ2, M, h1, h2, h3⟩ ↦ .inl ⟨σ2, u, M, h1, h2, ?_, by rw [h3.length_eq]; omega⟩
    rw [hV]; exact h3
  · exact .done _ (.inr ⟨mk hl.2.2 trivial, by omega⟩)

#guard_axioms sort_part

end

end ProverAsm.Bus.X64.Table.Prove.Form
