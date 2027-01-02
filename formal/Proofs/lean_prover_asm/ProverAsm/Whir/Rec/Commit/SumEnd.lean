module

public import ProverAsm.Whir.Rec.Commit.Sum
import all ProverAsm.Whir.Rec.Commit.Walks5
import ProverAsm.Commit.X64.Keep.PlanArith
import ProverAsm.Heavy

/-!
# A level's next commitment: the slots' sum from the first slot to the value

- `sum_last` (3169 to 3184): the last slot, where the number of slots is odd.
- `sum_start` (3074 to 3184): the sum of all slots.
- `sum_free` (3184 to 3193): the slots' block is freed.
- `slots_sum`: the three together. The value's words are in R14, R11 and R13.
-/

namespace ProverAsm.Whir.Rec.Commit

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Whir
open ProverAsm.Whir.Rec.Kit ProverAsm.Statement.Whir.X64
open ProverAsm.Whir.X64.RecDrain (OptEAt)
open ProverAsm.Statement.Whir (proverStateBytes)
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol

set_option linter.unusedSectionVars false

public section

section
variable [Host] {rt : Runtime} {S Sr : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {blocks : List (BitVec 64 × Nat)} {ps : BitVec 64} {a : RecArgs} {W : Array E}
  {m0 : MachineData} {d1 : DataMem} {own : List (BitVec 64 × Nat)} {lines' : Nat → BitVec 64 × Nat} {k : Nat} {st s0 : MachineState} {buf : BitVec 64} {n : Nat} {vs : Nat → Option E}

/-- **The sum `y` is made** (3184), or the sum of all slots but the last (3169). RSI is the slots' capacity. -/
structure SumAt (rt : Runtime) (S : Nat) (σ : RtState) (T : Nat) (pool wp tb cell : BitVec 64) (sc : Scratches) (blocks : List (BitVec 64 × Nat)) (ps : BitVec 64) (m0 : MachineData) (d1 : DataMem)
    (own : List (BitVec 64 × Nat)) (σ' : RtState) (lines' : Nat → BitVec 64 × Nat) (n : Nat) (y : E) (st : MachineState) : Prop where
  mid : Mid rt S σ T pool wp tb cell sc blocks ps m0 d1 own recFrame σ' lines' own [] st.data
  regs : SumRegs m0 st
  rsi : reg st.data .rsi = BitVec.ofNat 64 n
  r14 : reg st.data .r14 = ew y 0
  r11 : reg st.data .r11 = ew y 1
  r13 : reg st.data .r13 = ew y 2

/-- **The last slot** (3169 to 3184). -/
theorem sum_last (H : Home rt S σ T pool wp tb cell sc blocks ps m0) (hAr : Args σ T pool wp tb cell sc blocks ps m0 8) (hS : recFrame + 8 ≤ S) (hp : Placed recCode k)
    (hb : (buf, 128 * (n + 1)) ∈ own) (hv : ∀ i < n + 1, OptEAt d1 (off buf (128 * i)) (vs i) ∧ Mapped d1 (off buf (128 * i)) 32)
    (h : SumAt rt S σ T pool wp tb cell sc blocks ps m0 d1 own σ' lines' (n + 1) (optSum vs n) st) (rax : reg st.data .rax = off buf (128 * n)) (hpc : st.pc = Host.addrOf (k + 3169)) (hr : Reaches s0 st)
    {R : MachineState → Prop}
    (cont : ∀ st', SumAt rt S σ T pool wp tb cell sc blocks ps m0 d1 own σ' lines' (n + 1) (optSum vs (n + 1)) st' → st'.pc = Host.addrOf (k + 3184) → Reaches s0 st' → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  have hk := h.mid.kept
  obtain ⟨t, w0, w1, w2, h1⟩ := slot_read hb h.mid.same hv (i := n) (by omega)
  have hro := own_readOk H hAr hS hk (o := 128 * n) (n := 32) hb (by decide) (by omega)
  have hA : Reads atS1 recFrame 8 S m0 st.data.dmem (gS m0 (n + 1) (off buf (128 * n)) 0 buf 0 0 (optSum vs n) ![t, w0, w1, w2] ![0, 0, 0, 0]) [(off buf (128 * n), 32)] := reads1 rfl rfl rfl hro
  have oz : off (off buf (128 * n)) 0 = off buf (128 * n) := BitVec.add_zero _
  have sum1 : optSum vs (n + 1) = optSum vs n + (vs n).getD 0 := rfl
  have c50 : ∀ b, CmpOp.apply .eq .W8 (BinOp.apply .and .W8 (Sym.bytesOf t 0 1) (BitVec.ofNat 64 1)) (BitVec.ofNat 64 0) = b →
      (b = true ∧ vs n = none) ∨ (b = false ∧ ∃ x, vs n = some x ∧ w0 = ew x 0 ∧ w1 = ew x 1 ∧ w2 = ew x 2) := fun b h ↦ by
    rcases h1.val with ⟨e, rfl⟩ | ⟨x, e, rfl, e'⟩
    · exact .inl ⟨h.symm.trans tag_none, e⟩
    · exact .inr ⟨h.symm.trans tag_some, x, e, e'⟩
  refine walk1 H hAr hS hp hk wS1 hA rfl rfl rfl rfl hpc ?_ ?_ ⟨trivial, trivial, trivial⟩ hr ⟨fun st' hl hr' ↦ ?_, fun st' hl hr' ↦ ?_, trivial⟩
  · intro p hp'
    simp only [atS1, List.mem_cons, List.not_mem_nil, or_false] at hp'
    rcases hp' with rfl | rfl | rfl | rfl | rfl
    · exact .inl rfl
    · exact .inr (.inl ⟨rfl, rax⟩)
    · exact .inr (.inr h.r14)
    · exact .inr (.inr h.r11)
    · exact .inr (.inr h.r13)
  · intro w hw
    simp only [atS1, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl
    · exact .inr ⟨rfl, by decide, by rw [oz]; exact h1.tag⟩
    · exact .inr ⟨rfl, by decide, h1.h0⟩
    · exact .inr ⟨rfl, by decide, h1.h1⟩
    · exact .inr ⟨rfl, by decide, h1.h2⟩
  · obtain ⟨hM, rg, -⟩ := leafR H hAr hS hk hA hl (f' := recFrame) (o := 8) rfl (by omega) (lim := []) (by decide) (by decide)
    have g1 : vs n = none := (c50 true hl.2.1.1).elim (·.2) fun h ↦ absurd h.1 (by decide)
    have e : optSum vs (n + 1) = optSum vs n + 0 := by rw [sum1, g1]; rfl
    have e0 : ∀ j, ew (optSum vs (n + 1)) j = ew (optSum vs n) j := fun j ↦ by rw [e, ew_add, ew_zero, BitVec.xor_zero]
    exact cont st' ⟨h.mid.trans hM, ⟨(rg .rbx rfl).trans h.regs.rbx, (rg .r12 rfl).trans h.regs.r12, (rg .r15 rfl).trans h.regs.r15⟩, (rg .rsi rfl).trans h.rsi, (rg .r14 rfl).trans (e0 0).symm, (rg .r11 rfl).trans (e0 1).symm,
      (rg .r13 rfl).trans (e0 2).symm⟩ hl.2.2 hr'
  · obtain ⟨hM, rg, -⟩ := leafR H hAr hS hk hA hl (f' := recFrame) (o := 8) rfl (by omega) (lim := []) (by decide) (by decide)
    obtain ⟨x, g1, rfl, rfl, rfl⟩ := (c50 false hl.2.1.1).elim (fun h ↦ absurd h.1 (by decide)) (·.2)
    have e0 : ∀ j, ew (optSum vs (n + 1)) j = BinOp.apply .xor .W64 (ew (optSum vs n) j) (ew x j) := fun j ↦ by rw [sum1, g1, Option.getD_some, ew_add, xor64]
    exact cont st' ⟨h.mid.trans hM, ⟨(rg .rbx rfl).trans h.regs.rbx, (rg .r12 rfl).trans h.regs.r12, (rg .r15 rfl).trans h.regs.r15⟩, (rg .rsi rfl).trans h.rsi, (rg .r14 rfl).trans (e0 0).symm, (rg .r11 rfl).trans (e0 1).symm,
      (rg .r13 rfl).trans (e0 2).symm⟩ hl.2.2 hr'

/-- **The sum of all slots** (3074 to 3184). -/
theorem sum_start (H : Home rt S σ T pool wp tb cell sc blocks ps m0) (hAr : Args σ T pool wp tb cell sc blocks ps m0 8) (hS : recFrame + 8 ≤ S) (hp : Placed recCode k)
    (hb : (buf, 128 * n) ∈ own) (h0 : 0 < n) (hn : n < 2 ^ 57) (hv : ∀ i < n, OptEAt st.data.dmem (off buf (128 * i)) (vs i) ∧ Mapped st.data.dmem (off buf (128 * i)) 32)
    (hk : CallKept rt S σ T pool wp tb cell sc recFrame blocks ps m0 σ' lines' own st.data) (r14 : reg st.data .r14 = BitVec.ofNat 64 (128 * n)) (r15 : reg st.data .r15 = BitVec.ofNat 64 n)
    (w16 : FrWord m0 16 buf.toNat st.data) (w96 : FrWord m0 96 n st.data) (hpc : st.pc = Host.addrOf (k + 3074)) (hr : Reaches s0 st) {R : MachineState → Prop}
    (cont : ∀ st', SumAt rt S σ T pool wp tb cell sc blocks ps m0 st.data.dmem own σ' lines' n (optSum vs n) st' → st'.pc = Host.addrOf (k + 3184) → Reaches s0 st' → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  have e14 : BinOp.apply .add .W64 (BitVec.ofNat 64 18446744073709551488) (BitVec.ofNat 64 (128 * n)) = BitVec.ofNat 64 (128 * (n - 1)) := by
    rw [ProverAsm.Commit.X64.Keep.add_nat]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    omega
  have c25 : ∀ b, CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (BitVec.ofNat 64 n) (BitVec.ofNat 64 n)) (BitVec.ofNat 64 0) = b → b = false := fun b h ↦ by
    simp only [BinOp.apply, low_W64, ext_W64, BitVec.and_self] at h
    rw [ProverAsm.Commit.X64.Keep.eq_nat (by omega) (by decide)] at h
    rw [← h]
    exact decide_eq_false (by omega)
  have c26 : ∀ b, CmpOp.apply .eq .W64 (BinOp.apply .add .W64 (BitVec.ofNat 64 18446744073709551488) (BitVec.ofNat 64 (128 * n))) (BitVec.ofNat 64 0) = b → b = decide (n = 1) := fun b h ↦ by
    rw [e14, ProverAsm.Commit.X64.Keep.eq_nat (by omega) (by decide)] at h
    rw [← h]
    congr 1
    exact propext (by omega)
  have lst : ∀ st', SumAt rt S σ T pool wp tb cell sc blocks ps m0 st.data.dmem own σ' lines' n (optSum vs (n - 1)) st' → reg st'.data .rax = off buf (128 * (n - 1)) → st'.pc = Host.addrOf (k + 3169) → Reaches s0 st' →
      Eventually (step1 Host.exe) R st' := fun st' h' hrax hpc' hr' ↦ by
    obtain ⟨j, rfl⟩ : ∃ j, n = j + 1 := ⟨n - 1, by omega⟩
    exact sum_last H hAr hS hp hb hv h' hrax hpc' hr' cont
  refine walk0 (g := gS m0 n 0 (BitVec.ofNat 64 (128 * n)) buf 0 0 0 ![0, 0, 0, 0] ![0, 0, 0, 0]) H hAr hS hp hk wO4 rfl rfl rfl rfl rfl rfl hpc ?_ ?_ ⟨trivial, trivial, trivial, trivial⟩ hr
    ⟨fun st' hl hr' ↦ ?_, fun st' hl hr' ↦ ?_, fun st' hl hr' ↦ ?_, trivial⟩
  · intro p hp'
    simp only [atO4, List.mem_cons, List.not_mem_nil, or_false] at hp'
    rcases hp' with rfl | rfl | rfl
    · exact .inl rfl
    · exact .inr (.inr r14)
    · exact .inr (.inr r15)
  · intro w hw
    simp only [atO4, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · exact ⟨rfl, rfl, by decide, w16⟩
    · exact ⟨rfl, rfl, by decide, word_nat w96⟩
  · exact absurd (c25 true hl.2.1.1) (by decide)
  · -- One slot.
    obtain ⟨hM, -, rg, rp⟩ := leaf0 H hAr hS hk rfl rfl hl (f' := recFrame) (o := 8) rfl (by omega) (lim := []) (by decide) (by decide)
    have h1 : n = 1 := of_decide_eq_true (c26 true hl.2.1.1).symm
    have hz : optSum vs (n - 1) = 0 := by rw [h1]; rfl
    refine lst st' ⟨hM, ⟨rp .rbx rfl, rg .r12 rfl, rp .r15 rfl⟩, rg .rsi rfl, ?_, ?_, ?_⟩ ?_ hl.2.2 hr'
    · rw [hz]; exact rg .r14 rfl
    · rw [hz]; exact rg .r11 rfl
    · rw [hz]; exact rg .r13 rfl
    · rw [h1]
      exact (rg .rax rfl).trans (BitVec.add_zero _).symm
  · obtain ⟨hM, -, rg, rp⟩ := leaf0 H hAr hS hk rfl rfl hl (f' := recFrame) (o := 8) rfl (by omega) (lim := []) (by decide) (by decide)
    have h1 : n ≠ 1 := of_decide_eq_false (c26 false hl.2.1.1).symm
    refine pairs_loop H hAr hS hp hb hn hv (fun st2 hP hpc2 hr2 ↦ ?_) (n / 2) 0 st' (by omega) (by omega)
      ⟨hM, ⟨rp .rbx rfl, rg .r12 rfl, rp .r15 rfl⟩, (rg .rax rfl).trans (BitVec.add_zero _).symm, ?_, (rg .r14 rfl).trans e14, rg .rbp rfl, rg .r11 rfl, rg .r13 rfl⟩ hl.2.2 hr'
    swap
    · refine (rg .rcx rfl).trans ?_
      refine Eq.trans ?_ (pairs_nat h0 hn)
      rw [← e14]
      rfl
    -- After the loop: one slot is left where their number is odd.
    have w2 : FrWord m0 96 n st2.data := hP.mid.word w96 rfl (by decide)
    have cp : ∀ b, (!(low .W8 (BinOp.apply .and .W8 (BitVec.ofNat 64 (128 * (n - 1))) (BitVec.ofNat 64 (128 * (n - 1))))).msb) = b → b = !decide ((n - 1) % 2 = 1) := fun b h ↦ by rw [← h, parity]
    refine walk0 (g := gS m0 n 0 (BitVec.ofNat 64 (128 * (n - 1))) buf 0 (off buf (128 * (2 * (n / 2)))) (optSum vs (2 * (n / 2))) ![0, 0, 0, 0] ![0, 0, 0, 0]) H hAr hS hp hP.mid.kept wS rfl rfl rfl rfl rfl rfl hpc2 ?_ ?_
      ⟨trivial, trivial, trivial⟩ hr2 ⟨fun st3 hl3 hr3 ↦ ?_, fun st3 hl3 hr3 ↦ ?_, trivial⟩
    · intro p hp'
      simp only [atS, List.mem_cons, List.not_mem_nil, or_false] at hp'
      rcases hp' with rfl | rfl | rfl | rfl | rfl | rfl
      · exact .inl rfl
      · exact .inr (.inr hP.rax)
      · exact .inr (.inr hP.r14)
      · exact .inr (.inr hP.rbp)
      · exact .inr (.inr hP.r11)
      · exact .inr (.inr hP.r13)
    · intro w hw
      simp only [atS, List.mem_cons, List.not_mem_nil, or_false] at hw
      subst hw
      exact ⟨rfl, rfl, by decide, word_nat w2⟩
    all_goals obtain ⟨hM3, -, rg3, rp3⟩ := leaf0 H hAr hS hP.mid.kept rfl rfl hl3 (f' := recFrame) (o := 8) rfl (by omega) (lim := []) (by decide) (by decide)
    · have h2 := cp true hl3.2.1.1
      have h3 : 2 * (n / 2) = n - 1 := by
        have : ¬ (n - 1) % 2 = 1 := by simpa using h2.symm
        omega
      refine lst st3 ⟨hP.mid.trans hM3, ⟨(rg3 .rbx rfl).trans hP.regs.rbx, (rg3 .r12 rfl).trans hP.regs.r12, (rg3 .r15 rfl).trans hP.regs.r15⟩, rg3 .rsi rfl, ?_, ?_, ?_⟩ ?_ hl3.2.2 hr3
      all_goals rw [← h3]
      · exact rg3 .r14 rfl
      · exact rg3 .r11 rfl
      · exact rg3 .r13 rfl
      · exact rg3 .rax rfl
    · have h2 := cp false hl3.2.1.1
      have h3 : 2 * (n / 2) = n := by
        have : (n - 1) % 2 = 1 := by simpa using h2.symm
        omega
      have g0 : ∀ (r : Reg64) (j : Nat), reg st3.data r = ew (optSum vs (2 * (n / 2))) j → reg st3.data r = ew (optSum vs n) j := fun r j h ↦ by rwa [h3] at h
      exact cont st3 ⟨hP.mid.trans hM3, ⟨(rg3 .rbx rfl).trans hP.regs.rbx, (rg3 .r12 rfl).trans hP.regs.r12, (rg3 .r15 rfl).trans hP.regs.r15⟩, rg3 .rsi rfl, g0 _ 0 (rg3 .r14 rfl), g0 _ 1 (rg3 .r11 rfl),
        g0 _ 2 (rg3 .r13 rfl)⟩ hl3.2.2 hr3

/-- **The slots' block is freed** (3184 to 3193). -/
theorem sum_free (hE : RecEntry rt S σ T pool wp tb cell sc a W m0) (hI : RecImage S σ T pool wp tb cell sc a m0) (htb : sc.tbs 0 = tb) (hp : Placed recCode k) (hspec : FreeSpec rt Sr) (hSr : Sr + (recFrame + 8) ≤ S)
    (hb : (buf, 128 * n) ∈ own) (h0 : 0 < n) (hn : n < 2 ^ 57) {y : E} (h : SumAt rt S σ T pool wp tb cell sc (a.owned ++ a.psBufs.blocks) a.ps m0 d1 own σ' lines' n y st) (w16 : FrWord m0 16 buf.toNat st.data)
    (hpc : st.pc = Host.addrOf (k + 3184)) (hr : Reaches s0 st) {keep : List (BitVec 64 × Nat)} (hkeep : ∀ b ∈ keep, b ∈ own ∧ b ≠ (buf, 128 * n)) (hnd : keep.Nodup) {R : MachineState → Prop}
    (cont : ∀ (st' : MachineState) (σ'' : RtState), CallKept rt S σ T pool wp tb cell sc recFrame (a.owned ++ a.psBufs.blocks) a.ps m0 σ'' lines' keep st'.data → FrSame m0 recFrame frN (frOf [(0, 0, 8)]) d1 st'.data.dmem →
      OwnSame ((a.ps, proverStateBytes) :: keep) d1 st'.data.dmem → SumRegs m0 st' → reg st'.data .r14 = ew y 0 → reg st'.data .r11 = ew y 1 → reg st'.data .r13 = ew y 2 → st'.pc = Host.addrOf (k + 3193) → Reaches s0 st' →
      Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  have H := home_of hE hI htb
  have hAr := args_of hE hI
  have hS : recFrame + 8 ≤ S := by omega
  have hk := h.mid.kept
  obtain ⟨hro, hgw⟩ := got_readOk hE H hk (l := "free") (by decide)
  have hA : Reads atE recFrame 8 S m0 st.data.dmem (gS m0 n (gotAddr "free") 0 buf 0 0 y ![0, 0, 0, 0] ![0, 0, 0, 0]) [(gotAddr "free", 8)] := reads1 rfl rfl rfl hro
  refine ro_walk H hAr hA hk hS hp wE hpc ?_ ?_ ?_ ?_ ?_ rfl rfl ?_ hr ?_
  · intro q hq
    simp only [atE, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · rw [show (Sym.ptr 0 8) = Sym.ptr 0 ((0 + 8 : Nat) : Int) from rfl, hA.eval_ptr (k := k) 0]
      exact hk.rsp.trans (by unfold slot; simp)
    · exact h.rsi
    · exact h.r14
    · exact h.r11
    · exact h.r13
  · intro w hw hw0
    simp only [atE, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · exact ⟨rfl, by decide, w16⟩
    · exact absurd hw0 (by decide)
  · intro w hw hw0
    simp only [atE, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · exact absurd rfl hw0
    · intro i hi
      have := known_word (d := st.data) hgw hi
      show st.data.dmem.get? (gotAddr "free" + BitVec.ofNat 64 (0 + i)) = _
      rw [Nat.zero_add]
      exact this
  · intro q hq
    obtain rfl := List.mem_singleton.mp hq
    rfl
  · exact fun p hp' ↦ absurd hp' List.not_mem_nil
  · exact ⟨trivial, rfl, trivial⟩
  refine ⟨fun _ h _ ↦ ?_, fun st1 hl hr1 ↦ ?_, trivial⟩
  · exfalso
    have h : CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (BitVec.ofNat 64 n) (BitVec.ofNat 64 n)) (BitVec.ofNat 64 0) = true := h.2.1.1
    simp only [BinOp.apply, low_W64, ext_W64, BitVec.and_self] at h
    rw [ProverAsm.Commit.X64.Keep.eq_nat (by omega) (by decide)] at h
    have := of_decide_eq_true h
    omega
  have hpc1 : st1.pc = Kraken.label! "free" ∧ retOf st1.data = Host.addrOf (k + 3191) := hl.2.2
  obtain ⟨hM1, rg, -⟩ := leafR H hAr hS hk hA hl (f' := recFrame + 8) (o := 0) rfl (by omega) (lim := [(0, 0, 8)]) (by decide +kernel) (by decide)
  refine lib_step (hspec σ' (128 * n)) hpc1.1 (free_pre H hAr hM1.kept (by decide) (by decide) hSr hb (rg .rdi rfl)) hr1 fun st2 hpc2 hsp2 hq _ hr2 ↦ ?_
  obtain ⟨σ'', h1, h2, h3, h4⟩ := free_back H hAr hM1.kept (by decide) hSr hb (rg .rdi rfl) hq.1 hq.2 (rsp_back H hM1.kept hS hsp2) hkeep hnd
  refine walk0 (g := gS m0 n 0 0 buf 0 0 y ![0, 0, 0, 0] ![0, 0, 0, 0]) H hAr hS hp h1 wE1 rfl rfl rfl rfl rfl rfl (hpc2.trans hpc1.2) ?_ (fun w hw ↦ absurd hw List.not_mem_nil) ⟨trivial, trivial⟩ hr2
    ⟨fun st3 hl3 hr3 ↦ ?_, trivial⟩
  · intro p hp'
    simp only [atE1, List.mem_cons, List.not_mem_nil, or_false] at hp'
    rcases hp' with rfl | rfl | rfl
    · exact .inl rfl
    · exact .inr (.inr ((h4 .r14 rfl).trans (rg .r14 rfl)))
    · exact .inr (.inr ((h4 .rbp rfl).trans (rg .rbp rfl)))
  obtain ⟨hM3, -, rg3, -⟩ := leaf0 H hAr hS h1 rfl rfl hl3 (f' := recFrame) (o := 8) rfl (by omega) (lim := []) (by decide) (by decide)
  have sv : ∀ (r : Reg64), calleeSaved r = true → reg st3.data r = reg st2.data r → reg st1.data r = reg st.data r → reg st3.data r = reg st.data r := fun r c e1 e2 ↦ e1.trans ((h4 r c).trans e2)
  refine cont st3 σ'' hM3.kept ?_ (ownSame_cons (fun b hb q hq ↦ by
      obtain rfl := List.mem_singleton.mp hb
      exact ((hM3.state q hq).trans (h3 _ List.mem_cons_self q hq)).trans ((hM1.state q hq).trans (h.mid.state q hq))) ((h.mid.same.sub fun b hb ↦ (hkeep b hb).1).trans (((hM1.same.sub fun b hb ↦ (hkeep b hb).1).trans (h3.sub fun b hb ↦ List.mem_cons_of_mem _ hb)).trans hM3.same)))
    ⟨(sv .rbx rfl (rg3 .rbx rfl) (rg .rbx rfl)).trans h.regs.rbx, (sv .r12 rfl (rg3 .r12 rfl) (rg .r12 rfl)).trans h.regs.r12, (sv .r15 rfl (rg3 .r15 rfl) (rg .r15 rfl)).trans h.regs.r15⟩ (rg3 .r14 rfl) (rg3 .r11 rfl)
    ((rg3 .r13 rfl).trans ((h4 .r13 rfl).trans (rg .r13 rfl))) hl3.2.2 hr3
  exact (h.mid.frame.trans ((hM1.frame.trans h2).trans hM3.frame)).mono (by decide)

/-- **From 3074 to 3193: the slots are added and their block is freed.** `vs i`: what slot `i` holds. -/
theorem slots_sum (hE : RecEntry rt S σ T pool wp tb cell sc a W m0) (hI : RecImage S σ T pool wp tb cell sc a m0) (htb : sc.tbs 0 = tb) (hp : Placed recCode k) (hspec : FreeSpec rt Sr) (hSr : Sr + (recFrame + 8) ≤ S)
    (hb : (buf, 128 * n) ∈ own) (h0 : 0 < n) (hn : n < 2 ^ 57) (hv : ∀ i < n, OptEAt st.data.dmem (off buf (128 * i)) (vs i) ∧ Mapped st.data.dmem (off buf (128 * i)) 32)
    (hk : CallKept rt S σ T pool wp tb cell sc recFrame (a.owned ++ a.psBufs.blocks) a.ps m0 σ' lines' own st.data) (r14 : reg st.data .r14 = BitVec.ofNat 64 (128 * n)) (r15 : reg st.data .r15 = BitVec.ofNat 64 n)
    (w16 : FrWord m0 16 buf.toNat st.data) (w96 : FrWord m0 96 n st.data) (hpc : st.pc = Host.addrOf (k + 3074)) (hr : Reaches s0 st)
    {keep : List (BitVec 64 × Nat)} (hkeep : ∀ b ∈ keep, b ∈ own ∧ b ≠ (buf, 128 * n)) (hnd : keep.Nodup) {R : MachineState → Prop}
    (cont : ∀ (st' : MachineState) (σ'' : RtState), CallKept rt S σ T pool wp tb cell sc recFrame (a.owned ++ a.psBufs.blocks) a.ps m0 σ'' lines' keep st'.data →
      FrSame m0 recFrame frN (frOf [(0, 0, 8)]) st.data.dmem st'.data.dmem → OwnSame ((a.ps, proverStateBytes) :: keep) st.data.dmem st'.data.dmem → SumRegs m0 st' → reg st'.data .r14 = ew (optSum vs n) 0 → reg st'.data .r11 = ew (optSum vs n) 1 →
      reg st'.data .r13 = ew (optSum vs n) 2 → st'.pc = Host.addrOf (k + 3193) → Reaches s0 st' → Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st :=
  sum_start (home_of hE hI htb) (args_of hE hI) (by omega) hp hb h0 hn hv hk r14 r15 w16 w96 hpc hr fun _ h1 h2 h3 ↦ sum_free hE hI htb hp hspec hSr hb h0 hn h1 (h1.mid.word w16 rfl (by decide)) h2 h3 hkeep hnd cont

end

end

#guard_axioms slots_sum

end ProverAsm.Whir.Rec.Commit
