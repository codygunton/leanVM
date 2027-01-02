module

public import ProverAsm.Whir.Rec.Commit.Rows
public import ProverAsm.Whir.Rec.Commit.EncodePlan
import ProverAsm.Whir.Rec.Commit.SlotsNew
import ProverAsm.Commit.X64.Keep.Window
import ProverAsm.Commit.X64.Keep.PlanArith
import Elf.X64.Sym.Div
import ProverAsm.Whir.X64.FoldRows.Div
import all ProverAsm.Whir.Rec.Commit.Walks2
import all ProverAsm.Whir.Rec.Commit.WalksX
import ProverAsm.Heavy

/-!
# The encode with a gathered pass: from the plan to the call of `transform` (directives 2604 to 2698, x86-64)

- `rows_buffer`: the buffer of the codeword. `rows_div`: the check that its words are whole rows. `rows_enter`: the three records and the arguments.
- `rows_walk`: the three together.
-/

namespace ProverAsm.Whir.Rec.Commit

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Commit ProverAsm.Contract.Commit.Merkle ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Whir
open ProverAsm.Model.Merkle ProverAsm.Whir.Rec.Kit ProverAsm.Statement.Whir ProverAsm.Statement.Whir.X64
open LeanVM.Parameters LeanVM.Semantics

set_option linter.unusedSectionVars false

@[expose] public section

/-- The ghosts from directive 2604 to 2698: the rate, the message's words, its address, the codeword's buffer and its words. -/
def gA (m0 : MachineData) (L rate : Nat) (q w : BitVec 64) : Nat → BitVec 64
  | 17 => rspOf m0 - BitVec.ofNat 64 (recFrame + 8)
  | 21 => BitVec.ofNat 64 rate
  | 22 => BitVec.ofNat 64 rate
  | 26 => BitVec.ofNat 64 (3 * 2 ^ (L + 4))
  | 27 => q
  | 31 => w
  | 32 => BitVec.ofNat 64 (2 ^ (L + rate) * 48)
  | _ => 0

/-- The ranges that the last walk writes. -/
def limA3 : List (Nat × Nat × Nat) := [(0, 0, 16), (0, 296, 320), (0, 408, 441), (0, 3144, 3152)]

end

public section

theorem transform_callee : transformLabel ∈ recCallees := callee_mem 2698 (by decide +kernel) (by decide +kernel)

theorem site_transform : (2698, some transformLabel) ∈ callsIn recCode 0 recCode.length := site_mem 2698 (by decide +kernel)

theorem site_rows : (2622, some rustAllocLabel) ∈ callsIn recCode 0 recCode.length := site_mem 2622 (by decide +kernel)

/-- The code's check that the buffer's size is a layout. -/
theorem no_big {x : Nat} (h : x < 2 ^ 59) : (!CmpOp.apply .eq .W8 (BinOp.apply .or .W8
      (BinOp.apply .merge .W8 (BitVec.ofNat 64 9223372036854775800) (if ((!CmpOp.apply .ult .W64 (BitVec.ofNat 64 (x * 8)) (BitVec.ofNat 64 9223372036854775800)) &&
        (!CmpOp.apply .eq .W64 (BitVec.ofNat 64 (x * 8)) (BitVec.ofNat 64 9223372036854775800))) = true then BitVec.ofNat 64 1 else BitVec.ofNat 64 0))
      (BinOp.apply .merge .W8 (BitVec.ofNat 64 2305843009213693951) (if ((!CmpOp.apply .ult .W64 (BitVec.ofNat 64 x) (BitVec.ofNat 64 2305843009213693951)) &&
        (!CmpOp.apply .eq .W64 (BitVec.ofNat 64 x) (BitVec.ofNat 64 2305843009213693951))) = true then BitVec.ofNat 64 1 else BitVec.ofNat 64 0))) (BitVec.ofNat 64 0)) = false := by
  rw [above (by decide) (by omega), above (by decide) (by omega)]
  decide +kernel

section
variable [Host] {rt : Runtime} {S Sr : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {blocks : List (BitVec 64 × Nat)} {ps : BitVec 64}
  {m0 : MachineData} {own : List (BitVec 64 × Nat)} {lines' : Nat → BitVec 64 × Nat} {L rate k : Nat} {q w : BitVec 64} {st s0 : MachineState}

/-- **From 2604 to 2661: the codeword's buffer.** -/
theorem rows_buffer (H : Home rt S σ T pool wp tb cell sc blocks ps m0) (hAr : Args σ T pool wp tb cell sc blocks ps m0 8) (hp : Placed recCode k) (halloc : RustAllocSpec rt Sr) (hSr : Sr + (recFrame + 8) ≤ S)
    (hk : CallKept rt S σ T pool wp tb cell sc recFrame blocks ps m0 σ' lines' own st.data) (hN : L + rate ≤ 48) (hr24 : rate ≤ 24) (r8 : reg st.data .r8 = BitVec.ofNat 64 (3 * 2 ^ (L + 4))) (r13 : reg st.data .r13 = BitVec.ofNat 64 48)
    (r14 : reg st.data .r14 = BitVec.ofNat 64 rate) (hpc : st.pc = Host.addrOf (k + 2604)) (hr : Reaches s0 st) {R : MachineState → Prop} (stop : ∀ st', StageStop (recStage k) s0 st' → R st')
    (cont : ∀ st' σ'' w, w ≠ 0 → w.toNat % 8 = 0 → Mid rt S σ T pool wp tb cell sc blocks ps m0 st.data.dmem own recFrame σ'' lines' ((w, 8 * (2 ^ (L + rate) * 48)) :: own) (frOf [(0, 0, 8)]) st'.data → st'.pc = Host.addrOf (k + 2661) →
      reg st'.data .rbx = w → reg st'.data .r8 = BitVec.ofNat 64 (3 * 2 ^ (L + 4)) → reg st'.data .rbp = BitVec.ofNat 64 (2 ^ (L + rate) * 48) → reg st'.data .r13 = BitVec.ofNat 64 48 → Reaches s0 st' → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  have hS : recFrame + 8 ≤ S := by omega
  have hpw : 2 ^ (L + rate) ≤ 2 ^ 48 := Nat.pow_le_pow_right (by decide) hN
  have hp0 : 0 < 2 ^ (L + rate) := Nat.two_pow_pos _
  have hsh : BinOp.apply .shl .W64 (BitVec.ofNat 64 (3 * 2 ^ (L + 4))) (BitVec.ofNat 64 rate) = BitVec.ofNat 64 (2 ^ (L + rate) * 48) := by
    rw [shl_nat _ (by omega)]
    congr 1
    rw [Nat.pow_add, Nat.pow_add]
    have : 2 ^ L * 2 ^ 4 * 2 ^ rate = 2 ^ L * 2 ^ rate * 2 ^ 4 := by ac_rfl
    rw [Nat.mul_assoc, this]
    omega
  have hm8 : ∀ x : Nat, BinOp.apply .mul .W64 (BitVec.ofNat 64 x) (BitVec.ofNat 64 8) = BitVec.ofNat 64 (x * 8) := fun x ↦ by simp only [BinOp.apply, low_W64, ext_W64, BitVec.ofNat_mul]
  have hbig := no_big (x := 2 ^ (L + rate) * 48) (by omega)
  have no : ∀ {b : Bool} {C : Prop}, b = false → b = true → C := fun h1 h2 ↦ absurd (h1.symm.trans h2) (by decide)
  refine walk0 (g := gA m0 L rate 0 0) H hAr hS hp hk wA0 rfl rfl rfl rfl rfl rfl hpc ?_ (fun w hw ↦ absurd hw List.not_mem_nil) ⟨trivial, trivial, rfl, trivial⟩ hr ⟨fun st1 hl _ ↦ ?_, fun st1 hl _ ↦ ?_, fun st1 hl hr1 ↦ ?_, trivial⟩
  · intro x hx
    simp only [atA0, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact .inl rfl
    · exact .inr (.inr r8)
    · exact .inr (.inr r13)
    · exact .inr (.inr r14)
  · have h := hl.2.1.1
    refine no ?_ h
    refine Eq.trans ?_ hbig
    show (!CmpOp.apply .eq .W8 (BinOp.apply .or .W8 (BinOp.apply .merge .W8 _ (if ((!CmpOp.apply .ult .W64 (BinOp.apply .mul .W64 (BinOp.apply .shl .W64 (BitVec.ofNat 64 (3 * 2 ^ (L + 4))) (BitVec.ofNat 64 rate)) (BitVec.ofNat 64 8)) _) &&
      (!CmpOp.apply .eq .W64 (BinOp.apply .mul .W64 (BinOp.apply .shl .W64 (BitVec.ofNat 64 (3 * 2 ^ (L + 4))) (BitVec.ofNat 64 rate)) (BitVec.ofNat 64 8)) _)) = true then _ else _))
      (BinOp.apply .merge .W8 _ (if ((!CmpOp.apply .ult .W64 (BinOp.apply .shl .W64 (BitVec.ofNat 64 (3 * 2 ^ (L + 4))) (BitVec.ofNat 64 rate)) _) &&
      (!CmpOp.apply .eq .W64 (BinOp.apply .shl .W64 (BitVec.ofNat 64 (3 * 2 ^ (L + 4))) (BitVec.ofNat 64 rate)) _)) = true then _ else _))) _) = _
    rw [hsh, hm8]
    rfl
  · have h : CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (BinOp.apply .mul .W64 (BinOp.apply .shl .W64 (BitVec.ofNat 64 (3 * 2 ^ (L + 4))) (BitVec.ofNat 64 rate)) (BitVec.ofNat 64 8))
      (BinOp.apply .mul .W64 (BinOp.apply .shl .W64 (BitVec.ofNat 64 (3 * 2 ^ (L + 4))) (BitVec.ofNat 64 rate)) (BitVec.ofNat 64 8))) (BitVec.ofNat 64 0) = true := hl.2.1.1
    rw [hsh, hm8, and_zero (by omega)] at h
    have := of_decide_eq_true h
    omega
  obtain ⟨hM1, -, rg, -⟩ := leaf0 H hAr hS hk rfl rfl hl (f' := recFrame + 8) (o := 0) rfl (by omega) (lim := [(0, 0, 8)]) (by decide +kernel) (by decide)
  have hpc1 : st1.pc = Kraken.label! rustAllocLabel ∧ retOf st1.data = Host.addrOf (k + (2622 + 1)) := hl.2.2
  have hdi : reg st1.data .rdi = BitVec.ofNat 64 (2 ^ (L + rate) * 48 * 8) := (rg .rdi rfl).trans ((congrArg (fun z ↦ BinOp.apply .mul .W64 z (BitVec.ofNat 64 8)) hsh).trans (hm8 _))
  have hbp : reg st1.data .rbp = BitVec.ofNat 64 (2 ^ (L + rate) * 48) := (rg .rbp rfl).trans hsh
  have h13 : reg st1.data .r13 = BitVec.ofNat 64 48 := rg .r13 rfl
  have h14 : reg st1.data .r14 = 8 := rg .r14 rfl
  have h15 : reg st1.data .r15 = BitVec.ofNat 64 (3 * 2 ^ (L + 4)) := rg .r15 rfl
  have hz : ∀ w : BitVec 64, CmpOp.apply .eq .W64 (BinOp.apply .and .W64 w w) (BitVec.ofNat 64 0) = decide (w = 0) := reg_zero
  refine alloc_call halloc H hAr hSr hM1 hpc1.1 hpc1.2 site_rows (n := 8 * (2 ^ (L + rate) * 48)) (by rw [hdi, nat64 (by omega)]; omega) (by omega) ((rg .rsi rfl).trans rfl) hr1 (fun st2 σ2 hk2 _ hpc2 hax hsv2 hstop hr2 ↦ ?_)
    fun st2 σ2 w hw0 hw8 hM2 _ hpc2 hax hsv2 hr2 ↦ ?_
  · refine walk0 (s0 := st2) (g := gA m0 L rate 0 0) H hAr hS hp hk2 wA1 rfl rfl rfl rfl rfl rfl hpc2 ?_ (fun w hw ↦ absurd hw List.not_mem_nil) ⟨trivial, trivial, trivial⟩ (.refl _) ⟨fun st3 hl3 hr3 ↦ ?_, fun st3 hl3 _ ↦ ?_, trivial⟩
    · intro x hx
      simp only [atA1, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact .inl rfl
      · exact .inr (.inr hax)
      · exact .inr (.inr ((hsv2 _ rfl).trans h15))
    · obtain ⟨hM3, -, rg3, -⟩ := leaf0 H hAr hS hk2 rfl rfl hl3 (f' := recFrame) (o := 8) rfl (by omega) (lim := []) (by decide +kernel) (by decide)
      exact refused_exit H hAr hS hp hM3.kept hl3.2.2 ((rg3 .r14 rfl).trans ((hsv2 _ rfl).trans h14)) hr3 fun st4 hx hr4 ↦ stop st4 (hstop st4 hr4 hx)
    · have h : CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (0 : BitVec 64) 0) (BitVec.ofNat 64 0) = false := hl3.2.1.1
      rw [hz] at h
      exact absurd h (by decide)
  · refine walk0 (g := gA m0 L rate 0 w) H hAr hS hp hM2.kept wA1 rfl rfl rfl rfl rfl rfl hpc2 ?_ (fun w hw ↦ absurd hw List.not_mem_nil) ⟨trivial, trivial, trivial⟩ hr2 ⟨fun st3 hl3 _ ↦ ?_, fun st3 hl3 hr3 ↦ ?_, trivial⟩
    · intro x hx
      simp only [atA1, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact .inl rfl
      · exact .inr (.inr hax)
      · exact .inr (.inr ((hsv2 _ rfl).trans h15))
    · have h : CmpOp.apply .eq .W64 (BinOp.apply .and .W64 w w) (BitVec.ofNat 64 0) = true := hl3.2.1.1
      rw [hz] at h
      exact absurd (of_decide_eq_true h) hw0
    · obtain ⟨hM3, -, rg3, -⟩ := leaf0 H hAr hS hM2.kept rfl rfl hl3 (f' := recFrame) (o := 8) rfl (by omega) (lim := []) (by decide +kernel) (by decide)
      have hM := hM2.trans_keep (hM3.less hM2.sub)
      refine cont st3 σ2 w hw0 hw8 (by rwa [show frOf [] = [] from rfl, List.append_nil] at hM) hl3.2.2 (rg3 .rbx rfl) (rg3 .r8 rfl) ((rg3 .rbp rfl).trans ((hsv2 _ rfl).trans hbp)) ((rg3 .r13 rfl).trans ((hsv2 _ rfl).trans h13)) hr3

/-- **A division by R13**, with its remainder. -/
theorem div_rem (H : Home rt S σ T pool wp tb cell sc blocks ps m0) (hAr : Args σ T pool wp tb cell sc blocks ps m0 8) (hS : recFrame + 8 ≤ S) (hp : Placed recCode k)
    (hk : CallKept rt S σ T pool wp tb cell sc recFrame blocks ps m0 σ' lines' own st.data) {wd : Width} (hw : wd = .W32 ∨ wd = .W64) {d x y : Nat} (hc : recCode[d]? = some (divDir wd .r13)) (rax : reg st.data .rax = BitVec.ofNat 64 x)
    (r13 : reg st.data .r13 = BitVec.ofNat 64 y) (rdx : reg st.data .rdx = 0) (hx : x < 2 ^ 64) (hx' : wd = .W32 → x < 2 ^ 32) (hy : y < 2 ^ 32) (h0 : 0 < y) (hpc : st.pc = Host.addrOf (k + d)) (hr : Reaches s0 st) {R : MachineState → Prop}
    (cont : ∀ st', Mid rt S σ T pool wp tb cell sc blocks ps m0 st.data.dmem own recFrame σ' lines' own [] st'.data → reg st'.data .rdx = BitVec.ofNat 64 (x % y) → (∀ r, r ≠ .rax → r ≠ .rdx → reg st'.data r = reg st.data r) →
      st'.pc = Host.addrOf (k + (d + 1)) → Reaches s0 st' → Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  let f : Nat → Nat := fun i ↦ if i = 20 then x / y else x % y
  have hA : Reads (atV d) recFrame 8 S m0 st.data.dmem (gP m0 f) [] := reads0 rfl rfl
  have hm : Match ((atV d).envAt k (gP m0 f) st.data) (atV d).S st.data := Cut2.match_of (fun q hq ↦ by
      obtain rfl := List.mem_singleton.mp hq
      exact (hk.rsp.trans (by unfold slot; simp)).trans (hA.eval_ptr (k := k) 0).symm) (fun w hw ↦ absurd hw List.not_mem_nil) (fun p hp' ↦ absurd hp' List.not_mem_nil) (fun p hp' ↦ absurd hp' List.not_mem_nil)
    (fun p hp' ↦ absurd hp' List.not_mem_nil) (fun p hp' ↦ absurd hp' List.not_mem_nil)
  have rax' : st.data.regs.get64 .rax = BitVec.ofNat 64 x := rax
  have r13' : st.data.regs.get64 .r13 = BitVec.ofNat 64 y := r13
  have rdx' : st.data.regs.get64 .rdx = 0 := rdx
  have hu : udivW wd (BitVec.ofNat 64 x) (BitVec.ofNat 64 y) = BitVec.ofNat 64 (x / y) ∧ umodW wd (BitVec.ofNat 64 x) (BitVec.ofNat 64 y) = BitVec.ofNat 64 (x % y) := by
    rcases hw with rfl | rfl
    · exact ProverAsm.Commit.X64.Keep.udiv32_nat (hx' rfl) hy
    · exact ProverAsm.Commit.X64.Absorb.div64_apply x y hx (by omega)
  have hy0 : low wd (BitVec.ofNat 64 y) ≠ 0 := by
    intro h
    have h := congrArg BitVec.toNat h
    rcases hw with rfl | rfl <;> simp [low, Width.bits] at h <;> omega
  have hs := step_div (w := wd) hw (r := .r13) (k := k + d) (i := 20) (j := 21) (ProverAsm.Whir.X64.FoldRows.dir_at hp hc) hm (by rw [rdx']; rcases hw with rfl | rfl <;> rfl) (by rw [r13']; exact hy0)
    (show BitVec.ofNat 64 (x / y) = _ by rw [rax', r13', hu.1]) (show BitVec.ofNat 64 (x % y) = _ by rw [rax', r13', hu.2])
  rw [← hpc] at hs
  refine (eventually_reaches hs).bind fun st' ⟨⟨h1, h2⟩, hr'⟩ ↦ ?_
  have hl : Leaf.Holds ((atV d).envAt k (gP m0 f) st.data) k ⟨[], afterDiv 20 21 (atV d).S, .at (d + 1)⟩ st' := ⟨h2, trivial, by show st'.pc = Host.addrOf (k + (d + 1)); rw [h1, Nat.add_assoc]⟩
  obtain ⟨hM, -, rg, -⟩ := leaf0 H hAr hS hk rfl rfl hl (f' := recFrame) (o := 8) rfl rfl (lim := []) (by rfl) (by decide)
  refine cont st' hM (rg .rdx rfl) (fun r h1 h2 ↦ ?_) (by rw [h1, Nat.add_assoc]) (hr.trans hr')
  by_cases h3 : r = .rsp
  · subst h3
    exact hM.kept.rsp.trans hk.rsp.symm
  · cases r <;> first | exact absurd rfl h1 | exact absurd rfl h2 | exact absurd rfl h3 | exact rg .rcx rfl | exact rg .rbx rfl | exact rg .rsi rfl | exact rg .rdi rfl | exact rg .r8 rfl | exact rg .r9 rfl | exact rg .r10 rfl | exact rg .r11 rfl | exact rg .rbp rfl | exact rg .r12 rfl | exact rg .r13 rfl | exact rg .r14 rfl | exact rg .r15 rfl

theorem div2674 : recCode[2674]? = some (divDir .W32 .r13) := by decide +kernel

theorem div2669 : recCode[2669]? = some (divDir .W64 .r13) := by decide +kernel

/-- **From 2661 to 2675**: the codeword's words are whole rows. -/
theorem rows_div (H : Home rt S σ T pool wp tb cell sc blocks ps m0) (hAr : Args σ T pool wp tb cell sc blocks ps m0 8) (hS : recFrame + 8 ≤ S) (hp : Placed recCode k)
    (hk : CallKept rt S σ T pool wp tb cell sc recFrame blocks ps m0 σ' lines' own st.data) (hN : L + rate ≤ 48) (rbx : reg st.data .rbx = w) (r8 : reg st.data .r8 = BitVec.ofNat 64 (3 * 2 ^ (L + 4)))
    (rbp : reg st.data .rbp = BitVec.ofNat 64 (2 ^ (L + rate) * 48)) (r13 : reg st.data .r13 = BitVec.ofNat 64 48) (hpc : st.pc = Host.addrOf (k + 2661)) (hr : Reaches s0 st) {R : MachineState → Prop}
    (cont : ∀ st', Mid rt S σ T pool wp tb cell sc blocks ps m0 st.data.dmem own recFrame σ' lines' own [] st'.data → st'.pc = Host.addrOf (k + 2675) → reg st'.data .rdx = 0 → reg st'.data .rbx = w →
      reg st'.data .r8 = BitVec.ofNat 64 (3 * 2 ^ (L + 4)) → reg st'.data .rbp = BitVec.ofNat 64 (2 ^ (L + rate) * 48) → reg st'.data .r13 = BitVec.ofNat 64 48 → reg st'.data .r14 = fr m0 288 → Reaches s0 st' →
      Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  have hpw : 2 ^ (L + rate) ≤ 2 ^ 48 := Nat.pow_le_pow_right (by decide) hN
  have hz : BitVec.ofNat 64 (2 ^ (L + rate) * 48 % 48) = (0 : BitVec 64) := by rw [Nat.mul_mod_left]; rfl
  refine walk0 (g := gA m0 L rate 0 w) H hAr hS hp hk wA2 rfl rfl rfl rfl rfl rfl hpc ?_ (fun w hw ↦ absurd hw List.not_mem_nil) ⟨trivial, trivial, trivial⟩ hr ⟨fun st1 hl hr1 ↦ ?_, fun st1 hl hr1 ↦ ?_, trivial⟩
  · intro x hx
    simp only [atA2, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact .inl rfl
    · exact .inr (.inr rbx)
    · exact .inr (.inr r8)
    · exact .inr (.inr rbp)
    · exact .inr (.inr r13)
  · have h : CmpOp.apply .eq .W64 (BinOp.apply .shr .W64 (BinOp.apply .or .W64 (BitVec.ofNat 64 (2 ^ (L + rate) * 48)) (BitVec.ofNat 64 48)) (BitVec.ofNat 64 32)) (BitVec.ofNat 64 0) = true := hl.2.1.1
    rw [ProverAsm.Commit.X64.Absorb.shr_or_eq_zero (by omega) (by decide)] at h
    have h32 := (of_decide_eq_true h).1
    obtain ⟨hM1, -, rg, rp⟩ := leaf0 H hAr hS hk rfl rfl hl (f' := recFrame) (o := 8) rfl (by omega) (lim := []) (by decide +kernel) (by decide)
    refine div_rem H hAr hS hp hM1.kept (.inl rfl) div2674 (x := 2 ^ (L + rate) * 48) (y := 48) ((rg .rax rfl).trans (ProverAsm.Commit.X64.Absorb.trunc32_apply h32)) (rg .r13 rfl) (rg .rdx rfl) (by omega) (fun _ ↦ h32) (by decide) (by decide) hl.2.2 hr1
      fun st2 hM2 rdx2 hrs hpc2 hr2 ↦ ?_
    exact cont st2 (hM1.trans hM2) hpc2 (rdx2.trans hz) ((hrs _ (by decide) (by decide)).trans (rg .rbx rfl)) ((hrs _ (by decide) (by decide)).trans (rg .r8 rfl)) ((hrs _ (by decide) (by decide)).trans (rg .rbp rfl))
      ((hrs _ (by decide) (by decide)).trans (rg .r13 rfl)) ((hrs _ (by decide) (by decide)).trans (rp .r14 rfl)) hr2
  · obtain ⟨hM1, -, rg, rp⟩ := leaf0 H hAr hS hk rfl rfl hl (f' := recFrame) (o := 8) rfl (by omega) (lim := []) (by decide +kernel) (by decide)
    refine div_rem H hAr hS hp hM1.kept (.inr rfl) div2669 (x := 2 ^ (L + rate) * 48) (y := 48) (rg .rax rfl) (rg .r13 rfl) (rg .rdx rfl) (by omega) (fun h ↦ by cases h) (by decide) (by decide) hl.2.2 hr1 fun st2 hM2 rdx2 hrs hpc2 hr2 ↦ ?_
    refine walk0 (g := gX m0) H hAr hS hp hM2.kept wA2j rfl rfl rfl rfl rfl rfl hpc2 (fun x hx ↦ ?_) (fun w hw ↦ absurd hw List.not_mem_nil) ⟨trivial, trivial⟩ hr2 ⟨fun st3 hl3 hr3 ↦ ?_, trivial⟩
    · obtain rfl := List.mem_singleton.mp hx
      exact .inl rfl
    obtain ⟨hM3, -, rg3, -⟩ := leaf0 H hAr hS hM2.kept rfl rfl hl3 (f' := recFrame) (o := 8) rfl (by omega) (lim := []) (by decide +kernel) (by decide)
    exact cont st3 ((hM1.trans hM2).trans hM3) hl3.2.2 ((rg3 .rdx rfl).trans (rdx2.trans hz)) ((rg3 .rbx rfl).trans ((hrs _ (by decide) (by decide)).trans (rg .rbx rfl))) ((rg3 .r8 rfl).trans ((hrs _ (by decide) (by decide)).trans (rg .r8 rfl)))
      ((rg3 .rbp rfl).trans ((hrs _ (by decide) (by decide)).trans (rg .rbp rfl))) ((rg3 .r13 rfl).trans ((hrs _ (by decide) (by decide)).trans (rg .r13 rfl))) ((rg3 .r14 rfl).trans ((hrs _ (by decide) (by decide)).trans (rp .r14 rfl))) hr3

/-- **From 2675 to the call of `transform`**: the window's record, the source's, and the arguments. -/
theorem rows_enter (H : Home rt S σ T pool wp tb cell sc blocks ps m0) (hAr : Args σ T pool wp tb cell sc blocks ps m0 8) (hS : recFrame + 8 ≤ S) (hp : Placed recCode k)
    (hk : CallKept rt S σ T pool wp tb cell sc recFrame blocks ps m0 σ' lines' own st.data) (hN : L + rate ≤ 48) (h1 : 1 ≤ rate) {p : Array E} (hsz : p.size = 2 ^ (L + 4)) (rdx : reg st.data .rdx = 0) (rbx : reg st.data .rbx = w)
    (r8 : reg st.data .r8 = BitVec.ofNat 64 (3 * 2 ^ (L + 4))) (rbp : reg st.data .rbp = BitVec.ofNat 64 (2 ^ (L + rate) * 48)) (r13 : reg st.data .r13 = BitVec.ofNat 64 48) (r14 : reg st.data .r14 = fr m0 288)
    (w16 : FrWord m0 16 rate st.data) (w96 : FrWord m0 96 q.toNat st.data) (hpc : st.pc = Host.addrOf (k + 2675)) (hr : Reaches s0 st) {R : MachineState → Prop}
    (cont : ∀ st', Mid rt S σ T pool wp tb cell sc blocks ps m0 st.data.dmem own (recFrame + 8) σ' lines' own (frOf limA3) st'.data → st'.pc = Kraken.label! transformLabel → retOf st'.data = Host.addrOf (k + 2699) →
      RowCall m0 L rate w q p st'.data → reg st'.data .rbx = w → reg st'.data .rbp = BitVec.ofNat 64 (2 ^ (L + rate) * 48) → reg st'.data .r14 = fr m0 288 → reg st'.data .r15 = fr m0 3136 → Reaches s0 st' →
      Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  have hpw : 2 ^ (L + rate) ≤ 2 ^ 48 := Nat.pow_le_pow_right (by decide) hN
  have hp4 : 2 ^ (L + 4) ≤ 2 ^ 52 := Nat.pow_le_pow_right (by decide) (by omega)
  refine walk0 (g := gA m0 L rate q w) H hAr hS hp hk wA3 rfl rfl rfl rfl rfl rfl hpc ?_ ?_ ⟨rfl, trivial⟩ hr ⟨fun st1 hl hr1 ↦ ?_, trivial⟩
  · intro x hx
    simp only [atA3, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact .inl rfl
    · exact .inr (.inr rdx)
    · exact .inr (.inr rbx)
    · exact .inr (.inr r8)
    · exact .inr (.inr rbp)
    · exact .inr (.inr r13)
    · exact .inr (.inl ⟨288, rfl, r14⟩)
  · intro x hx
    simp only [atA3, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact ⟨rfl, rfl, by decide, word_nat w16⟩
    · exact ⟨rfl, rfl, by decide, w96⟩
  obtain ⟨hM1, frw, rg, rp⟩ := leaf0 H hAr hS hk rfl rfl hl (f' := recFrame + 8) (o := 0) rfl (by omega) (lim := limA3) (by decide +kernel) (by decide)
  have fw : ∀ {o v : Nat} {s : Sym}, hasWord atA3 wA3.S0 0 (o + 8) s = true → s.eval (atA3.envAt k (gA m0 L rate q w) st.data) = BitVec.ofNat 64 v → v < 2 ^ 64 → FrWord m0 o v st1.data := fun h e hv ↦ by
    have := frw h
    rwa [e, nat64 hv] at this
  refine cont st1 hM1 hl.2.2.1 hl.2.2.2 ⟨rp .rdi rfl, rp .rsi rfl, rp .rdx rfl, ?_, rp .r8 rfl, rp .r9 rfl, frw (o := 0) (v := .label sinkL) (by decide +kernel), frw (o := 400) (v := .var 31) (by decide +kernel), fw (s := .var 32) (by decide +kernel) rfl (by omega),
    fw (s := .lit 48) (by decide +kernel) rfl (by decide), fw (s := .lit 0) (by decide +kernel) rfl (by decide), fw (s := .lit 2) (by decide +kernel) rfl (by decide), frw (o := 296) (v := .var 27) (by decide +kernel), ?_⟩ (rg .rbx rfl) (rg .rbp rfl)
    (rp .r14 rfl) (rp .r15 rfl) hr1
  · rw [show reg st1.data .rcx = BitVec.ofNat 64 rate from rg .rcx rfl, nat64 (by omega)]
  · rw [hsz]
    exact fw (s := .var 26) (by decide +kernel) rfl (by omega)

end

end

#guard_axioms rows_buffer
#guard_axioms div_rem
#guard_axioms rows_div
#guard_axioms rows_enter

end ProverAsm.Whir.Rec.Commit
