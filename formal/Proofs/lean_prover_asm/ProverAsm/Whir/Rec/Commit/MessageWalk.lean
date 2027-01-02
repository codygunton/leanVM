module

public import ProverAsm.Whir.Rec.Commit.Message
public import ProverAsm.Whir.Rec.Commit.EncodeBack
import all ProverAsm.Whir.Rec.Commit.Walks2
import ProverAsm.Commit.X64.Keep.PlanArith
import ProverAsm.Heavy

/-!
# The encode without a gathered pass: from the plan to the call of `with_message` (directives 2719 to 2750, x86-64)
-/

namespace ProverAsm.Whir.Rec.Commit

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Commit ProverAsm.Contract.Commit.Merkle ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Whir
open ProverAsm.Model.Merkle ProverAsm.Whir.Rec.Kit ProverAsm.Statement.Whir ProverAsm.Statement.Whir.X64
open ProverAsm.Commit.X64.Keep (ult_nat eq_nat sub_nat)
open LeanVM.Parameters LeanVM.Semantics

set_option linter.unusedSectionVars false

@[expose] public section

/-- The ghosts at directive 2719. -/
def gB0 (m0 : MachineData) (T L rate : Nat) (q : BitVec 64) : Nat → BitVec 64
  | 17 => rspOf m0 - BitVec.ofNat 64 (recFrame + 8)
  | 35 => BitVec.ofNat 64 (planParLog T (L + rate))
  | 36 => BitVec.ofNat 64 L
  | 37 => BitVec.ofNat 64 (L + rate)
  | 26 => BitVec.ofNat 64 (3 * 2 ^ (L + 4))
  | 39 => BitVec.ofNat 64 rate
  | 21 => BitVec.ofNat 64 rate
  | 27 => q
  | _ => 0

/-- The ranges that the walk writes. -/
def limB0 : List (Nat × Nat × Nat) := [(0, 0, 8), (0, 136, 144), (0, 184, 192), (0, 3144, 3232)]

/-- The layers of a task that the plan gives, before the deep layers' bound. -/
def subB : Sym := .ite (.not (.cmp .ult .W64 (.bin .sub .W64 (.var 37) (.var 35)) (.lit 11))) (.lit 11) (.bin .sub .W64 (.var 37) (.var 35))

/-- The logarithm of a task's rows. -/
def logB : Sym := .ite (.or (.cmp .ult .W64 subB (.var 36)) (.cmp .eq .W64 subB (.var 36))) (.var 36) subB

end

public section

theorem par_le (T N : Nat) : planParLog T N ≤ N := by
  unfold planParLog
  split <;> omega

section
variable [Host] {rt : Runtime} {S Sr : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {blocks : List (BitVec 64 × Nat)} {ps : BitVec 64}
  {m0 : MachineData} {d1 : DataMem} {own1 : List (BitVec 64 × Nat)} {lines' : Nat → BitVec 64 × Nat} {lanes L rate k : Nat} {p : Array E} {q ev tb' np up : BitVec 64} {ups : List (BitVec 64)} {ws : List (Nat × Nat)} {st s0 : MachineState}

theorem logB_eval {e : Env} (h35 : e.vars 35 = BitVec.ofNat 64 (planParLog T (L + rate))) (h36 : e.vars 36 = BitVec.ofNat 64 L) (h37 : e.vars 37 = BitVec.ofNat 64 (L + rate)) (hL : 1 ≤ L) (hr : 1 ≤ rate) (hN : L + rate ≤ 50)
    (hplan : planDeepStart T (L + rate) 48 rate = rate) : logB.eval e = BitVec.ofNat 64 (chosenLog T (L + rate) 48 rate) := by
  rw [enc_log hL hr hplan]
  have hp := par_le T (L + rate)
  generalize planParLog T (L + rate) = y at *
  have h1 : subB.eval e = BitVec.ofNat 64 (min 11 (L + rate - y)) := by
    show (if (!CmpOp.apply .ult .W64 (BinOp.apply .sub .W64 (e.vars 37) (e.vars 35)) (BitVec.ofNat 64 11)) = true then BitVec.ofNat 64 11 else BinOp.apply .sub .W64 (e.vars 37) (e.vars 35)) = _
    rw [h37, h35, sub_nat hp (by omega), ult_nat (by omega) (by decide)]
    by_cases h : L + rate - y < 11
    · rw [ite_eq_right (by simpa using h), Nat.min_eq_right (by omega)]
    · rw [ite_eq_left (by simpa using h), Nat.min_eq_left (by omega)]
  show (if (CmpOp.apply .ult .W64 (subB.eval e) (e.vars 36) || CmpOp.apply .eq .W64 (subB.eval e) (e.vars 36)) = true then e.vars 36 else subB.eval e) = _
  rw [h1, h36, ult_nat (by omega) (by omega), eq_nat (by omega) (by omega)]
  by_cases h : min 11 (L + rate - y) ≤ L
  · rw [ite_eq_left (by simp only [Bool.or_eq_true, decide_eq_true_eq]; omega), Nat.max_eq_left h]
  · rw [ite_eq_right (by simp only [Bool.or_eq_true, decide_eq_true_eq]; omega), Nat.max_eq_right (by omega)]

/-- A word of the frame as the contracts write it. -/
theorem fr_usize {m : MachineData} {o v : Nat} (h : FrWord m0 o v m) (hv : v < 2 ^ 64) : UsizeAt m.dmem (fr m0 o) v := ProverAsm.Bus.X64.usizeAt_of_wordAt h hv

/-- **From 2719 to the call of `with_message`.** -/
theorem message_walk (H : Home rt S σ T pool wp tb cell sc blocks ps m0) (hAr : Args σ T pool wp tb cell sc blocks ps m0 8) (hS : recFrame + 8 ≤ S) (hp : Placed recCode k)
    (hP : Planned rt S σ T pool wp tb cell sc blocks ps m0 d1 own1 lanes L rate p q ws σ' lines' ev tb' np up ups st.data) (hplan : planDeepStart T (L + rate) 48 rate = rate)
    (rax : reg st.data .rax = BitVec.ofNat 64 (planParLog T (L + rate))) (r12 : reg st.data .r12 = BitVec.ofNat 64 L) (hpc : st.pc = Host.addrOf (k + 2719)) (hr : Reaches s0 st) {R : MachineState → Prop}
    (cont : ∀ st', Mid rt S σ T pool wp tb cell sc blocks ps m0 st.data.dmem (builderBlocks (fr m0 1168) np up ups (Builder.new (2 ^ (L + rate)) 48 48 48 lanes) ++ (tabBlocks ev tb' (L + rate) ++ own1)) (recFrame + 8) σ' lines'
        (builderBlocks (fr m0 1168) np up ups (Builder.new (2 ^ (L + rate)) 48 48 48 lanes) ++ (tabBlocks ev tb' (L + rate) ++ own1)) (frOf limB0) st'.data →
      st'.pc = Kraken.label! withMessageLabel → retOf st'.data = Host.addrOf (k + 2751) → reg st'.data .rdi = fr m0 3136 → reg st'.data .rsi = fr m0 1504 → reg st'.data .rdx = 0 → reg st'.data .rcx = q →
      (reg st'.data .r8).toNat = 3 * p.size → (msgArgs m0 L rate q p).SelfAt ((msgArgs m0 L rate q p).enc.blockLog T) st'.data.dmem → FrWord m0 128 11 st'.data → FrWord m0 176 (3 * 2 ^ (L + 4)) st'.data →
      reg st'.data .rbx = BitVec.ofNat 64 (L + rate) → reg st'.data .r13 = 48 → reg st'.data .r15 = BitVec.ofNat 64 rate → Reaches s0 st' → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  have hk := hP.mid.kept
  obtain ⟨hL, hL'⟩ := hP.rows
  obtain ⟨hr1, hr2⟩ := hP.rateOk
  have hpw : 2 ^ (L + 4) ≤ 2 ^ 30 := Nat.pow_le_pow_right (by decide) (by omega)
  refine walk0 (g := gB0 m0 T L rate q) H hAr hS hp hk wB0 rfl rfl rfl rfl rfl rfl hpc ?_ ?_ ⟨rfl, trivial⟩ hr ⟨fun st1 hl hr1' ↦ ?_, trivial⟩
  · intro p hp'
    simp only [atB0, List.mem_cons, List.not_mem_nil, or_false] at hp'
    rcases hp' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact .inl rfl
    · exact .inr (.inr rax)
    · exact .inr (.inr hP.rbx)
    · exact .inr (.inr hP.rbp)
    · exact .inr (.inr hP.r8)
    · exact .inr (.inr r12)
    · exact .inr (.inr hP.r13)
    · exact .inr (.inr (hP.r15.trans (by rw [hplan]; rfl)))
  · intro w hw
    simp only [atB0, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · exact ⟨rfl, rfl, by decide, word_nat hP.w16⟩
    · exact ⟨rfl, rfl, by decide, hP.w96⟩
  obtain ⟨hM1, frw, rg, rp⟩ := leaf0 H hAr hS hk rfl rfl hl (f' := recFrame + 8) (o := 0) rfl (by omega) (lim := limB0) (by decide +kernel) (by decide)
  have hpc1 : st1.pc = Kraken.label! withMessageLabel ∧ retOf st1.data = Host.addrOf (k + 2751) := hl.2.2
  have hlog := logB_eval (e := atB0.envAt k (gB0 m0 T L rate q) st.data) (T := T) (L := L) (rate := rate) rfl rfl rfl hL hr1 (by omega) hplan
  have hk0 : chosenLog T (L + rate) 48 rate ≤ L + rate := by rw [enc_log hL hr1 hplan]; omega
  have hkb : chosenLog T (L + rate) 48 rate ≤ 26 := by rw [enc_log hL hr1 hplan]; omega
  have hk2 : 2 ^ chosenLog T (L + rate) 48 rate ≤ 2 ^ 26 := Nat.pow_le_pow_right (by decide) hkb
  have fw : ∀ {o v : Nat} {s : Sym}, hasWord atB0 wB0.S0 0 (o + 8) s = true → s.eval (atB0.envAt k (gB0 m0 T L rate q) st.data) = BitVec.ofNat 64 v → v < 2 ^ 64 → FrWord m0 o v st1.data := fun h e hv ↦ by
    have := frw h
    rwa [e, nat64 hv] at this
  refine cont st1 hM1 hpc1.1 hpc1.2 (rp .rdi rfl) (rp .rsi rfl) ((rg .rdx rfl).trans rfl) ((rg .rcx rfl).trans rfl) ?_ ?_ (fw (s := .lit 11) (by decide +kernel) rfl (by decide)) (fw (s := .var 26) (by decide +kernel) rfl (by omega))
    ((rg .rbx rfl).trans rfl) ((rg .r13 rfl).trans rfl) ((rg .r15 rfl).trans rfl) hr1'
  · rw [show reg st1.data .r8 = BitVec.ofNat 64 (3 * 2 ^ (L + 4)) from rg .r8 rfl, nat64 (by omega), hP.size]
  · have off_fr : ∀ o : Nat, off (fr m0 3136) o = fr m0 (3136 + o) := fun o ↦ by unfold off fr; rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    have put : ∀ {o v : Nat} {s : Sym}, hasWord atB0 wB0.S0 0 (3136 + o + 8) s = true → s.eval (atB0.envAt k (gB0 m0 T L rate q) st.data) = BitVec.ofNat 64 v → v < 2 ^ 64 → UsizeAt st1.data.dmem (off (fr m0 3136) o) v := fun {o v s} h e hv ↦ by
      rw [off_fr]
      exact fr_usize (fw h e hv) hv
    intro w hw
    simp only [msgArgs, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact put (o := 0) (s := .var 37) (by decide +kernel) rfl (by show L + rate < 2 ^ 64; omega)
    · exact put (o := 8) (s := .lit 48) (by decide +kernel) rfl (by decide)
    · exact put (o := 16) (s := .var 21) (by decide +kernel) rfl (by show rate < 2 ^ 64; omega)
    · exact put (o := 24) (s := .var 39) (by decide +kernel) rfl (by show rate < 2 ^ 64; omega)
    · exact put (o := 40) (s := logB) (by decide +kernel) hlog (by show chosenLog T (L + rate) 48 rate < 2 ^ 64; omega)
    · refine put (o := 48) (s := .bin .shl .W64 (.lit 48) logB) (by decide +kernel) ?_ (by show 48 * 2 ^ chosenLog T (L + rate) 48 rate < 2 ^ 64; omega)
      show BinOp.apply .shl .W64 (BitVec.ofNat 64 48) (logB.eval _) = _
      rw [hlog, shl_nat 48 (by omega)]
      rfl
    · refine put (o := 56) (s := .bin .sub .W64 (.var 37) logB) (by decide +kernel) ?_ (by show L + rate - chosenLog T (L + rate) 48 rate < 2 ^ 64; omega)
      show BinOp.apply .sub .W64 (BitVec.ofNat 64 (L + rate)) (logB.eval _) = _
      rw [hlog, sub_nat hk0 (by omega)]
      rfl
    · show UsizeAt _ (off (fr m0 3136) 64) (fr m0 136).toNat
      rw [off_fr]
      refine fr_usize (?_ : FrWord m0 3200 (fr m0 136).toNat st1.data) (fr m0 136).isLt
      have := frw (o := 3200) (v := .ptr 0 ((136 + 8 : Nat) : Int)) (by decide +kernel)
      rwa [(reads0 (A := atB0) (st := st) rfl rfl : Reads atB0 recFrame 8 S m0 st.data.dmem (gB0 m0 T L rate q) []).eval_ptr (k := k) 136] at this
    · show UsizeAt _ (off (fr m0 3136) 72) (addrOf sinkL).toNat
      rw [off_fr]
      exact fr_usize (show FrWord m0 3208 (addrOf sinkL).toNat st1.data from frw (o := 3208) (v := .label sinkL) (by decide +kernel)) (addrOf sinkL).isLt

end

end

#guard_axioms message_walk

end ProverAsm.Whir.Rec.Commit
