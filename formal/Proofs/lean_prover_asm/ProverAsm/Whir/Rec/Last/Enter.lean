module

public import ProverAsm.Whir.Rec.Commit.Walk0
public import ProverAsm.Whir.Rec.Commit.Part1
public import ProverAsm.Whir.Rec.Grind.Carry
import ProverAsm.Commit.X64.Keep.PlanArith
import ProverAsm.Heavy
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Whir.Rec.Kit.Frame
public meta import Bridge.ProverX64V3Clmul.Code.Whir.WhirRecursiveProverWithPreparedBasis

/-!
# The last level leaves the loop of the levels (x86-64)

`enter_last`: after the rounds of the last level (directive 2456, `AtCommit`) the code goes to block `_1292` (directive 7680, `AtLast`).
-/

namespace ProverAsm.Whir.Rec.Last

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Whir
open ProverAsm.Whir.Rec.Kit ProverAsm.Whir.Rec.Commit
open LeanVM.Parameters LeanVM.Semantics LeanVM.Prover
open ProverAsm.Model.Whir.Recursive (LevelState)
open ProverX64V3Clmul.Whir.WhirRecursiveProverWithPreparedBasis (code)

set_option linter.unusedSectionVars false
set_option Elab.async false

@[expose] public section

/-- Block `_370`: R15 the scalars of the folded polynomial, R9 the level, RCX and R12 the number of the last level. -/
def atY : Cut2 where
  i := 2456
  rs := [(17, 7840)]
  regs := [(.rsp, .ptr 0 8), (.r15, .var 18), (.r9, .var 19), (.rdx, .var 26), (.rcx, .var 23), (.r12, .var 23), (.r13, .lit 1)]
  words := [fw 512 (.var 18), fw 1680 (.var 24), fw 1840 (.var 25)]
  ret := 2500

sym_walk wY := run code [(2459, 8623), (2463, 8629), (2467, 2469), (2477, 7680)] [2478, 7680, 8623, 8629] atY.i atY.S

/-- The ghosts of `atY`. -/
def gY [Kraken.Labels] (m0 m : MachineData) : Nat → BitVec 64
  | 17 => rspOf m0 - BitVec.ofNat 64 (recFrame + 8)
  | 18 => reg m .r15
  | 19 => reg m .r9
  | 23 => reg m .rcx
  | 24 => BitVec.ofNat 64 (wordOf m.dmem (fr m0 1680) 8)
  | 25 => BitVec.ofNat 64 (wordOf m.dmem (fr m0 1840) 8)
  | 26 => reg m .rdx
  | _ => 0

/-- The ranges of the frame that the walk writes. -/
def limY : List (Nat × Nat × Nat) := [(0, 96, 104), (0, 168, 176), (0, 1176, 1184), (0, 3144, 3152)]

end

public section

section
variable [Host] {rt : Runtime} {S : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {a : RecArgs} {W : Array E}
  {m0 : MachineData} {own : List (BitVec 64 × Nat)} {k i : Nat} {level : Whir.Level} {before s : LevelState} {st s0 : MachineState}

/-- **The last level goes to its own code.** Conditions not shown together: no state is given here that meets all the premises. -/
theorem enter_last (hp : Placed recCode k) (hS : recFrame + 8 ≤ S) (hE : RecEntry rt S σ T pool wp tb cell sc a W m0) (hI : RecImage S σ T pool wp tb cell sc a m0) (htb : sc.tbs 0 = tb)
    (hi : 1 ≤ i) (hlast : i + 1 = a.levels.length) (hsz : s.p.size = 2 ^ s.mu) (hmu : s.mu ≤ 30) (hrate : 1 ≤ level.logInvRate)
    (h : AtCommit rt S σ T pool wp tb cell sc a m0 σ' own i level before s st.data) (hpc : st.pc = Host.addrOf (k + 2456)) (hr : Reaches s0 st) :
    Eventually (step1 Host.exe) (fun st' ↦ st'.pc = Host.addrOf (k + 7680) ∧ AtLast rt S σ T pool wp tb cell sc a m0 σ' own i level before s st'.data ∧ Reaches s0 st') st := by
  have H := home_of hE hI htb
  have hAr := args_of hE hI
  obtain ⟨lines', hk⟩ := h.base.kept
  have hfw : ∀ {o v : Nat}, (o, v) ∈ recFixed a → FrWord m0 o v st.data := fun {o v} hm ↦ by
    have := h.base.fixed.words (o, v) hm
    rw [h.base.fixed.rsp] at this
    exact this
  have hpw : 2 ^ s.mu < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) (by omega)
  have e18 : reg st.data .r15 = BitVec.ofNat 64 (2 ^ s.mu) := reg_nat h.size
  have hlen : a.levels.length - 1 < 2 ^ 64 := (hfw (o := 728) (v := a.levels.length - 1) (by simp [recFixed])).2 ▸ wordOf_lt _ _
  have e19 : reg st.data .r9 = BitVec.ofNat 64 i := reg_nat h.reg9
  have e23 : reg st.data .rcx = BitVec.ofNat 64 i := reg_nat (by
    have h1 : wordOf st.data.dmem (fr m0 2048) 8 = a.levels.length - 1 := (hfw (o := 2048) (v := a.levels.length - 1) (by simp [recFixed])).2
    rw [← h.rcx.2, h1]
    omega)
  have hpl : FrWord m0 512 (2 ^ s.mu) st.data := by
    obtain ⟨⟨p, ⟨⟨cap, -, -, h16, -⟩, -⟩, -⟩, -, -⟩ := h.base.tables
    have := ProverAsm.Bus.X64.wordAt_of_usizeAt h16
    rw [Array.length_toList, hsz, ← fr_off] at this
    exact this
  have hself : ∀ {o : Nat}, o + 8 ≤ recFrame → FrWord m0 o (BitVec.ofNat 64 (wordOf st.data.dmem (fr m0 o) 8)).toNat st.data := fun {o} ho ↦ word_self fun j hj ↦ by
    have hsl := slot_cases H hAr (F := recFrame) (by omega) (o := o + j) (by omega)
    have := hk.stk_map H (hsl.2.2 (by omega))
    rwa [slot, BitVec.ofNat_add, ← BitVec.add_assoc] at this
  have ht : wordOf st.data.dmem (fr m0 1680) 8 < 2 := by
    have hh := h.opened.held
    unfold OpenedHeld at hh
    rw [ite_eq_right (by omega)] at hh
    exact hh.choose_spec.1.1
  refine walk0 (g := gY m0 st.data) H hAr hS hp hk wY rfl rfl rfl rfl rfl rfl hpc ?_ ?_ ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩ hr
    ⟨fun _ hl _ ↦ ?_, fun _ hl _ ↦ ?_, fun _ hl _ ↦ ?_, fun _ hl _ ↦ ?_, fun st' hl hr' ↦ ?_, fun _ hl _ ↦ ?_, trivial⟩
  · intro p hp'
    simp only [atY, List.mem_cons, List.not_mem_nil, or_false] at hp'
    rcases hp' with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact .inl rfl
    · exact .inr (.inr rfl)
    · exact .inr (.inr rfl)
    · exact .inr (.inr rfl)
    · exact .inr (.inr rfl)
    · refine .inr (.inr ?_)
      show reg st.data .r12 = reg st.data .rcx
      have h1 : wordOf st.data.dmem (fr m0 728) 8 = a.levels.length - 1 := (hfw (o := 728) (v := a.levels.length - 1) (by simp [recFixed])).2
      rw [e23]
      exact reg_nat (by rw [← h.r12.2, h1]; omega)
    · exact .inr (.inr h.one)
  · intro w hw
    simp only [atY, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl
    · exact ⟨rfl, rfl, by decide, by show FrWord m0 512 (reg st.data .r15).toNat st.data; rw [h.size]; exact hpl⟩
    · exact ⟨rfl, rfl, by decide, hself (o := 1680) (by decide)⟩
    · exact ⟨rfl, rfl, by decide, hself (o := 1840) (by decide)⟩
  · exfalso
    have h1 : CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (reg st.data .r15) (reg st.data .r15)) (BitVec.ofNat 64 0) = true := hl.2.1.1
    rw [e18] at h1
    simp only [BinOp.apply, low_W64, ext_W64, BitVec.and_self] at h1
    rw [ProverAsm.Commit.X64.Keep.eq_nat hpw (by decide)] at h1
    have := of_decide_eq_true h1
    have := Nat.two_pow_pos s.mu
    omega
  · exfalso
    have h1 : (!CmpOp.apply .eq .W64 (reg st.data .r15) (reg st.data .r15)) = true := hl.2.1.1
    rw [e18, ProverAsm.Commit.X64.Keep.eq_nat hpw hpw] at h1
    simp at h1
  · exfalso
    have h1 : CmpOp.apply .eq .W64 (BitVec.ofNat 64 (wordOf st.data.dmem (fr m0 1680) 8)) (BitVec.ofNat 64 18446744073709551615) = true := hl.2.1.2.1
    rw [ProverAsm.Commit.X64.Keep.eq_nat (wordOf_lt _ _) (by decide)] at h1
    have := of_decide_eq_true h1
    omega
  · exfalso
    have h1 : CmpOp.apply .eq .W64 (reg st.data .r9) (reg st.data .rcx) = false := hl.2.1.1
    rw [e19, e23, ProverAsm.Commit.X64.Keep.eq_nat (by omega) (by omega)] at h1
    simp at h1
  · obtain ⟨hM, frw, rg, -⟩ := leaf0 H hAr hS hk rfl rfl hl (f' := recFrame) (o := 8) rfl (by omega) (lim := limY) (by decide) (by decide)
    have hf := hM.frame
    have hst : ∀ ps, Stays own own ps := fun _ _ hb _ ↦ hb
    have hrsp : rspOf st'.data = rspOf st.data := hM.kept.rsp.trans hk.rsp.symm
    have e1 : levelBufs m0 st'.data = levelBufs m0 st.data := levelBufs_same hf (by decide) (by decide)
    have e2 : openedBufs a m0 i st'.data = openedBufs a m0 i st.data := by
      unfold openedBufs
      split
      · rfl
      · exact laterBufs_same hf (by decide) (by decide)
    obtain ⟨sp, pb, h1, h2, h3, h4, h5⟩ := h.base.transcript
    obtain ⟨cw, hc0, hcw⟩ := h.base.capW
    have hps : Eqs st.data.dmem st'.data.dmem a.ps 288 := fun j hj ↦ by
      have hA : Reads atY recFrame 8 S m0 st.data.dmem (gY m0 st.data) [] := reads0 rfl rfl
      exact (ro_leaf H hAr hA hk (by decide) hS hl (f' := recFrame) (o := 8) rfl (by omega) (lim := limY) (by decide) (by decide)).2.2 _ fun hs ↦ H.stk_blocks hs ⟨_, List.mem_cons_self, inRange_lt' hj⟩
    have hopen := opened_keep hf hM.same (fun _ h ↦ h) h.opened (by omega) (by omega) (by decide) (by decide) (hst _)
    refine .done _ ⟨hl.2.2, ⟨⟨⟨lines', hM.kept⟩, fixed_keep hf h.base.fixed hrsp (by decide) (by decide), hf.frWord h.base.inTask (by decide) (by decide),
      ⟨sp, pb, h1, hps.proverState hM.same h3 h2, h3, by rw [e1, e2]; exact h4, by rw [e1, e2]; exact h5⟩, tables_keep hf hM.same (fun _ h ↦ h) h.base.tables h.base.capW (by decide) (by decide) (hst _),
      ⟨cw, hc0, hf.frWord hcw (by decide) (by decide)⟩, fun h0 ↦ absurd h0 (by omega)⟩, hopen, hi, hlast, ?_, ?_, ?_, ?_, ?_⟩, hr'⟩
    · rw [rg .r15 rfl]; exact h.size
    · have := frw (o := 88) (v := .var 18) rfl
      rwa [show ((Sym.var 18).eval (atY.envAt k (gY m0 st.data) st.data)).toNat = 2 ^ s.mu from h.size] at this
    · rw [rg .r12 rfl]
      show (reg st.data .rcx).toNat = i
      rw [e23, nat64 (by omega)]
    · rw [rg .r14 rfl]
      exact hf.frWord (hself (o := 1680) (by decide)) (by decide) (by decide)
    · rw [rg .rsi rfl]
      show (BitVec.ofNat 64 (wordOf st.data.dmem (fr m0 1840) 8)).toNat = _
      rw [nat64 (wordOf_lt _ _)]
      exact (h.opened.rows (by omega)).1.2
  · exfalso
    have h1 : CmpOp.apply .eq .W64 (reg st.data .r9) (reg st.data .rcx) = false := hl.2.1.1
    rw [e19, e23, ProverAsm.Commit.X64.Keep.eq_nat (by omega) (by omega)] at h1
    simp at h1

end

#guard_axioms enter_last

end

end ProverAsm.Whir.Rec.Last
