module

public import ProverAsm.Whir.Rec.Commit.Config
public import ProverAsm.Whir.Rec.Commit.Walks1
public import ProverAsm.Whir.Rec.Kit.Callee
public import ProverAsm.Whir.Rec.Kit.Stage
import all ProverAsm.Whir.Rec.Commit.Walks1
import ProverAsm.Commit.X64.Keep.PlanArith
import ProverAsm.Heavy

/-!
# A level's next commitment: the sizes and the encode's tables

From block `_370` (directive 2456) to the return of `standard` (2500).
-/

namespace ProverAsm.Whir.Rec.Commit

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Whir
open ProverAsm.Whir.Rec.Kit ProverAsm.Statement.Whir ProverAsm.Statement.Whir.X64
open LeanVM.Parameters LeanVM.Semantics LeanVM.Prover
open ProverAsm.Model.Whir.Recursive (LevelState)

set_option linter.unusedSectionVars false

@[expose] public section

/-- **What the model gives of the state `s` after the rounds and of the next level.** -/
structure SizesOk (s : LevelState) (next : Whir.Level) : Prop where
  size : s.p.size = 2 ^ s.mu
  fold : next.fold = 4
  le : 4 ≤ s.mu
  mu : s.mu ≤ 30
  rate : 1 ≤ next.logInvRate ∧ next.logInvRate ≤ 24

/-- The ghosts at directive 2456. -/
def gC (a : RecArgs) (next : Whir.Level) (m0 m : MachineData) (i : Nat) : Nat → BitVec 64
  | 17 => rspOf m0 - BitVec.ofNat 64 (recFrame + 8)
  | 18 => reg m .r15
  | 19 => reg m .r9
  | 20 => a.configBufs.folds
  | 21 => a.configBufs.rates
  | 23 => reg m .rcx
  | 24 => BitVec.ofNat 64 (wordOf m.dmem (fr m0 1680) 8)
  | 25 => BitVec.ofNat 64 (wordOf m.dmem (fr m0 1840) 8)
  | 26 => reg m .rdx
  | 27 => BitVec.ofNat 64 (wordOf m.dmem (fr m0 504) 8)
  | 28 => off a.configBufs.folds (8 * (i + 1))
  | 29 => off a.configBufs.rates (8 * (i + 1))
  | 30 => BitVec.ofNat 64 next.fold
  | 31 => BitVec.ofNat 64 next.logInvRate
  | _ => 0

/-- The ranges that the walk to `standard` writes. -/
def limC : List (Nat × Nat × Nat) := [(0, 0, 8), (0, 24, 32), (0, 96, 112), (0, 168, 176), (0, 664, 672), (0, 728, 736), (0, 760, 768), (0, 792, 800), (0, 1176, 1184), (0, 2584, 2592), (0, 3144, 3152)]

end

public section

theorem wordOf_lt (d : DataMem) (a : BitVec 64) : wordOf d a 8 < 2 ^ 64 :=
  Nat.lt_of_lt_of_le (digits_lt (fun j => ((d.get? (a + BitVec.ofNat 64 j)).getD 0).toNat) (fun j => UInt8.toNat_lt _) 8) (by decide)

/-- A word of data memory as the value it holds. -/
theorem word_self {d : DataMem} {a : BitVec 64} (h : Mapped d a 8) : WordAt d a 8 (BitVec.ofNat 64 (wordOf d a 8)).toNat :=
  ⟨h, by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (wordOf_lt d a)]⟩

theorem word_nat {d : DataMem} {a : BitVec 64} {v : Nat} (h : WordAt d a 8 v) : WordAt d a 8 (BitVec.ofNat 64 v).toNat :=
  ⟨h.1, by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (h.2 ▸ wordOf_lt d a)]; exact h.2⟩

/-- The logarithm that the code takes of a power of two. -/
theorem clz_log : ∀ j < 64, BinOp.apply .xor .W64 (UnOp.apply .clz .W64 (BitVec.ofNat 64 (2 ^ j))) (BitVec.ofNat 64 63) = BitVec.ofNat 64 j ∧
    UnOp.apply .clz .W64 (BitVec.ofNat 64 (2 ^ j)) = BitVec.ofNat 64 (63 - j) := by decide +kernel

section
variable [Host] {rt : Runtime} {S Sr : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {a : RecArgs} {W : Array E}
  {m0 : MachineData} {own : List (BitVec 64 × Nat)} {k i : Nat} {level next : Whir.Level} {before s : LevelState} {st st' s0 : MachineState}

local notation "Home'" => Home rt S σ T pool wp tb cell sc (a.owned ++ a.psBufs.blocks) a.ps m0
local notation "Args'" => Args σ T pool wp tb cell sc (a.owned ++ a.psBufs.blocks) a.ps m0 8

/-- The template's regions at directive 2456. -/
theorem readsC (hE : RecEntry rt S σ T pool wp tb cell sc a W m0) (H : Home') {lines' : Nat → BitVec 64 × Nat} {f : Nat} (h : CallKept rt S σ T pool wp tb cell sc f (a.owned ++ a.psBufs.blocks) a.ps m0 σ' lines' own st.data)
    (hn : a.levels[i + 1]? = some next) :
    Reads atC recFrame 8 S m0 st.data.dmem (gC a next m0 st.data i) [(off a.configBufs.folds (8 * (i + 1)), 8), (off a.configBufs.rates (8 * (i + 1)), 8)] := by
  obtain ⟨⟨-, h1⟩, ⟨-, h2⟩, h3⟩ := cfg_next hE H h hn
  refine ⟨rfl, fun r hr ↦ ?_, List.pairwise_pair.mpr h3, by decide⟩
  rcases List.mem_cons.mp hr with rfl | hr
  · exact h1
  · obtain rfl := List.mem_singleton.mp hr
    exact h2

/-- **The code from block `_370` reaches `standard`.** -/
theorem sizes_walk (hE : RecEntry rt S σ T pool wp tb cell sc a W m0) (H : Home') (hAr : Args') (hS : recFrame + 8 ≤ S) (hp : Placed recCode k)
    (hC : AtCommit rt S σ T pool wp tb cell sc a m0 σ' own i level before s st.data) (hpc : st.pc = Host.addrOf (k + 2456)) (hn : a.levels[i + 1]? = some next) (hO : SizesOk s next)
    (hd : i = 0 → s.mu + level.logInvRate = (a.levels.map (·.logInvRate)).headD 0 + a.μ - (a.levels.map (·.fold)).headD 0) (hr : Reaches s0 st) {R : MachineState → Prop}
    (cont : ∀ st' lines', Mid rt S σ T pool wp tb cell sc (a.owned ++ a.psBufs.blocks) a.ps m0 st.data.dmem own (recFrame + 8) σ' lines' own (frOf limC) st'.data →
      st'.pc = Kraken.label! standardLabel → retOf st'.data = Host.addrOf (k + 2500) → Reaches s0 st' →
      reg st'.data .rdi = fr m0 1504 → (reg st'.data .rsi).toNat = next.logInvRate + (s.mu - 4) → (reg st'.data .rbx).toNat = 4 → (reg st'.data .r14).toNat = s.mu - 4 → (reg st'.data .r15).toNat = 2 ^ s.mu →
      reg st'.data .r13 = 1 → FrWord m0 16 next.logInvRate st'.data → RecSizes m0 i level s st'.data → FrWord m0 752 2 st'.data → FrWord m0 784 0 st'.data →
      FrWord m0 96 (wordOf st.data.dmem (fr m0 504) 8) st'.data → Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  obtain ⟨lines', hk⟩ := hC.base.kept
  have hA := readsC (st := st) hE H hk hn
  obtain ⟨⟨w1, -⟩, ⟨w2, -⟩, -⟩ := cfg_next hE H hk hn
  obtain ⟨hl, -⟩ := List.getElem?_eq_some_iff.mp hn
  have hfx := hC.base.fixed
  have hfw : ∀ {o v : Nat}, (o, v) ∈ recFixed a → WordAt st.data.dmem (slot m0 recFrame o) 8 v := fun {o v} hm ↦ by
    have := hfx.words (o, v) hm
    rw [hfx.rsp] at this
    exact this
  have hself : ∀ {o : Nat}, o + 8 ≤ recFrame → WordAt st.data.dmem (slot m0 recFrame o) 8 (BitVec.ofNat 64 (wordOf st.data.dmem (fr m0 o) 8)).toNat := fun {o} ho ↦ word_self fun i hi ↦ by
    have hsl := slot_cases H hAr (F := recFrame) (by omega) (o := o + i) (by omega)
    have := hk.stk_map H (hsl.2.2 (by omega))
    rwa [slot, BitVec.ofNat_add, ← BitVec.add_assoc] at this
  have e18 : reg st.data .r15 = BitVec.ofNat 64 (2 ^ s.mu) := BitVec.eq_of_toNat_eq (by rw [hC.size, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide) (by have := hO.mu; omega))])
  have hlen : a.levels.length < 2 ^ 62 := by
    obtain ⟨-, -, -, -, -, -, ⟨⟨-, h1⟩, -⟩, -⟩ := hE.pre
    have := h1.1
    unfold NoWrap at this
    rw [List.length_map] at this
    omega
  have e19 : reg st.data .r9 = BitVec.ofNat 64 i := BitVec.eq_of_toNat_eq (by rw [hC.reg9, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)])
  have e23 : reg st.data .rcx = BitVec.ofNat 64 (a.levels.length - 1) := BitVec.eq_of_toNat_eq (by
    have h1 : wordOf st.data.dmem (fr m0 2048) 8 = a.levels.length - 1 := (hfw (o := 2048) (by simp [recFixed])).2
    rw [← hC.rcx.2, h1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)])
  have hpl : WordAt st.data.dmem (fr m0 512) 8 (2 ^ s.mu) := by
    obtain ⟨⟨p, ⟨⟨cap, -, -, h16, -⟩, -⟩, -⟩, -, -⟩ := hC.base.tables
    have := ProverAsm.Bus.X64.wordAt_of_usizeAt h16
    rw [Array.length_toList, hO.size, ← fr_off] at this
    exact this
  have ev : ∀ j, (atC.envAt k (gC a next m0 st.data i) st.data).vars j = gC a next m0 st.data i j := fun _ ↦ rfl
  refine ro_walk H hAr hA hk hS hp wC hpc ?_ ?_ ?_ ?_ ?_ rfl rfl ?_ hr ?_
  · intro p hp'
    simp only [atC, List.mem_cons, List.not_mem_nil, or_false] at hp'
    rcases hp' with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [show (Sym.ptr 0 8) = Sym.ptr 0 ((0 + 8 : Nat) : Int) from rfl, hA.eval_ptr (k := k) 0]
      exact hk.rsp.trans (by unfold slot; simp)
    · rfl
    · rfl
    · rfl
    · rfl
    · show reg st.data .r12 = reg st.data .rcx
      have h1 : wordOf st.data.dmem (fr m0 728) 8 = a.levels.length - 1 := (hfw (o := 728) (v := a.levels.length - 1) (by simp [recFixed])).2
      rw [e23]
      exact BitVec.eq_of_toNat_eq (by rw [← hC.r12.2, h1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)])
    · exact hC.one
  · intro w hw h0
    simp only [atC, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨rfl, by decide, by show WordAt _ _ 8 (reg st.data .r9).toNat; rw [hC.reg9]; exact hC.index⟩
    · exact ⟨rfl, by decide, hself (o := 504) (by decide)⟩
    · exact ⟨rfl, by decide, by show WordAt _ _ 8 (reg st.data .r15).toNat; rw [hC.size]; exact hpl⟩
    · exact ⟨rfl, by decide, by show WordAt _ _ 8 (reg st.data .rcx).toNat; rw [e23]; exact word_nat (hfw (by simp [recFixed]))⟩
    · exact ⟨rfl, by decide, hself (o := 1680) (by decide)⟩
    · exact ⟨rfl, by decide, hself (o := 1840) (by decide)⟩
    · exact ⟨rfl, by decide, hfw (o := 2080) (v := a.configBufs.folds.toNat) (by simp [recFixed])⟩
    · exact ⟨rfl, by decide, hfw (o := 2648) (v := a.configBufs.rates.toNat) (by simp [recFixed])⟩
    · exact absurd h0 (by decide)
    · exact absurd h0 (by decide)
  · intro w hw h0
    simp only [atC, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals try exact absurd rfl h0
    · intro i' hi'
      have := known_word (d := st.data) (word_nat w1) hi'
      show st.data.dmem.get? (off a.configBufs.folds (8 * (i + 1)) + BitVec.ofNat 64 (0 + i')) = _
      rw [Nat.zero_add]
      exact this
    · intro i' hi'
      have := known_word (d := st.data) (word_nat w2) hi'
      show st.data.dmem.get? (off a.configBufs.rates (8 * (i + 1)) + BitVec.ofNat 64 (0 + i')) = _
      rw [Nat.zero_add]
      exact this
  · intro p hp'
    exact absurd hp' List.not_mem_nil
  · intro p hp'
    have e : ∀ x y : BitVec 64, y = BitVec.ofNat 64 i → BinOp.apply .add .W64 x (BinOp.apply .mul .W64 (BinOp.apply .add .W64 y (BitVec.ofNat 64 1)) (BitVec.ofNat 64 8)) = off x (8 * (i + 1)) + BitVec.ofInt 64 0 := by
      rintro x y rfl
      simp only [BinOp.apply, low_W64, ext_W64, off]
      rw [← BitVec.ofNat_add, ← BitVec.ofNat_mul, Nat.mul_comm]
      simp
    simp only [atC, List.mem_cons, List.not_mem_nil, or_false] at hp'
    rcases hp' with rfl | rfl
    · exact e _ _ e19
    · exact e _ _ e19
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, trivial⟩
    all_goals first | exact trivial | rfl
  have hmu := hO.mu
  have hge := hO.le
  have hpw : 2 ^ s.mu < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) (by omega)
  have b0 : (SBool.cmp .eq .W64 (.bin .and .W64 (.var 18) (.var 18)) (.lit 0)).eval (atC.envAt k (gC a next m0 st.data i) st.data) = false := by
    show CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (reg st.data .r15) (reg st.data .r15)) (BitVec.ofNat 64 0) = false
    rw [e18]
    simp only [BinOp.apply, low_W64, ext_W64, BitVec.and_self]
    rw [ProverAsm.Commit.X64.Keep.eq_nat hpw (by decide)]
    exact decide_eq_false (Nat.ne_of_gt (Nat.two_pow_pos _))
  have b1 : (SBool.not (.cmp .eq .W64 (.var 18) (.var 18))).eval (atC.envAt k (gC a next m0 st.data i) st.data) = false := by
    show (!CmpOp.apply .eq .W64 (reg st.data .r15) (reg st.data .r15)) = false
    rw [e18, ProverAsm.Commit.X64.Keep.eq_nat hpw hpw]
    simp
  have b2 : (SBool.cmp .eq .W64 (.var 19) (.var 23)).eval (atC.envAt k (gC a next m0 st.data i) st.data) = false := by
    show CmpOp.apply .eq .W64 (reg st.data .r9) (reg st.data .rcx) = false
    rw [e19, e23, ProverAsm.Commit.X64.Keep.eq_nat (by omega) (by omega)]
    exact decide_eq_false (by omega)
  have b3 : (SBool.cmp .ult .W64 (.bin .xor .W64 (.un .clz .W64 (.var 18)) (.lit 63)) (.var 30)).eval (atC.envAt k (gC a next m0 st.data i) st.data) = false := by
    show CmpOp.apply .ult .W64 (BinOp.apply .xor .W64 (UnOp.apply .clz .W64 (reg st.data .r15)) (BitVec.ofNat 64 63)) (BitVec.ofNat 64 next.fold) = false
    rw [e18, (clz_log _ (by omega)).1, hO.fold, ProverAsm.Commit.X64.Keep.ult_nat (by omega) (by decide)]
    exact decide_eq_false (by omega)
  have no : ∀ {b : Bool} {C : Prop}, b = false → b = true → C := fun h1 h2 ↦ absurd (h1.symm.trans h2) (by decide)
  have mid0 : Mid rt S σ T pool wp tb cell sc (a.owned ++ a.psBufs.blocks) a.ps m0 st.data.dmem own recFrame σ' lines' own [] st.data := ⟨⟨hk, fun _ _ _ ↦ rfl, fun _ _ _ _ ↦ rfl, fun _ h ↦ h⟩, fun _ _ ↦ rfl⟩
  have fin : ∀ (lf : Leaf) (v : Sym), lf.stop = .call standardLabel 2500 → lf.S.reg .rsp = some (.ptr 0 0) → writesWithin lf.S limC = true →
      (lf.S.reg .rdi = some (.ptr 0 1512) ∧ lf.S.reg .rsi = some (.bin .add .W64 (.var 31) (.bin .sub .W64 (.bin .xor .W64 (.un .clz .W64 (.var 18)) (.lit 63)) (.var 30))) ∧ lf.S.reg .rbx = some (.var 30) ∧
        lf.S.reg .r14 = some (.bin .sub .W64 (.bin .xor .W64 (.un .clz .W64 (.var 18)) (.lit 63)) (.var 30)) ∧ lf.S.reg .r15 = some (.var 18) ∧ lf.S.reg .r13 = some (.lit 1)) →
      (hasWord atC lf.S 0 (16 + 8) (.var 31) && hasWord atC lf.S 0 (88 + 8) (.var 18) && hasWord atC lf.S 0 (160 + 8) (.bin .xor .W64 (.un .clz .W64 (.var 18)) (.lit 63)) &&
        hasWord atC lf.S 0 (720 + 8) (.un .clz .W64 (.var 18)) && hasWord atC lf.S 0 (656 + 8) v && hasWord atC lf.S 0 (2576 + 8) (.bin .add .W64 (.var 19) (.lit 1)) && hasWord atC lf.S 0 (752 + 8) (.lit 2) &&
        hasWord atC lf.S 0 (784 + 8) (.lit 0) && hasWord atC lf.S 0 (96 + 8) (.var 27)) = true →
      (v.eval (atC.envAt k (gC a next m0 st.data i) st.data)).toNat = 2 ^ (s.mu + level.logInvRate) →
      ∀ st', lf.Holds (atC.envAt k (gC a next m0 st.data i) st.data) k st' → Reaches s0 st' → Eventually (step1 Host.exe) R st' := by
    rintro lf v hst hsp hlim ⟨r1, r2, r3, r4, r5, r6⟩ hws hv st' hl hr'
    simp only [Bool.and_eq_true] at hws
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨w1, w2⟩, w3⟩, w4⟩, w5⟩, w6⟩, w7⟩, w8⟩, w9⟩ := hws
    have hpc' : st'.pc = Kraken.label! standardLabel ∧ retOf st'.data = Host.addrOf (k + 2500) := by
      have := hl.2.2
      rw [hst] at this
      exact this
    have hmid := mid0.leaf H hAr hS hA hl (f' := recFrame + 8) (o := 0) hsp (by omega) hlim (by decide)
    have hclz : BinOp.apply .xor .W64 (UnOp.apply .clz .W64 (reg st.data .r15)) (BitVec.ofNat 64 63) = BitVec.ofNat 64 s.mu := by rw [e18]; exact (clz_log _ (by omega)).1
    have frw : ∀ {o : Nat} {v : Sym}, hasWord atC lf.S 0 (o + 8) v = true → FrWord m0 o (v.eval (atC.envAt k (gC a next m0 st.data i) st.data)).toNat st'.data := fun h ↦ ro_fr hA hl h
    have hrt := hO.rate
    have h14 : BinOp.apply .sub .W64 (BinOp.apply .xor .W64 (UnOp.apply .clz .W64 (reg st.data .r15)) (BitVec.ofNat 64 63)) (BitVec.ofNat 64 next.fold) = BitVec.ofNat 64 (s.mu - 4) := by
      rw [hclz, hO.fold, ProverAsm.Commit.X64.Keep.sub_nat hge (by omega)]
    have nat : ∀ {n : Nat}, n < 2 ^ 64 → (BitVec.ofNat 64 n).toNat = n := fun h ↦ by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]
    refine cont st' lines' hmid hpc'.1 hpc'.2 hr' ((hl.1.regs _ _ r1).trans (hA.eval_ptr (k := k) 1504)) ?_ ?_ ?_ ?_ ((hl.1.regs _ _ r6).trans rfl) ?_ ⟨?_, ?_, ?_, ?_, ?_⟩ (frw w7) (frw w8) ?_
    · rw [show reg st'.data .rsi = _ from hl.1.regs _ _ r2]
      refine (congrArg (fun z ↦ (BinOp.apply .add .W64 (BitVec.ofNat 64 next.logInvRate) z).toNat) h14).trans ?_
      rw [ProverAsm.Commit.X64.Keep.add_nat, nat (by omega)]
    · rw [show reg st'.data .rbx = _ from hl.1.regs _ _ r3]
      show (BitVec.ofNat 64 next.fold).toNat = _
      rw [hO.fold]
      rfl
    · rw [show reg st'.data .r14 = _ from hl.1.regs _ _ r4]
      exact (congrArg BitVec.toNat h14).trans (nat (by omega))
    · rw [show reg st'.data .r15 = _ from hl.1.regs _ _ r5]
      exact hC.size
    · have := frw w1
      rwa [show ((Sym.var 31).eval (atC.envAt k (gC a next m0 st.data i) st.data)).toNat = next.logInvRate from nat (by omega)] at this
    · have := frw w2
      rwa [show ((Sym.var 18).eval (atC.envAt k (gC a next m0 st.data i) st.data)).toNat = 2 ^ s.mu from hC.size] at this
    · have := frw w3
      rwa [show ((Sym.bin .xor .W64 (.un .clz .W64 (.var 18)) (.lit 63)).eval (atC.envAt k (gC a next m0 st.data i) st.data)).toNat = s.mu from by
        exact (congrArg BitVec.toNat hclz).trans (nat (by omega))] at this
    · have := frw w4
      rwa [show ((Sym.un .clz .W64 (.var 18)).eval (atC.envAt k (gC a next m0 st.data i) st.data)).toNat = 63 - s.mu from by
        show (UnOp.apply .clz .W64 (reg st.data .r15)).toNat = _
        rw [e18, (clz_log _ (by omega)).2, nat (by omega)]] at this
    · have := frw w5
      rwa [hv] at this
    · have := frw w6
      rwa [show ((Sym.bin .add .W64 (.var 19) (.lit 1)).eval (atC.envAt k (gC a next m0 st.data i) st.data)).toNat = i + 1 from by
        show (BinOp.apply .add .W64 (reg st.data .r9) (BitVec.ofNat 64 1)).toNat = _
        rw [e19, ProverAsm.Commit.X64.Keep.add_nat, nat (by omega)]] at this
    · have := frw w9
      rwa [show ((Sym.var 27).eval (atC.envAt k (gC a next m0 st.data i) st.data)).toNat = wordOf st.data.dmem (fr m0 504) 8 from nat (wordOf_lt _ _)] at this
  have htag : ∀ {b : Bool}, (SBool.cmp .eq .W64 (.var 24) (.lit 18446744073709551615)).eval (atC.envAt k (gC a next m0 st.data i) st.data) = b → b = decide (wordOf st.data.dmem (Contract.Whir.fr m0 1680) 8 = 18446744073709551615) := fun {b} h ↦ by
    have h : CmpOp.apply .eq .W64 (BitVec.ofNat 64 (wordOf st.data.dmem (Contract.Whir.fr m0 1680) 8)) (BitVec.ofNat 64 18446744073709551615) = b := h
    rw [← h, ProverAsm.Commit.X64.Keep.eq_nat (wordOf_lt _ _) (by decide)]
  refine ⟨fun _ h _ ↦ no b0 h.2.1.1, fun _ h _ ↦ no b1 h.2.1.1, fun _ h _ ↦ no b2 h.2.1.1, fun _ h _ ↦ no b2 h.2.1.1, fun _ h _ ↦ no b3 h.2.1.1, fun _ h _ ↦ no b2 h.2.1.1, fun st' h hr' ↦ ?_,
    fun _ h _ ↦ no b2 h.2.1.1, fun _ h _ ↦ no b2 h.2.1.1, fun _ h _ ↦ no b3 h.2.1.1, fun _ h _ ↦ no b2 h.2.1.1, fun st' h hr' ↦ ?_, trivial⟩
  · -- No later commitment is opened: level 0.
    refine fin _ (.var 26) rfl rfl (by decide +kernel) ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ (by decide +kernel) ?_ st' h hr'
    have ht := htag h.2.1.2.2.2.2.1
    have hi : i = 0 := Classical.byContradiction fun hi ↦ by
      have hh := hC.opened.held
      unfold OpenedHeld at hh
      rw [ite_eq_right hi] at hh
      obtain ⟨b, hh⟩ := hh
      have h1 : wordOf st.data.dmem (fr m0 1680) 8 < 2 := hh.1.1
      have h2 := of_decide_eq_true ht.symm
      omega
    have h1 : wordOf st.data.dmem (fr m0 2056) 8 = _ := (hfw (o := 2056) (v := 2 ^ ((a.levels.map (·.logInvRate)).headD 0 + a.μ - (a.levels.map (·.fold)).headD 0)) (by simp [recFixed])).2
    show (reg st.data .rdx).toNat = _
    rw [← hC.rdx.2, h1, hd hi]
  · refine fin _ (.var 25) rfl rfl (by decide +kernel) ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ (by decide +kernel) ?_ st' h hr'
    have ht := htag h.2.1.2.2.2.2.1
    have hi : i ≠ 0 := fun hi ↦ by
      have h1 := (hC.base.none hi).2
      exact of_decide_eq_false ht.symm h1
    show (BitVec.ofNat 64 (wordOf st.data.dmem (fr m0 1840) 8)).toNat = _
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (wordOf_lt _ _)]
    exact (hC.opened.rows hi).1.2

end

end

end ProverAsm.Whir.Rec.Commit
