module

public import ProverAsm.Whir.Rec.Zero.EntryKit
public import ProverAsm.Whir.Rec.Zero.EntryArith
public import ProverAsm.Whir.Rec.Zero.EntryWalks
import all ProverAsm.Whir.Rec.Zero.EntryWalks
import ProverAsm.Whir.Rec.Rounds.State
import ProverAsm.Whir.Rec.Kit.Arg
import ProverAsm.Model.Merkle.Ood.Commit
import ProverAsm.Heavy

/-!
# The recursive prover's entry: the checks of the sizes (x86-64)

`enter_checks`: from the entry to directive 58. The code pushes its registers and makes its frame; none of its first six checks fails.
-/

namespace ProverAsm.Whir.Rec.Zero

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Whir
open ProverAsm.Statement.Whir ProverAsm.Statement.Whir.X64 ProverAsm.Whir.Rec.Kit ProverAsm.Whir.Rec.Commit ProverAsm.Whir.Rec.Weights
open ProverAsm.Commit.X64.Keep (add_nat sub_nat ult_nat eq_nat)
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Prover

set_option linter.unusedSectionVars false

@[expose] public section

/-- The blocks that the cuts follow at the entry: `A`'s, the stack's, the commitment's, the terms', the transcript's. -/
def own0 (a : RecArgs) (m0 : MachineData) : List (BitVec 64 × Nat) := blkAt m0.dmem a.basis 24 ++ (stayBlocks a m0.dmem ++ a.psBufs.blocks)

/-- Words of the frame. -/
def Ws [Kraken.Labels] (m0 : MachineData) (l : List (Nat × Nat)) (m : MachineData) : Prop := ∀ w ∈ l, FrWord m0 w.1 w.2 m

/-- The words that the first checks leave. -/
def words58 (a : RecArgs) : List (Nat × Nat) :=
  [(16, a.stack.length), (544, a.data.toNat), (2064, a.levels.length), (2072, a.config.toNat), (2080, a.configBufs.folds.toNat), (2648, a.configBufs.rates.toNat)]

/-- **Directive 58**: the frame is there, the first checks are done. -/
structure At58 [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (T : Nat) (pool wp tb cell : BitVec 64) (sc : Scratches) (a : RecArgs) (m0 m : MachineData) : Prop where
  kept : CallKept rt S σ T pool wp tb cell sc recFrame (a.owned ++ a.psBufs.blocks) a.ps m0 σ sc.lines (own0 a m0) m
  same : OwnSame ((a.ps, proverStateBytes) :: own0 a m0) m0.dmem m.dmem
  words : Ws m0 (words58 a) m
  arg : FrWord m0 7824 a.ps.toNat m
  rsi : reg m .rsi = BitVec.ofNat 64 (a.μ - 6)
  r9 : reg m .r9 = BitVec.ofNat 64 a.nLanes
  r10 : reg m .r10 = BitVec.ofNat 64 64
  r11 : reg m .r11 = BitVec.ofNat 64 1
  r12 : reg m .r12 = BitVec.ofNat 64 (a.nLanes - 1)
  r13 : reg m .r13 = BitVec.ofNat 64 6
  r14 : reg m .r14 = BitVec.ofNat 64 a.levels.length
  r15 : reg m .r15 = a.stackVec
  rbx : reg m .rbx = a.basis
  rbp : reg m .rbp = BitVec.ofNat 64 (a.μ - 6 + a.ρ)

end

/-- The values of the entry's ghosts. -/
@[expose] public def valsA (a : RecArgs) (m0 : MachineData) : List (BitVec 64) :=
  [a.stackVec, a.data, a.config, a.configBufs.rates, a.configBufs.folds, a.basis, BitVec.ofNat 64 a.μ, reg m0 .rbx, reg m0 .rbp, reg m0 .r12, reg m0 .r13, reg m0 .r14, reg m0 .r15, BitVec.ofNat 64 a.levels.length,
    BitVec.ofNat 64 a.ρ, BitVec.ofNat 64 a.stack.length, BitVec.ofNat 64 (a.μ - 6 + a.ρ), BitVec.ofNat 64 (ProverAsm.Statement.Commit.X64.rowWordsOf a.nLanes)]

public section

section
variable [Host] {rt : Runtime} {S : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {a : RecArgs} {W : Array E}
  {m0 : MachineData} {own : List (BitVec 64 × Nat)} {lines' : Nat → BitVec 64 × Nat} {k : Nat} {st s0 : MachineState} {R : MachineState → Prop}

theorem enter_checks (hp : Placed recCode k) (hS : recFrame + 8 ≤ S) (hE : RecEntry rt S σ T pool wp tb cell sc a W m0) (hI : RecImage S σ T pool wp tb cell sc a m0) (htb : sc.tbs 0 = tb) (hB : RecShape a) (hT : BasisTaken a m0.dmem)
    (cont : ∀ st, At58 rt S σ T pool wp tb cell sc a m0 st.data → st.pc = Host.addrOf (k + 58) → Reaches ⟨m0, Host.addrOf k⟩ st → Eventually (step1 Host.exe) R st) :
    Eventually (step1 Host.exe) R ⟨m0, Host.addrOf k⟩ := by
  have H := home_of hE hI htb
  have hAr := args_of hE hI
  have hN := nums hE hB
  have hw := arg_words hE hN
  obtain ⟨hmu0, hmu⟩ := hN.mu
  obtain ⟨hl1, hl2⟩ := hN.lanes
  have hL : 0 < a.levels.length := by obtain ⟨q, rest, hh⟩ := hN.head; rw [hh]; exact Nat.succ_pos _
  have hL64 := hN.levels
  have hlen64 : a.nLanes * 2 ^ (a.μ - 6) < 2 ^ 31 := Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_lt_of_le hl2 (Nat.pow_le_pow_right (by decide) (by omega : a.μ - 6 ≤ 24)) (Nat.two_pow_pos _)) (by decide)
  obtain ⟨hrw1, hrw2⟩ := ProverAsm.Model.Merkle.rowWordsOf_bounds (nLanes := a.nLanes) (by omega)
  have hrw1 : a.nLanes ≤ ProverAsm.Statement.Commit.X64.rowWordsOf a.nLanes := hrw1
  have hrw2 : ProverAsm.Statement.Commit.X64.rowWordsOf a.nLanes ≤ 64 := hrw2
  obtain ⟨n1, n2, -⟩ := sizes_mu _ hmu hmu0
  obtain ⟨n3, n4⟩ := sizes_rate _ hmu hmu0 _ hN.rate.2
  obtain ⟨n5, n6, -⟩ := sizes_len _ hmu hmu0 _ hl2
  obtain ⟨hrt, -, -, hdf, -, hdi, -, -, hsi, hdx, -, -, -, -, hcx, -, -, -, h9, -⟩ := hE.pre
  have hsi : reg m0 .rsi = BitVec.ofNat 64 a.μ := by rw [← hsi, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have p0 : ∀ x : BitVec 64, x + BitVec.ofInt 64 0 = x := BitVec.add_zero
  have hm8 : ∀ {p v : BitVec 64}, WordAt m0.dmem p 8 v.toNat → Mapped m0.dmem p 8 := fun h ↦ h.1
  -- The regions.
  have hr : ∀ r ∈ [(a.stackVec, 24), (a.data, 168), (a.config, 64), (a.configBufs.rates, 8), (a.configBufs.folds, 8)], ProverAsm.Whir.Open.Seen S m0 8 m0.dmem r := fun r hr ↦ by
    have hr6 : r ∈ argRegs a := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl <;> simp [argRegs]
    obtain ⟨r', h1, h2, h3⟩ := argRegs_sub hL r hr6
    have h0 : 0 < r.2 ∧ Mapped m0.dmem r.1 r.2 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl
      · exact ⟨Nat.succ_pos _, hw.stack⟩
      · exact ⟨Nat.succ_pos _, hE.dataMap⟩
      · exact ⟨Nat.succ_pos _, hw.config⟩
      · exact ⟨Nat.succ_pos _, hm8 hw.rate⟩
      · exact ⟨Nat.succ_pos _, hm8 hw.fold⟩
    exact (args_read hE h1 h2 h3 h0.1 h0.2).1
  have hpw : [(a.stackVec, 24), (a.data, 168), (a.config, 64), (a.configBufs.rates, 8), (a.configBufs.folds, 8)].Pairwise fun r r' ↦ Apart r.1 r.2 r'.1 r'.2 :=
    (args_apart hE hL).sublist (.cons_cons _ (.cons _ (List.Sublist.refl _)))
  have hfm := ProverAsm.Whir.Open.frameReg_map0 H hAr hS
  let g := ProverAsm.Whir.Open.ghosts m0 recFrame (valsA a m0)
  have hrs : atA.regions g = ProverAsm.Whir.Open.frameReg m0 recFrame 8 :: [(a.stackVec, 24), (a.data, 168), (a.config, 64), (a.configBufs.rates, 8), (a.configBufs.folds, 8)] := rfl
  refine ProverAsm.Whir.Open.tmpl_walk (s0 := ⟨m0, Host.addrOf k⟩) H hAr hS hfm hp wA ⟨rfl, rfl, rfl⟩ hrs hr hpw rfl (fun p hp' ↦ ?_) (fun w hw' ↦ ?_) (fun p hp' ↦ by cases hp') ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩
    (.refl _) ⟨fun st' hl _ ↦ ?_, fun st' hl _ ↦ ?_, fun st' hl _ ↦ ?_, fun st' hl _ ↦ ?_, fun st' hl _ ↦ ?_, fun st' hl _ ↦ ?_, fun st' hl _ ↦ ?_, fun st' hl hr1 ↦ ?_, trivial⟩
  · simp only [atA, List.mem_cons, List.not_mem_nil, or_false] at hp'
    rcases hp' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · show rspOf m0 = rspOf m0 - BitVec.ofNat 64 7824 + BitVec.ofNat 64 7824
      rw [BitVec.sub_add_cancel]
    · exact hdi.trans (p0 _).symm
    · exact hsi
    · exact hdx.trans (p0 _).symm
    · exact hcx
    · exact h9.trans (p0 _).symm
    all_goals rfl
  · have z0 : ∀ {x : BitVec 64} {v : Nat}, WordAt m0.dmem x 8 v → WordAt m0.dmem (x + BitVec.ofNat 64 0) 8 v := fun h ↦ by rwa [show ∀ x : BitVec 64, x + BitVec.ofNat 64 0 = x from BitVec.add_zero]
    have q0 : ∀ {x y : BitVec 64}, WordAt m0.dmem x 8 y.toNat → WordAt m0.dmem x 8 (y + BitVec.ofInt 64 0).toNat := fun h ↦ by rwa [p0]
    simp only [atA, List.mem_cons, List.not_mem_nil, or_false] at hw'
    rcases hw' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨rfl, q0 hw.rates⟩
    · exact ⟨rfl, hw.lenR⟩
    · exact ⟨rfl, q0 hw.folds⟩
    · exact ⟨rfl, hw.lenF⟩
    · exact ⟨rfl, z0 hw.fold⟩
    · exact ⟨rfl, z0 hw.rate⟩
    · exact ⟨rfl, hw.len⟩
    · exact ⟨rfl, hw.height⟩
    · exact ⟨rfl, hw.row⟩
    · exact ⟨rfl, hw.row'⟩
  · exfalso
    have h : CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (BitVec.ofNat 64 a.levels.length) (BitVec.ofNat 64 a.levels.length)) (BitVec.ofNat 64 0) = true := hl.2.1.1
    rw [and_self64, eq_nat (by omega) (by decide), decide_eq_true_eq] at h
    omega
  · exfalso
    have h : CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (BitVec.ofNat 64 a.levels.length) (BitVec.ofNat 64 a.levels.length)) (BitVec.ofNat 64 0) = true := hl.2.1.1
    rw [and_self64, eq_nat (by omega) (by decide), decide_eq_true_eq] at h
    omega
  · exfalso
    have h : (!CmpOp.apply .eq .W64 (BitVec.ofNat 64 a.stack.length) (BinOp.apply .shl .W64 (BinOp.apply .shr .W64 (BitVec.ofNat 64 a.stack.length) (BinOp.apply .sub .W64 (BitVec.ofNat 64 a.μ) (BitVec.ofNat 64 6)))
      (BinOp.apply .sub .W64 (BitVec.ofNat 64 a.μ) (BitVec.ofNat 64 6)))) = true := hl.2.1.1
    rw [n1, hN.len, n5, n6, eq_nat (by omega) (by omega)] at h
    simp at h
  · exfalso
    have h : (!CmpOp.apply .ult .W64 (BinOp.apply .add .W64 (BinOp.apply .shr .W64 (BitVec.ofNat 64 a.stack.length) (BinOp.apply .sub .W64 (BitVec.ofNat 64 a.μ) (BitVec.ofNat 64 6))) (BitVec.ofNat 64 18446744073709551615))
      (BitVec.ofNat 64 64)) = true := hl.2.1.1
    rw [n1, hN.len, n5, lanes_pred _ hl2 hl1, ult_nat (by omega) (by decide), Bool.not_eq_true', decide_eq_false_iff_not] at h
    omega
  · exfalso
    have h : (!CmpOp.apply .eq .W64 (BinOp.apply .shl .W64 (BitVec.ofNat 64 (ProverAsm.Statement.Commit.X64.rowWordsOf a.nLanes)) (UnOp.apply (.zext .W8) .W32 (UnOp.apply (.bytes 0 1) .W64 (BitVec.ofNat 64 (a.μ - 6 + a.ρ)))))
      (BinOp.apply .shl .W64 (BitVec.ofNat 64 (ProverAsm.Statement.Commit.X64.rowWordsOf a.nLanes)) (BinOp.apply .and .W32 (BinOp.apply .add .W32 (BinOp.apply .sub .W64 (BitVec.ofNat 64 a.μ) (BitVec.ofNat 64 6))
        (UnOp.apply (.bytes 0 4) .W64 (BitVec.ofNat 64 a.ρ))) (BitVec.ofNat 64 63)))) = true := hl.2.1.1
    rw [n1, n3, n4, ProverAsm.Commit.X64.Absorb.eq_apply, decide_eq_true rfl] at h
    cases h
  · exfalso
    have h : (!CmpOp.apply .ult .W64 (BinOp.apply .shr .W64 (BitVec.ofNat 64 a.stack.length) (BinOp.apply .sub .W64 (BitVec.ofNat 64 a.μ) (BitVec.ofNat 64 6))) (BitVec.ofNat 64 (ProverAsm.Statement.Commit.X64.rowWordsOf a.nLanes)) &&
      !CmpOp.apply .eq .W64 (BinOp.apply .shr .W64 (BitVec.ofNat 64 a.stack.length) (BinOp.apply .sub .W64 (BitVec.ofNat 64 a.μ) (BitVec.ofNat 64 6))) (BitVec.ofNat 64 (ProverAsm.Statement.Commit.X64.rowWordsOf a.nLanes))) = true := hl.2.1.1
    rw [n1, hN.len, n5, ult_nat (by omega) (by omega), eq_nat (by omega) (by omega)] at h
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at h
    omega
  · exfalso
    have h : (!CmpOp.apply .ult .W64 (BitVec.ofNat 64 (ProverAsm.Statement.Commit.X64.rowWordsOf a.nLanes)) (BitVec.ofNat 64 64) && !CmpOp.apply .eq .W64 (BitVec.ofNat 64 (ProverAsm.Statement.Commit.X64.rowWordsOf a.nLanes)) (BitVec.ofNat 64 64)) = true := hl.2.1.1
    rw [ult_nat (by omega) (by omega), eq_nat (by omega) (by omega)] at h
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at h
    omega
  · have hwf := ProverAsm.Whir.Open.tmpl_wf (k := k) (st := ⟨m0, Host.addrOf k⟩) H hAr hS hfm hrs hr hpw
    have h1 := H.rsp
    have hfr : recFrame = 7816 := rfl
    have hlim : writesWithin wA.S6 [(0, 8, 7824)] = true := by decide +kernel
    have hsame : SameOutside m0.dmem st'.data.dmem (scratch m0 S) := (hl.1.sameOutside_within hwf hlim).mono fun q ⟨p, hp', b, n, hb, h3, h4⟩ ↦ by
      rw [List.mem_singleton] at hp'
      subst hp'
      have hb : some (ProverAsm.Whir.Open.frameReg m0 recFrame 8) = some (b, n) := hb
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb)
      have h5 := H.sub (n := recFrame + 8) hS
      simp only [recFrame] at h3 h4 h5 hS
      exact H.stk.mpr (by omega)
    have word : ∀ {o : Nat} {v : Sym}, hasWord atA wA.S6 0 (o + 8) v = true → WordAt st'.data.dmem (slot m0 recFrame o) 8 (v.eval (atA.envAt k g m0)).toNat := fun h ↦ ProverAsm.Whir.Open.tmpl_word (st := ⟨m0, Host.addrOf k⟩) hrs hl h
    have rg : ∀ (r : Reg64) (v : Sym) {x : BitVec 64}, wA.S6.reg r = some v → v.eval (atA.envAt k g m0) = x → reg st'.data r = x := fun _ _ _ h hx ↦ (ProverAsm.Whir.Open.tmpl_reg (st := ⟨m0, Host.addrOf k⟩) hl h).trans hx
    have push : ∀ x ≤ recFrame, slot m0 recFrame (recFrame - x) = rspOf m0 - BitVec.ofNat 64 x := fun x hx ↦ by
      have hx' := H.sub (n := x) (by omega)
      have hF := H.sub (n := recFrame) (by omega)
      apply BitVec.eq_of_toNat_eq
      rw [slot, toNat_add_ofNat _ _ (by omega), hF, hx']
      omega
    obtain ⟨o1, o2, o3⟩ := own_entry hE hT
    have hk0 : CallKept rt S σ T pool wp tb cell sc recFrame (a.owned ++ a.psBufs.blocks) a.ps m0 σ sc.lines (a.owned ++ a.psBufs.blocks) st'.data := by
      refine CallKept.start H o3 ?_ (hl.1.df.trans hdf) (fun r hr' ↦ ?_) (hl.1.kept_ro hwf) hsame
      · exact rg .rsp (.ptr 0 8) rfl (ProverAsm.Whir.Open.body_rsp recFrame).symm
      · simp only [pushed, List.mem_cons, List.not_mem_nil, or_false] at hr'
        rcases hr' with rfl | rfl | rfl | rfl | rfl | rfl
        · have := word (o := 7768) (v := .var 25) (by decide +kernel)
          rwa [show (7768 : Nat) = recFrame - 48 from rfl, push _ (by decide)] at this
        · have := word (o := 7776) (v := .var 27) (by decide +kernel)
          rwa [show (7776 : Nat) = recFrame - 40 from rfl, push _ (by decide)] at this
        · have := word (o := 7784) (v := .var 28) (by decide +kernel)
          rwa [show (7784 : Nat) = recFrame - 32 from rfl, push _ (by decide)] at this
        · have := word (o := 7792) (v := .var 29) (by decide +kernel)
          rwa [show (7792 : Nat) = recFrame - 24 from rfl, push _ (by decide)] at this
        · have := word (o := 7800) (v := .var 30) (by decide +kernel)
          rwa [show (7800 : Nat) = recFrame - 16 from rfl, push _ (by decide)] at this
        · have := word (o := 7808) (v := .var 26) (by decide +kernel)
          rwa [show (7808 : Nat) = recFrame - 8 from rfl, push _ (by decide)] at this
    refine cont st' ⟨ProverAsm.Whir.Rec.Rounds.kept_sub hk0 o1 o2, fun b hb q hq ↦ hsame q fun hx ↦ ?_, fun w hw' ↦ ?_, ?_, rg .rsi _ rfl n1, rg .r9 (.bin .shr .W64 (.var 33) (.bin .sub .W64 (.var 24) (.lit 6))) rfl ?_, rg .r10 _ rfl rfl, rg .r11 _ rfl rfl,
      rg .r12 (.bin .add .W64 (.bin .shr .W64 (.var 33) (.bin .sub .W64 (.var 24) (.lit 6))) (.lit 18446744073709551615)) rfl ?_, rg .r13 _ rfl rfl, rg .r14 (.var 31) rfl rfl, rg .r15 (.ptr 1 0) rfl (p0 _), rg .rbx (.var 23) rfl rfl,
      rg .rbp (.bin .and .W32 (.bin .add .W32 (.bin .sub .W64 (.var 24) (.lit 6)) (.un (.bytes 0 4) .W64 (.var 32))) (.lit 63)) rfl ?_⟩ hl.2.2 hr1
    · have hx' : scratchRet m0 S q := H.stkR.mpr (by have := H.stk.mp hx; omega)
      refine H.stk_blocks hx' ?_
      rcases List.mem_cons.mp hb with rfl | hb
      · exact ⟨_, List.mem_cons_self, hq⟩
      · exact ⟨b, List.mem_cons_of_mem _ (o1 b hb), hq⟩
    · simp only [words58, List.mem_cons, List.not_mem_nil, or_false] at hw'
      rcases hw' with rfl | rfl | rfl | rfl | rfl | rfl
      · have := word (o := 16) (v := .var 33) (by decide +kernel)
        rwa [show (Sym.var 33).eval _ = BitVec.ofNat 64 a.stack.length from rfl, nat64 (by rw [hN.len]; omega)] at this
      · have := word (o := 544) (v := .ptr 2 0) (by decide +kernel)
        rwa [show (Sym.ptr 2 0).eval _ = a.data + BitVec.ofInt 64 0 from rfl, p0] at this
      · have := word (o := 2064) (v := .var 31) (by decide +kernel)
        rwa [show (Sym.var 31).eval _ = BitVec.ofNat 64 a.levels.length from rfl, nat64 (by omega)] at this
      · have := word (o := 2072) (v := .ptr 3 0) (by decide +kernel)
        rwa [show (Sym.ptr 3 0).eval _ = a.config + BitVec.ofInt 64 0 from rfl, p0] at this
      · have := word (o := 2080) (v := .ptr 5 0) (by decide +kernel)
        rwa [show (Sym.ptr 5 0).eval _ = a.configBufs.folds + BitVec.ofInt 64 0 from rfl, p0] at this
      · have := word (o := 2648) (v := .ptr 4 0) (by decide +kernel)
        rwa [show (Sym.ptr 4 0).eval _ = a.configBufs.rates + BitVec.ofInt 64 0 from rfl, p0] at this
    · have e1 : slot m0 recFrame 7824 = off (rspOf m0) 8 := by
        unfold slot off
        simp only [recFrame]
        bv_omega
      show WordAt st'.data.dmem (slot m0 recFrame 7824) 8 a.ps.toNat
      rw [e1]
      refine ProverAsm.Runtime.LocalJob.wordAt_congr (stack_word hE) fun i hi ↦ hsame _ fun hx ↦ ?_
      have h7 := H.stk.mp hx
      have h8 := hAr.wrap
      rw [show off (rspOf m0) 8 + BitVec.ofNat 64 i = rspOf m0 + BitVec.ofNat 64 (8 + i) by rw [off, BitVec.add_assoc, ← BitVec.ofNat_add], toNat_add_ofNat _ _ (by omega)] at h7
      omega
    · show BinOp.apply .shr .W64 (BitVec.ofNat 64 a.stack.length) (BinOp.apply .sub .W64 (BitVec.ofNat 64 a.μ) (BitVec.ofNat 64 6)) = _
      rw [n1, hN.len, n5]
    · show BinOp.apply .add .W64 (BinOp.apply .shr .W64 (BitVec.ofNat 64 a.stack.length) (BinOp.apply .sub .W64 (BitVec.ofNat 64 a.μ) (BitVec.ofNat 64 6))) (BitVec.ofNat 64 18446744073709551615) = _
      rw [n1, hN.len, n5, lanes_pred _ hl2 hl1]
    · show BinOp.apply .and .W32 (BinOp.apply .add .W32 (BinOp.apply .sub .W64 (BitVec.ofNat 64 a.μ) (BitVec.ofNat 64 6)) (UnOp.apply (.bytes 0 4) .W64 (BitVec.ofNat 64 a.ρ))) (BitVec.ofNat 64 63) = _
      rw [n1, n3]

end

#guard_axioms enter_checks

end

end ProverAsm.Whir.Rec.Zero
