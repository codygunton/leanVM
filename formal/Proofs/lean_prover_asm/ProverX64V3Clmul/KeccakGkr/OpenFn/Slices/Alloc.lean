module

public import ProverX64V3Clmul.KeccakGkr.OpenFn.Slices.TabHigh
public import ProverX64V3Clmul.KeccakGkr.OpenFn.Slices.SlotNone
import ProverAsm.Heavy

/-!
# `open`, the slices: from the tables to the dispatch's head (x86-64)

Directives `1968` to `2099`: the closures' captures go to the frame, `TOPOLOGY` is read, the workers' slots are allocated and emptied, and the job's view is written.

- `SliceHead`: the state at the dispatch's head;
- `slices_head`: from the two tables to the head, or to a refused allocation.
-/

namespace ProverX64V3Clmul.KeccakGkr.OpenFn

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime hiding Disp eq_add_of_inRange line_pos
open ProverAsm.Statement.TranscriptTier (Region VecHdr InRegions)
open ProverX64V3Clmul.DispKit hiding eq_add_of_inRange inRange_of_lt
open ProverX64V3Clmul.KeccakGkr.Prove (eq_add_of_inRange inRange_of_lt)
open ProverX64V3Clmul.KeccakGkr.OpenOpen (code jumpTargets)
open ProverX64V3Clmul.KeccakGkr.ProveLayer.Round (shl7 mod4_apply decNat nat64 eax0)
open LeanVM.Parameters LeanVM.Protocol.Compile
open ProverAsm.Contract.Prove.Cut (RefusedExit)
open ProverAsm.Model.KeccakGkr.Stage (StepState)

set_option Elab.async false

@[expose] public section

/-! ## The state -/

/-- **At the dispatch of the slices** (directive 2099). Each of the `T` slots at `sl` is empty; the frame has the job's view and the closures' captures. -/
structure SliceHead [Kraken.Labels] (c : OCall) (lines : Nat → BitVec 64 × Nat) (inP ptP : BitVec 64) (Q : TabPtrs) (x : StepState) (sp : Sponge) (pf : List UInt8) (pv : VecHdr) (σc : RtState) (sl : BitVec 64) (m : MachineData) : Prop where
  body : Body c lines ((sl, 128 * c.X.T) :: tabsBl c inP ptP Q) sp pf pv σc m
  r12 : reg m .r12 = c.X.it
  r13 : reg m .r13 = 6#64
  rbx : reg m .rbx = BitVec.ofNat 64 (128 * c.X.T)
  r15 : reg m .r15 = BitVec.ofNat 64 c.X.T
  kept : StepsKept c inP ptP x m
  tabs : TabsKept c Q x.rs m
  it : FW c m 48 c.X.it.toNat
  steps : FW c m 544 c.n
  own : FW c m 8 sl.toNat ∧ FW c m 112 c.X.T
  view : FW c m 88 sl.toNat ∧ FW c m 96 1 ∧ FW c m 104 c.X.T
  env : FW c m 624 (c.of 88).toNat ∧ FW c m 632 (c.of 328).toNat
  clo : FW c m 336 (c.of 704).toNat ∧ FW c m 344 (c.of 616).toNat
  caps : FW c m 704 (c.of 816).toNat ∧ FW c m 816 (c.of 808).toNat ∧ FW c m 616 (c.of 256).toNat
  task : FW c m 256 (c.of 808).toNat ∧ FW c m 264 c.colP.toNat ∧ FW c m 272 c.col.size ∧ FW c m 280 (c.of 800).toNat ∧ FW c m 288 (c.of 176).toNat ∧ FW c m 296 (c.of 400).toNat
  none : ∀ w < c.X.T, WordAt m.dmem (sl + BitVec.ofNat 64 (128 * w)) 8 (2 ^ 64 - 1)

/-! ## The walks' ends -/

def shA : SState := withB [frAl] (withV [] (vS [20, 8] [1, 2] [(.rsp, .ptr 0 16)] [⟨2, 0, 8, .label "posix_memalign"⟩, fwV 480 0, fwV 128 1] [(topologyLabel, 1)] [(.label "posix_memalign@GOTPCREL", 2, 0)]))
/-- Too many bytes, or too many threads. -/
abbrev shOv : SBool := ovC (ovB (.ptr 0 416) byS (.load 0 368 8)) (ovB (.lit 144115188075855871) thS (.lit 144115188075855871))
/-- What the stretch before the call writes of the frame. -/
abbrev shAr : List (Nat × Nat) := [(104, 112), (272, 320), (344, 368), (632, 640), (720, 728), (832, 840)]
def toShD (i : Nat) (b : SBool) (v : Bool) : To where
  stop := .at i
  conds := [(b, v)]
  fr := shAr
/-- At the call. -/
def toShA : To where
  stop := .call "posix_memalign" 2025
  rsp := 8
  regs := [(.rdi, .ptr 0 104), (.rsi, .lit 128), (.rdx, byS), (.rbx, byS), (.r12, .lit 128), (.r13, .reg .r13), (.r14, .load 1 8 8), (.r15, thS), (.rbp, .load 1 0 8)]
  words := [(0, 272, .ptr 0 824), (0, 280, .var 0), (0, 288, .var 1), (0, 296, .ptr 0 816), (0, 304, .ptr 0 192), (0, 312, .ptr 0 416), (0, 832, .ptr 0 824), (0, 720, .ptr 0 832), (0, 632, .reg .r15), (0, 352, .ptr 0 720), (0, 360, .ptr 0 632)]
  fr := shAr

def shB : SState := withB [] (withV [] (vS [] [] [(.rsp, .ptr 0 16)] []))
abbrev shSm : SBool := .not (.cmp .ult .W64 (.bin .sub .W64 (.bin .add .W64 (.reg .r14) (.reg .rbp)) (.lit 1)) (.lit 3))
abbrev sh3 : Sym := .bin .and .W32 (.un .trunc .W32 (.reg .r15)) (.lit 3)
abbrev shZ : SBool := .cmp .eq .W64 (.bin .and .W64 (.reg .r15) (.reg .r15)) (.lit 0)
def toShE (cs : List (SBool × Bool)) : To where
  stop := .call hErrL 2014
  rsp := 8
  regs := [(.rdi, .reg .r12)]
  fr := [(0, 840)]
  conds := cs
def toShN : To where
  stop := .at 2086
  conds := [(shZ, true)]
  fr := [(0, 840)]
def toSh4 (i : Nat) (b : Bool) (l : List (Reg64 × Sym)) : To where
  stop := .at i
  regs := l ++ [(.rax, sh3), (.rcx, .lit 0), (.r12, .load 0 64 8)] ++ same [.rbx, .r13, .r15]
  words := [(0, 24, .load 0 104 8), (0, 128, .reg .r15)]
  fr := [(24, 32), (128, 136)]
  conds := [(shSm, b), (rfC, false)]

def shC : SState := withB [frAl] (withV [] (vS [] [] [(.rsp, .ptr 0 16)] [fwV 24 0, fwV 128 1]))
/-- At the head. -/
def toShC : To where
  stop := .at 2099
  regs := same [.rbx, .r12, .r13, .r15]
  words := [(0, 104, .var 0), (0, 112, .lit 1), (0, 120, .reg .r15), (0, 640, .ptr 0 104), (0, 648, .ptr 0 344)]
  fr := [(104, 128), (160, 184), (640, 656)]

/-- What the stretch writes of the frame. -/
abbrev shR : List (Nat × Nat) := [(0, 16), (24, 32), (104, 136), (160, 184), (272, 320), (344, 368), (632, 656), (720, 728), (832, 840)]

end

public section

theorem okshA : walkOk [3570, 2009, 2035] 1968 shA [] [toShD 3570 tpC true, toShD 2009 shOv false, toShD 2035 nsC true, toShA] = true := by decide +kernel
theorem okshB : walkOk [2065, 2076, 2086] 2025 shB [] [toShE [(rfC, true)], toShE [(nlC 104, true)], toShN, toSh4 2065 true [(.rdx, .bin .add .W64 (.load 0 104 8) (.lit 384)), (.rsi, .bin .and .W64 (.lit 144115188075855868) (.reg .r15))], toSh4 2076 false []] = true := by decide +kernel
theorem okshC : walkOk [2099] 2086 shC [] [toShC] = true := by decide +kernel
theorem call2024 : (2024, some "posix_memalign@GOTPCREL") ∈ callsIn openCode 0 openCode.length := by decide +kernel

section
variable [Host] {k S : Nat} {c : OCall} {lines : Nat → BitVec 64 × Nat} {sp : Sponge} {pf : List UInt8} {pv : VecHdr} {σ : RtState} {s st : MachineState} {A : MachineState → Prop} {inP ptP : BitVec 64} {Q : TabPtrs}

omit [Host] in
theorem sh_some [Kraken.Labels] {m : MachineData} {n : Nat} {vs : Nat → BitVec 64} {ret : BitVec 64} (h : reg m .r15 = BitVec.ofNat 64 n) (h1 : 1 ≤ n) (h2 : n < 2 ^ 64) : shZ.eval (VEnv m c.dc [] [] vs ret) ≠ true := by
  show ¬decide (reg m .r15 &&& reg m .r15 = BitVec.ofNat 64 0) = true
  rw [BitVec.and_self, h, decNat h2 (by decide), decide_eq_true_eq]
  omega

/-- **The captures are written and the slots asked for**: to the return of `posix_memalign` with a block, or to a refused allocation. -/
theorem slices_memalign (L : Lib c S) (hp : Placed openCode k) (he : OEntry c) (hT : 128 * c.X.T < 2 ^ 63) (h0 : Reaches s st) (H : AtL k c lines (tabsBl c inP ptP Q) sp pf pv σ 1968 st) (r13 : reg st.data .r13 = 6#64)
    (r15 : reg st.data .r15 = c.l + BitVec.ofNat 64 272) (w1 : FW c st.data 464 c.colP.toNat) (w2 : FW c st.data 112 c.col.size) (w3 : FW c st.data 352 (2 ^ 63 - 128))
    (cont : ∀ st' σ' sl pe ef, AtL k c lines ((sl, 128 * c.X.T) :: tabsBl c inP ptP Q) sp pf pv σ' 2025 st' → pe + ef = c.X.T → (reg st'.data .rax).setWidth 32 = 0 → sl ≠ 0 → sl.toNat % 128 = 0 → FW c st'.data 88 sl.toNat →
      reg st'.data .rbx = BitVec.ofNat 64 (128 * c.X.T) → reg st'.data .r13 = 6#64 → reg st'.data .r14 = BitVec.ofNat 64 ef → reg st'.data .r15 = BitVec.ofNat 64 c.X.T → reg st'.data .rbp = BitVec.ofNat 64 pe →
      (FW c st'.data 336 (c.of 704).toNat ∧ FW c st'.data 344 (c.of 616).toNat) → (FW c st'.data 704 (c.of 816).toNat ∧ FW c st'.data 816 (c.of 808).toNat ∧ FW c st'.data 616 (c.of 256).toNat) →
      (FW c st'.data 256 (c.of 808).toNat ∧ FW c st'.data 264 c.colP.toNat ∧ FW c st'.data 272 c.col.size ∧ FW c st'.data 280 (c.of 800).toNat ∧ FW c st'.data 288 (c.of 176).toNat ∧ FW c st'.data 296 (c.of 400).toNat) →
      Stay c (tabsBl c inP ptP Q) ((0, 16) :: shAr) st.data.dmem st'.data.dmem → Reaches s st' → Eventually (step1 Host.exe) (OutL k s A) st') : Eventually (step1 Host.exe) (OutL k s A) st := by
  obtain ⟨pe, ef, t1, t2, t3, hsum, hT1⟩ := H.run.disp.pub.topo
  have hsum : c.X.T = pe + ef := hsum
  have hT1 : 1 ≤ c.X.T := hT1
  have hcs : c.col.size < 2 ^ 64 := by
    have h := he.colAt.2.2.1
    rw [Array.length_toList] at h
    have h2 : 0 < c.col.size := by rw [he.facts.column]; exact Nat.mul_pos (by decide) (Nat.two_pow_pos _)
    omega
  obtain ⟨g1, g2⟩ := H.got he (f := "posix_memalign") (by decide)
  set env := VEnv st.data c.dc [(addrOf topologyLabel, 20), (gotAddr "posix_memalign", 8)] [1, 2] (vals [c.colP, BitVec.ofNat 64 c.col.size]) (Host.addrOf (k + 2025)).toBitVec with henv
  have hb1 : env.base 1 = addrOf topologyLabel := Env.base_eq (n := 20) rfl
  have l0 : (Sym.load 1 0 8).eval env = BitVec.ofNat 64 pe := ProverX64V3Clmul.Trace.eval_load (r := 1) (off := 0) (by rw [hb1, show addrOf topologyLabel + BitVec.ofNat 64 0 = addrOf topologyLabel from BitVec.add_zero _]; exact t1)
  have l1 : (Sym.load 1 8 8).eval env = BitVec.ofNat 64 ef := ProverX64V3Clmul.Trace.eval_load (r := 1) (off := 8) (by rw [hb1]; exact t2)
  have l2 : (Sym.load 1 16 4).eval env = BitVec.ofNat 64 0 := ProverX64V3Clmul.Trace.eval_load (r := 1) (off := 16) (by rw [hb1]; exact t3)
  have lT : thS.eval env = BitVec.ofNat 64 c.X.T := by
    show (Sym.load 1 8 8).eval env + (Sym.load 1 0 8).eval env = _
    rw [l0, l1, ← BitVec.ofNat_add, hsum, Nat.add_comm]
  have lB : byS.eval env = BitVec.ofNat 64 (128 * c.X.T) := by
    show BinOp.apply .shl .W64 (thS.eval env) (BitVec.ofNat 64 7) = _
    rw [lT, shl7]; exact congrArg _ (by omega)
  have lL : (Sym.load 0 368 8).eval env = BitVec.ofNat 64 (2 ^ 63 - 128) := ev_loadV w3.at
  refine H.goB hp he [(addrOf topologyLabel, 20), (gotAddr "posix_memalign", 8)] [1, 2] (vals [c.colP, BitVec.ofNat 64 c.col.size]) (Host.addrOf (k + 2025)).toBitVec (known := []) (dead := []) (walkOk.ex okshA) ⟨rfl, rfl, trivial⟩ ⟨H.run.topoReg he H.rsp H.df, g1, trivial⟩ (ap_ro (by simp; omega)) trivial
    ⟨by exact g2, w1.at, w2.atv hcs, trivial⟩ ⟨hb1, trivial⟩ ⟨got_al (r := 2) (n := 8) "posix_memalign" rfl rfl, trivial⟩ ⟨frAl_ok he, trivial⟩ trivial ⟨trivial, trivial, trivial, rfl, trivial⟩ ⟨ours0 rfl, ours0 rfl, ours0 rfl, ours0 rfl, trivial⟩
    ⟨fun s1 W _ ↦ ?_, fun s1 W _ ↦ ?_, fun s1 W _ ↦ ?_, fun s1 W _ ↦ ?_, trivial⟩
  · have hc : (!CmpOp.apply .eq .W32 (BinOp.apply .and .W32 ((Sym.load 1 16 4).eval env) ((Sym.load 1 16 4).eval env)) (BitVec.ofNat 64 0)) = true := W.conds (tpC, true) (by simp [toShD])
    rw [l2] at hc
    exact absurd hc (by decide)
  · have hc : shOv.eval env = false := W.conds (shOv, false) (by simp [toShD])
    have e : shOv.eval env = true := ovC_none
      (ovB_low (by rw [lB, lL, nat64 (by omega), nat64 (by omega)]; omega)) (ovB_low (by rw [lT, ev_lit, nat64 (by omega), nat64 (by omega)]; omega))
    rw [e] at hc
    cases hc
  · have hc : decide (byS.eval env &&& byS.eval env = BitVec.ofNat 64 0) = true := W.conds (nsC, true) (by simp [toShD])
    rw [lB, BitVec.and_self, decNat (by omega) (by decide), decide_eq_true_eq] at hc
    omega
  have A1 := W.call he H (ours0 rfl) (l := "posix_memalign") (j := 2025) rfl rfl
  have Y1 : Stay c (tabsBl c inP ptP Q) ((0, 16) :: shAr) st.data.dmem s1.data.dmem := stay_of he H.run W.lst (fun _ h ↦ h) (fun _ h ↦ h) fun _ _ _ _ ↦ ⟨id, heap0 rfl⟩
  have r12 : reg s1.data .r12 = 128#64 := W.regs (.r12, .lit 128) (by simp [toShA])
  have f1 : ∀ {o : Nat} (v : Sym) {y : BitVec 64}, (0, o + 16, v) ∈ toShA.words → v.eval env = y → FW c s1.data o y.toNat := fun _ _ hm hy ↦ fw_of (W.fw hm hy)
  have p1 : ∀ {o : Nat} (o' : Nat), (0, o + 16, Sym.ptr 0 (.ofNat (o' + 16))) ∈ toShA.words → FW c s1.data o (c.of o').toNat := fun o' hm ↦ f1 _ hm ((ev_ptrV (o' + 16)).trans (of_eq c o').symm)
  have c1 : FW c s1.data 272 c.col.size := by have := f1 (o := 272) (.var 1) (y := BitVec.ofNat 64 c.col.size) (by simp [toShA]) rfl; rwa [nat_to hcs] at this
  refine A1.memalign L he (h0.trans W.reach) (o := 104) ((W.regs (.rdi, .ptr 0 104) (by simp [toShA])).trans (ev_ptrV 104)) (by decide) (by decide) (W.regs (.rsi, .lit 128) (by simp [toShA])) (n := 128 * c.X.T)
    (by rw [(W.regs (.rdx, byS) (by simp [toShA])).trans lB, nat64 (by omega)]) (by omega) call2024 (fun s2 σ2 A2 hax h2 ↦ ?_) fun s2 σ2 q A2 hax hne hal hq h2 Y2 r2 ↦ ?_
  · -- A refusal.
    have r15' : reg s2.data .r15 = BitVec.ofNat 64 c.X.T := (h2 .r15 rfl).trans ((W.regs (.r15, thS) (by simp [toShA])).trans lT)
    refine A2.goB hp he [] [] (fun _ ↦ 0) (Host.addrOf (k + 2014)).toBitVec (known := []) (dead := []) (walkOk.ex okshB) trivial trivial ap_nil trivial trivial trivial trivial trivial trivial ⟨rfl, rfl, trivial, trivial, trivial, trivial⟩ ⟨ours0 rfl, ours0 rfl, ours0 rfl, ours0 rfl, ours0 rfl, trivial⟩
      ⟨fun s3 W3 _ ↦ .done _ ⟨.inl ⟨W3.stop.1, ?_⟩, W3.reach⟩, fun s3 W3 _ ↦ .done _ ⟨.inl ⟨W3.stop.1, ?_⟩, W3.reach⟩, fun s3 W3 _ ↦ absurd (W3.conds (shZ, true) (by simp [toShN])) (sh_some r15' hT1 (by omega)), fun s3 W3 _ ↦ absurd (W3.conds (rfC, false) (by simp [toSh4])) ?_,
        fun s3 W3 _ ↦ absurd (W3.conds (rfC, false) (by simp [toSh4])) ?_, trivial⟩
    · rw [(W3.regs (.rdi, .reg .r12) (by simp [toShE])).trans ((h2 .r12 rfl).trans r12)]; decide
    · rw [(W3.regs (.rdi, .reg .r12) (by simp [toShE])).trans ((h2 .r12 rfl).trans r12)]; decide
    all_goals
      show ¬(!CmpOp.apply .eq .W32 (BinOp.apply .and .W32 (reg s2.data .rax) (reg s2.data .rax)) (BitVec.ofNat 64 0)) = false
      rw [eax0, decide_eq_false hax]; decide
  have tt : ∀ {o v : Nat}, okF [(0, 16), (104, 112)] o 8 = true → FW c s1.data o v → FW c s2.data o v := fun h hw ↦ Y2.fw h hw
  have rg : ∀ (r : Reg64) (v : Sym) {y : BitVec 64}, (r, v) ∈ toShA.regs → calleeSaved r = true → v.eval env = y → reg s2.data r = y := fun r v y hm hcs' hy ↦ (h2 r hcs').trans ((W.regs (r, v) hm).trans hy)
  exact cont s2 σ2 q pe ef A2 hsum.symm hax hne hal (fw_of hq) (rg .rbx byS (by simp [toShA]) rfl lB) (rg .r13 (.reg .r13) (by simp [toShA]) rfl r13) (rg .r14 _ (by simp [toShA]) rfl l1) (rg .r15 thS (by simp [toShA]) rfl lT) (rg .rbp _ (by simp [toShA]) rfl l0)
    ⟨tt rfl (p1 704 (by simp [toShA])), tt rfl (p1 616 (by simp [toShA]))⟩ ⟨tt rfl (p1 816 (by simp [toShA])), tt rfl (p1 808 (by simp [toShA])), tt rfl (f1 (.reg .r15) (by simp [toShA]) (r15.trans (of_eq c 256).symm))⟩
    ⟨tt rfl (p1 808 (by simp [toShA])), tt rfl (f1 (.var 0) (by simp [toShA]) rfl), tt rfl c1, tt rfl (p1 800 (by simp [toShA])), tt rfl (p1 176 (by simp [toShA])), tt rfl (p1 400 (by simp [toShA]))⟩
    (Y1.trans (Y2.fit (fun _ h ↦ h) (by decide))) r2

end

end

end ProverX64V3Clmul.KeccakGkr.OpenFn

#guard_axioms ProverX64V3Clmul.KeccakGkr.OpenFn.slices_memalign
