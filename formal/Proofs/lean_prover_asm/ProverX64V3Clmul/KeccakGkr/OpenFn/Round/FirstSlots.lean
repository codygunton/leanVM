module

public import ProverX64V3Clmul.KeccakGkr.OpenFn.Round.FirstHead
public meta import ProverX64V3Clmul.KeccakGkr.OpenFn.Round.FirstHead
public meta import ProverX64V3Clmul.KeccakGkr.OpenFn.Round.SlotAlloc
public meta import ProverX64V3Clmul.KeccakGkr.OpenFn.Round.LastRow
import ProverAsm.Heavy

/-!
# The workers' slots of the first rows' dispatch (x86-64)

- `FirstHead`: the state at the head of the dispatch that makes the first rows (directive `965`);
- `FirstMid.toHead`: from the rows' buffer (`821`) to that head, or to a refused allocation.
-/

namespace ProverX64V3Clmul.KeccakGkr.OpenFn

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime hiding Disp eq_add_of_inRange line_pos
open ProverAsm.Statement.TranscriptTier (Region VecHdr InRegions)
open ProverAsm.Statement.Bus (EsAt)
open ProverX64V3Clmul.DispKit hiding eq_add_of_inRange inRange_of_lt
open ProverAsm.Contract.Prove.Cut (RefusedExit)
open ProverX64V3Clmul.KeccakGkr.Prove (drive eq_add_of_inRange inRange_of_lt)
open ProverX64V3Clmul.KeccakGkr.OpenOpen (code jumpTargets)
open ProverX64V3Clmul.KeccakGkr.ProveLayer.Round (ranOk_get shl7 mod4_apply decNat nat64 eax0)
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Prover

set_option Elab.async false

@[expose] public section

/-- The words that the slots' allocation leaves; `pe` of the `T` threads are fast. -/
def slotW (c : OCall) (sl : BitVec 64) (pe : Nat) : List (Nat × Nat) :=
  [(392, 4096), (648, 4096), (352, 9223372036854775680), (64, c.X.T), (80, pe), (120, c.X.T), (176, sl.toNat), (184, 1), (192, c.X.T), (440, (c.of 176).toNat), (448, (c.of 496).toNat)]

/-- **At the dispatch that makes the first rows** (directive 965). Each of the `T` slots at `sl` is empty. -/
structure FirstHead [Kraken.Labels] (c : OCall) (lines : Nat → BitVec 64 × Nat) (P : StepPtrs) (gamma : E) (sp : Sponge) (pf : List UInt8) (pv : VecHdr) (σc : RtState) (sl : BitVec 64) (pe ef : Nat) (m : MachineData) : Prop where
  body : Body c lines ((sl, 128 * c.X.T) :: P.blocks c c.n) sp pf pv σc m
  rbx : reg m .rbx = sl
  rbp : reg m .rbp = BitVec.ofNat 64 c.nv
  r12 : reg m .r12 = BitVec.ofNat 64 c.X.T
  r13 : reg m .r13 = BitVec.ofNat 64 ef
  r15 : reg m .r15 = c.X.it
  sum : pe + ef = c.X.T
  al : sl.toNat % 128 = 0
  words : FWL c m (midW c P ++ slotW c sl pe)
  gammaAt : EsAt m.dmem (c.of 736) [gamma]
  nz : P.rwP ≠ 0
  inputs : EsAt m.dmem P.inP c.inputsT.toList
  sumsAt : EsAt m.dmem P.suP c.inSums.toList
  packAt : EsF m.dmem P.pkP (2 ^ c.P) fun i ↦ c.pack.getD i 0
  zero : ∀ w < c.X.T, WordAt m.dmem (sl + BitVec.ofNat 64 (128 * w)) 8 0
  held : HeldAs c c.mv.taken m
  drive : drive Script.sampleE c.sp c.pf = some (gamma, sp, pf)

/-! ## The walks' ends -/

abbrev thF : Sym := .bin .add .W64 (.load 1 0 8) (.load 1 8 8)
abbrev byF : Sym := .bin .shl .W64 thF (.lit 7)
abbrev nsF : SBool := .cmp .eq .W64 (.bin .and .W64 byF byF) (.lit 0)
abbrev ovF : SBool := ovC (ovB (.lit 9223372036854775680) byF (.lit 9223372036854775680)) (ovB (.lit 144115188075855871) thF (.lit 144115188075855871))
def toFaR : To where
  stop := .call "posix_memalign" 889
  rsp := 8
  regs := [(.rdi, .ptr 0 192), (.rsi, .lit 128), (.rdx, byF), (.r12, .lit 128), (.r13, .load 1 8 8), (.rbp, .reg .rbp)]
  words := [(0, 408, .reg .r15), (0, 664, .reg .r12), (0, 368, .lit 9223372036854775680), (0, 80, thF), (0, 96, .load 1 0 8)]
  fr := [(80, 88), (96, 104), (192, 200), (368, 376), (408, 416), (664, 672)]
abbrev tdF : SBool := .cmp .eq .W64 (.bin .and .W64 (.load 0 80 8) (.load 0 80 8)) (.lit 0)
abbrev smF : SBool := .not (.cmp .ult .W64 (.bin .sub .W64 (.bin .add .W64 (.load 0 96 8) (.reg .r13)) (.lit 1)) (.lit 3))
abbrev r3F : Sym := .bin .and .W32 (.un .trunc .W32 (.load 0 80 8)) (.lit 3)
/-- No thread. -/
def toFz : To where
  stop := .at 957
  conds := [(tdF, true), (rfC, false)]
  fr := [(0, 840)]
def toF4 (i : Nat) (b : Bool) (l : List (Reg64 × Sym)) : To where
  stop := .at i
  regs := l ++ [(.rax, r3F), (.rbx, .load 0 192 8), (.rcx, .lit 0), (.r12, .load 0 80 8), (.r15, .load 0 64 8)] ++ same [.rbp, .r13]
  words := [(0, 136, .load 0 80 8)]
  fr := [(136, 144)]
  conds := [(smF, b), (rfC, false)]
def toFc : To where
  stop := .at 965
  regs := same [.rbx, .rbp, .r12, .r13, .r15]
  words := [(0, 464, .ptr 0 512), (0, 456, .ptr 0 192), (0, 208, .reg .r12), (0, 200, .lit 1), (0, 192, .reg .rbx)]
  fr := [(192, 216), (456, 472)]

end

public section

theorem faRun : ∃ lv, run code jumpTargets [896, 843, 3443] 821 (vS [20, 8] [1, 2] [(.rsp, .ptr 0 16)] [⟨2, 0, 8, .label "posix_memalign"⟩] [(topologyLabel, 1)] [(.label "posix_memalign@GOTPCREL", 2, 0)]) = some lv ∧
    lv.all (fun lf ↦ deadLf [] lf || [toHdR 3443 tpC true, toHdR 843 ovF false, toHdR 896 nsF true, toFaR].any (·.ok lf)) = true := ranOk_get (by heavy_decide)
theorem fbRun : ∃ lv, run code jumpTargets [935, 946, 957] 889 (vS [] [] [(.rsp, .ptr 0 16)] [] [] []) = some lv ∧
    lv.all (fun lf ↦ deadLf [] lf || [toTe 848 .r12 [(rfC, true)], toTe 848 .r12 [(nlC 192, true)], toFz, toF4 935 true [(.rsi, .bin .add .W64 (.load 0 192 8) (.lit 384)), (.rdx, .bin .and .W64 (.load 0 80 8) (.lit 144115188075855868))], toF4 946 false []].any (·.ok lf)) = true :=
  ranOk_get (by heavy_decide)
theorem fcRun : ∃ lv, run code jumpTargets [965] 957 (withB [frAl] (withV [] (vS [] [] [(.rsp, .ptr 0 16)] [] [] []))) = some lv ∧ lv.all (fun lf ↦ deadLf [] lf || [toFc].any (·.ok lf)) = true := ranOk_get (by heavy_decide)
theorem first_slots_site : (888, some "posix_memalign@GOTPCREL") ∈ callsIn openCode 0 openCode.length := by decide +kernel

theorem inputsT_cnt (c : OCall) : c.inputsT.toList.length = 4096 := by
  rw [Array.length_toList]
  exact (ProverAsm.Model.KeccakGkr.size_slotWeights ..).trans (by rw [show c.shape.slotLog = 6 from ProverAsm.Model.KeccakGkr.slotLog_shapeOf c.P]; norm_num)
theorem inSums_len (c : OCall) : c.inSums.toList.length = c.n := by
  rw [Array.length_toList]
  exact (ProverAsm.Model.KeccakGkr.size_stepSums ..).trans (by simp [OCall.shape, ProverAsm.Model.KeccakGkr.Shape.n])

section
variable [Host] {k S : Nat} {c : OCall} {lines : Nat → BitVec 64 × Nat} {sp : Sponge} {pf : List UInt8} {pv : VecHdr} {σ : RtState} {s st : MachineState} {A : MachineState → Prop} {P : StepPtrs} {gamma : E}

/-- **From the rows' buffer to the dispatch's head.** -/
theorem FirstMid.toHead (L : Lib c S) (hp : Placed openCode k) (he : OEntry c) (hT : 128 * c.X.T < 2 ^ 63) (M : FirstMid c lines P gamma sp pf pv σ st.data) (hpc : st.pc = Host.addrOf (k + 821)) (h0 : Reaches s st)
    (cont : ∀ st' σ' sl pe ef, FirstHead c lines P gamma sp pf pv σ' sl pe ef st'.data → st'.pc = Host.addrOf (k + 965) → Reaches s st' → Eventually (step1 Host.exe) (OutL k s A) st') : Eventually (step1 Host.exe) (OutL k s A) st := by
  have H := M.body.atL hpc
  obtain ⟨pe, ef, w1, w2, w3, hsum, hT1⟩ := H.run.disp.pub.topo
  have hsum : c.X.T = pe + ef := hsum
  have hT1 : 1 ≤ c.X.T := hT1
  obtain ⟨g1, g2⟩ := H.got he (f := "posix_memalign") (by decide)
  set env := VEnv st.data c.dc [(addrOf topologyLabel, 20), (gotAddr "posix_memalign", 8)] [1, 2] (fun _ ↦ 0) (Host.addrOf (k + 889)).toBitVec with henv
  have hb1 : env.base 1 = addrOf topologyLabel := Env.base_eq (n := 20) rfl
  have l0 : (Sym.load 1 0 8).eval env = BitVec.ofNat 64 pe := ProverX64V3Clmul.Trace.eval_load (r := 1) (off := 0) (by rw [hb1, show addrOf topologyLabel + BitVec.ofNat 64 0 = addrOf topologyLabel from BitVec.add_zero _]; exact w1)
  have l1 : (Sym.load 1 8 8).eval env = BitVec.ofNat 64 ef := ProverX64V3Clmul.Trace.eval_load (r := 1) (off := 8) (by rw [hb1]; exact w2)
  have l2 : (Sym.load 1 16 4).eval env = BitVec.ofNat 64 0 := ProverX64V3Clmul.Trace.eval_load (r := 1) (off := 16) (by rw [hb1]; exact w3)
  have lT : thF.eval env = BitVec.ofNat 64 c.X.T := by
    show (Sym.load 1 0 8).eval env + (Sym.load 1 8 8).eval env = _
    rw [l0, l1, ← BitVec.ofNat_add, hsum]
  have lB : byF.eval env = BitVec.ofNat 64 (128 * c.X.T) := by
    show BinOp.apply .shl .W64 (thF.eval env) (BitVec.ofNat 64 7) = _
    rw [lT, shl7]; exact congrArg _ (by omega)
  refine H.go hp he [(addrOf topologyLabel, 20), (gotAddr "posix_memalign", 8)] [1, 2] (fun _ ↦ 0) (Host.addrOf (k + 889)).toBitVec (dead := []) faRun ⟨rfl, rfl, trivial⟩ ⟨H.run.topoReg he H.rsp H.df, g1, trivial⟩ (ap_ro (by simp; omega)) trivial
    ⟨by exact g2, trivial⟩ ⟨hb1, trivial⟩ ⟨got_al (r := 2) (n := 8) "posix_memalign" rfl rfl, trivial⟩ trivial ⟨trivial, trivial, trivial, rfl, trivial⟩ ⟨ours0 rfl, ours0 rfl, ours0 rfl, ours0 rfl, trivial⟩
    ⟨fun s1 W _ ↦ ?_, fun s1 W _ ↦ ?_, fun s1 W _ ↦ ?_, fun s1 W _ ↦ ?_, trivial⟩
  · have hc : (!CmpOp.apply .eq .W32 (BinOp.apply .and .W32 ((Sym.load 1 16 4).eval env) ((Sym.load 1 16 4).eval env)) (BitVec.ofNat 64 0)) = true := W.conds (tpC, true) (by simp [toHdR])
    rw [l2] at hc
    exact absurd hc (by decide)
  · have hc : ovF.eval env = false := W.conds (ovF, false) (by simp [toHdR])
    have e : ovF.eval env = true := ovC_none
      (ovB_low (by rw [lB, nat64 (by omega), show (Sym.lit 9223372036854775680).eval env = BitVec.ofNat 64 9223372036854775680 from rfl, nat64 (by omega)]; omega))
      (ovB_low (by rw [lT, nat64 (by omega), show (Sym.lit 144115188075855871).eval env = BitVec.ofNat 64 144115188075855871 from rfl, nat64 (by omega)]; omega))
    rw [e] at hc
    cases hc
  · have hc : decide (byF.eval env &&& byF.eval env = BitVec.ofNat 64 0) = true := W.conds (nsF, true) (by simp [toHdR])
    rw [lB, BitVec.and_self, decNat (by omega) (by decide), decide_eq_true_eq] at hc
    omega
  set bl := P.blocks c c.n with hbl
  have A1 := W.call he H (ours0 rfl) rfl rfl
  have Y1 : Stay c bl [(0, 16), (80, 88), (96, 104), (192, 200), (368, 376), (408, 416), (664, 672)] st.data.dmem s1.data.dmem := stay_of he H.run W.lst (fun _ h ↦ h) (fun _ h ↦ h) fun _ _ _ _ ↦ ⟨id, heap0 rfl⟩
  have b12 : reg s1.data .r12 = 128#64 := W.regs (.r12, .lit 128) (by simp [toFaR])
  have f1 : ∀ {o : Nat} {v : Sym} {y : Nat}, (0, o + 16, v) ∈ toFaR.words → v.eval env = BitVec.ofNat 64 y → y < 2 ^ 64 → FW c s1.data o y := fun {o v y} hm hy hl ↦ by
    have := W.fw hm hy
    rw [FW, of_eq]; rwa [nat64 hl] at this
  have L1 : FWL c s1.data [(392, 4096), (648, 4096), (352, 9223372036854775680), (64, c.X.T), (80, pe)] := .cons (f1 (v := .reg .r15) (by simp [toFaR]) M.r15 (by decide)) (.cons (f1 (v := .reg .r12) (by simp [toFaR]) M.r12 (by decide))
    (.cons (f1 (v := .lit 9223372036854775680) (by simp [toFaR]) rfl (by decide)) (.cons (f1 (v := thF) (by simp [toFaR]) lT (by omega)) (.cons (f1 (v := .load 1 0 8) (by simp [toFaR]) l0 (by omega)) .nil))))
  refine A1.memalign L he (h0.trans W.reach) (o := 192) ((W.regs (.rdi, .ptr 0 192) (by simp [toFaR])).trans (ev_ptrV 192)) (by decide) (by decide) (W.regs (.rsi, .lit 128) (by simp [toFaR])) (n := 128 * c.X.T)
    (by rw [(W.regs (.rdx, byF) (by simp [toFaR])).trans lB, nat64 (by omega)]) (by omega) first_slots_site (fun s2 σ2 A2 hax h2 ↦ ?_) fun s2 σ2 q A2 hax hne hal hq h2 Y2 r2 ↦ ?_
  · -- A refusal.
    refine A2.go hp he [] [] (fun _ ↦ 0) (Host.addrOf (k + 848)).toBitVec (dead := []) fbRun trivial trivial ap_nil trivial trivial trivial trivial trivial ⟨rfl, rfl, trivial, trivial, trivial, trivial⟩ ⟨ours0 rfl, ours0 rfl, ours0 rfl, ours0 rfl, ours0 rfl, trivial⟩
      ⟨fun s3 W3 _ ↦ .done _ ⟨.inl ⟨W3.stop.1, ?_⟩, W3.reach⟩, fun s3 W3 _ ↦ .done _ ⟨.inl ⟨W3.stop.1, ?_⟩, W3.reach⟩, fun s3 W3 _ ↦ absurd (W3.conds (rfC, false) (by simp [toFz])) ?_, fun s3 W3 _ ↦ absurd (W3.conds (rfC, false) (by simp [toF4])) ?_, fun s3 W3 _ ↦ absurd (W3.conds (rfC, false) (by simp [toF4])) ?_, trivial⟩
    · rw [(W3.regs (.rdi, .reg .r12) (by simp [toTe])).trans ((h2 .r12 rfl).trans b12)]; decide
    · rw [(W3.regs (.rdi, .reg .r12) (by simp [toTe])).trans ((h2 .r12 rfl).trans b12)]; decide
    all_goals
      show ¬(!CmpOp.apply .eq .W32 (BinOp.apply .and .W32 (reg s2.data .rax) (reg s2.data .rax)) (BitVec.ofNat 64 0)) = false
      rw [eax0, decide_eq_false hax]; decide
  have A2' : AtL k c lines ((q, 128 * c.X.T) :: bl) sp pf pv σ2 889 s2 := A2
  have L2 := L1.keep Y2 rfl
  have raw : ∀ {m : MachineData} {o v : Nat}, FW c m o v → WordAt m.dmem (c.l + BitVec.ofNat 64 (o + 16)) 8 v := fun h ↦ by rwa [FW, of_eq] at h
  have wT := raw (L2 (64, c.X.T) (by simp))
  have wpe := raw (L2 (80, pe) (by simp))
  have q' : (Sym.load 0 192 8).eval (VEnv s2.data c.dc [] [] (fun _ ↦ 0) (Host.addrOf (k + 848)).toBitVec) = q := (ev_loadV hq).trans (by simp)
  have b13 : reg s2.data .r13 = BitVec.ofNat 64 ef := (h2 .r13 rfl).trans ((W.regs (.r13, .load 1 8 8) (by simp [toFaR])).trans l1)
  have sm : smF.eval (VEnv s2.data c.dc [] [] (fun _ ↦ 0) (Host.addrOf (k + 848)).toBitVec) = !decide (c.X.T - 1 < 3) := by
    show (!CmpOp.apply .ult .W64 (BinOp.apply .sub .W64 ((Sym.load 0 96 8).eval _ + reg s2.data .r13) (BitVec.ofNat 64 1)) (BitVec.ofNat 64 3)) = _
    rw [ev_loadV wpe, b13, ← BitVec.ofNat_add, ← hsum, sub_apply hT1, ProverX64V3Clmul.Trace.ult_apply (by omega) (by omega)]
  have N2 := (M.words.keep Y1 rfl).keep Y2 rfl
  have wit := raw (N2 (48, c.X.it.toNat) (by simp [midW, midW0]))
  -- The slots are emptied.
  have fin : ∀ {u b l s3}, Went k c lines ((q, 128 * c.X.T) :: bl) sp pf pv σ2 (VEnv s2.data c.dc [] [] (fun _ ↦ 0) (Host.addrOf (k + 848)).toBitVec) (toF4 u b l) s2 s3 →
      ((AtL k c lines ((q, 128 * c.X.T) :: bl) sp pf pv σ2 935 s3 ∧ 4 ≤ c.X.T ∧ reg s3.data .rsi = q + BitVec.ofNat 64 384 ∧ reg s3.data .rdx = BitVec.ofNat 64 (4 * (c.X.T / 4))) ∨ AtL k c lines ((q, 128 * c.X.T) :: bl) sp pf pv σ2 946 s3 ∧ c.X.T < 4) →
      Eventually (step1 Host.exe) (OutL k s A) s3 := fun {u b l s3} W3 h3 ↦ by
    have m3 : ∀ x ∈ ([(.rax, r3F), (.rbx, .load 0 192 8), (.rcx, .lit 0), (.r12, .load 0 80 8), (.r15, .load 0 64 8)] ++ same [.rbp, .r13] : List (Reg64 × Sym)), x ∈ (toF4 u b l).regs := fun x hx ↦ by
      show x ∈ l ++ _ ++ _
      rw [List.append_assoc]
      exact List.mem_append_right _ hx
    have bx3 : reg s3.data .rbx = q := (W3.regs _ (m3 (.rbx, .load 0 192 8) (by simp))).trans q'
    have ax3 : reg s3.data .rax = BitVec.ofNat 64 (c.X.T % 4) := (W3.regs _ (m3 (.rax, r3F) (by simp))).trans (by
      show BinOp.apply .and .W32 (UnOp.apply .trunc .W32 ((Sym.load 0 80 8).eval _)) (BitVec.ofNat 64 3) = _
      rw [ev_loadV wT]; exact mod4_apply _)
    have Y3 : Stay c bl [(0, 16), (136, 144)] s2.data.dmem s3.data.dmem := stay_of he A2.run W3.lst (fun _ h ↦ h) (fun _ h ↦ List.mem_cons_of_mem _ h) fun _ _ _ _ ↦ ⟨id, heap0 rfl⟩
    have w6 := W3.fw (o := 136) (v := .load 0 80 8) (by simp [toF4]) (ev_loadV wT)
    rw [nat64 (by omega)] at w6
    have w6 : FW c s3.data 120 c.X.T := by rw [FW, of_eq]; exact w6
    refine withReach (P := fun st' ↦ AtL k c lines ((q, 128 * c.X.T) :: bl) sp pf pv σ2 957 st' ∧ ZI c bl q [.rbx, .rbp, .r12, .r13, .r14, .r15] s3 c.X.T st') (fun R hR ↦ (zCode8.slots hp he hT hT1 bx3 (W3.regs _ (m3 (.rcx, .lit 0) (by simp))) ax3 h3).bind hR) fun s4 ⟨A4, Z⟩ r4 ↦ ?_
    have L4 := ((L2.append (FWL.nil)).keep Y3 rfl).keep Z.stay rfl
    have N4 := (N2.keep Y3 rfl).keep Z.stay rfl
    have bx4 := (Z.regs .rbx (by simp)).trans bx3
    have b124 : reg s4.data .r12 = BitVec.ofNat 64 c.X.T := (Z.regs .r12 (by simp)).trans ((W3.regs _ (m3 (.r12, .load 0 80 8) (by simp))).trans (ev_loadV wT))
    refine A4.goW hp he [] (fun _ ↦ 0) (ro := []) (dead := []) fcRun trivial rfl trivial ap_nil trivial trivial trivial trivial ⟨frAl_ok he, trivial⟩ trivial ⟨ours0 rfl, trivial⟩ ⟨fun s5 A5 W5 ↦ ?_, trivial⟩
    have Y5' : Stay c ((q, 128 * c.X.T) :: bl) [(0, 16), (192, 216), (456, 472)] s4.data.dmem s5.data.dmem := stay_of he A4.run W5.lst (fun _ h ↦ h) (fun _ h ↦ h) fun _ _ _ _ ↦ ⟨id, heap0 rfl⟩
    have Y5 := Y5'.mono (bl' := bl) (fun _ h ↦ List.mem_cons_of_mem _ h) fun _ h ↦ h
    have f5 : ∀ {o : Nat} {v : Sym} {y : BitVec 64}, (0, o + 16, v) ∈ toFc.words → v.eval _ = y → FW c s5.data o y.toNat := fun {o v y} hm hy ↦ by rw [FW, of_eq]; exact W5.fw hm hy
    have L5 : FWL c s5.data (slotW c q pe) := ((L4.keep Y5 rfl).append (.cons (Y5.fw rfl (Z.stay.fw rfl w6)) .nil)).append (.cons (f5 (v := .reg .rbx) (by simp [toFc]) bx4) (.cons (f5 (v := .lit 1) (y := 1#64) (by simp [toFc]) rfl)
      (.cons (by have := f5 (o := 192) (v := .reg .r12) (by simp [toFc]) b124; rwa [nat64 (by omega)] at this) (.cons (f5 (v := .ptr 0 192) (by simp [toFc]) ((ev_ptrV 192).trans (of_eq c 176).symm))
        (.cons (f5 (v := .ptr 0 512) (by simp [toFc]) ((ev_ptrV 512).trans (of_eq c 496).symm)) .nil)))))
    have YY : Stay c bl [(0, 16), (80, 88), (96, 104), (136, 144), (192, 216), (368, 376), (408, 416), (456, 472), (664, 672)] st.data.dmem s5.data.dmem :=
      (Y1.widen (by decide)).trans (((Y2.mono (fun _ h ↦ h) fun _ h ↦ h).widen (by decide)).trans ((Y3.widen (by decide)).trans ((Z.stay.widen (by decide)).trans (Y5.widen (by decide)))))
    have k5 : ∀ r ∈ [Reg64.rbp, .r13], reg s5.data r = reg s2.data r := fun r hr ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact (W5.regs (.rbp, .reg .rbp) (by simp [toFc, same])).trans ((Z.regs _ (by simp)).trans (W3.regs _ (m3 (.rbp, .reg .rbp) (by simp [same]))))
      · exact (W5.regs (.r13, .reg .r13) (by simp [toFc, same])).trans ((Z.regs _ (by simp)).trans (W3.regs _ (m3 (.r13, .reg .r13) (by simp [same]))))
    refine cont s5 σ2 q pe ef ?_ A5.pc (r2.trans (W3.reach.trans (r4.trans W5.reach)))
    exact
      { body := A5.body
        rbx := (W5.regs (.rbx, .reg .rbx) (by simp [toFc, same])).trans bx4
        rbp := (k5 _ (by simp)).trans ((h2 .rbp rfl).trans ((W.regs (.rbp, .reg .rbp) (by simp [toFaR])).trans M.rbp))
        r12 := (W5.regs (.r12, .reg .r12) (by simp [toFc, same])).trans b124
        r13 := (k5 _ (by simp)).trans b13
        r15 := (W5.regs (.r15, .reg .r15) (by simp [toFc, same])).trans ((Z.regs _ (by simp)).trans ((W3.regs _ (m3 (.r15, .load 0 64 8) (by simp))).trans ((ev_loadV wit).trans (by simp))))
        sum := hsum.symm
        al := hal
        words := (N4.keep Y5 rfl).append L5
        gammaAt := YY.es rfl M.gammaAt
        nz := M.nz
        inputs := YY.blk (b := (P.inP, 98304)) (by simp [hbl, StepPtrs.blocks]) (by rw [inputsT_cnt]) M.inputs
        sumsAt := YY.blk (b := (P.suP, 24 * c.n)) (by simp [hbl, StepPtrs.blocks]) (by rw [inSums_len]) M.sumsAt
        packAt := fun i hi ↦ eAt_agree (M.packAt i hi) fun t ht ↦ by
          rw [Prove.add_add_ofNat]
          exact YY.bl (P.pkP, 24 * 2 ^ c.P) (by simp [hbl, StepPtrs.blocks]) _ (inRange_of_lt _ (by omega))
        zero := fun w hw ↦ (Z.zero w hw).of_agree fun u hu ↦ by
          rw [Prove.add_add_ofNat]
          exact Y5'.bl (q, 128 * c.X.T) (List.mem_cons_self ..) _ (inRange_of_lt _ (by omega))
        held := YY.held (fun b hb ↦ by simp [hbl, StepPtrs.blocks, hb]) M.held
        drive := M.drive }
  refine A2.go hp he [] [] (fun _ ↦ 0) (Host.addrOf (k + 848)).toBitVec (dead := []) fbRun trivial trivial ap_nil trivial trivial trivial trivial trivial ⟨rfl, rfl, trivial, trivial, trivial, trivial⟩ ⟨ours0 rfl, ours0 rfl, ours0 rfl, ours0 rfl, ours0 rfl, trivial⟩
    ⟨fun s3 W3 _ ↦ absurd (W3.conds (rfC, true) (by simp [toTe])) ?_, fun s3 W3 _ ↦ absurd (W3.conds (nlC 192, true) (by simp [toTe])) ?_, fun s3 W3 _ ↦ absurd (W3.conds (tdF, true) (by simp [toFz])) ?_,
      fun s3 W3 B3 ↦ fin W3 (.inl ⟨⟨B3, W3.stop⟩, ?_, ?_, ?_⟩), fun s3 W3 B3 ↦ fin W3 (.inr ⟨⟨B3, W3.stop⟩, ?_⟩), trivial⟩
  · show ¬(!CmpOp.apply .eq .W32 (BinOp.apply .and .W32 (reg s2.data .rax) (reg s2.data .rax)) (BitVec.ofNat 64 0)) = true
    rw [eax0, decide_eq_true hax]; decide
  · show ¬decide ((Sym.load 0 192 8).eval _ &&& (Sym.load 0 192 8).eval _ = BitVec.ofNat 64 0) = true
    rw [q', BitVec.and_self, decide_eq_true_eq]; exact hne
  · show ¬decide ((Sym.load 0 80 8).eval _ &&& (Sym.load 0 80 8).eval _ = BitVec.ofNat 64 0) = true
    rw [ev_loadV wT, BitVec.and_self, decNat (by omega) (by decide), decide_eq_true_eq]; omega
  · have := sm.symm.trans (W3.conds (smF, true) (by simp [toF4]))
    simp only [Bool.not_eq_true', decide_eq_false_iff_not] at this
    omega
  · refine (W3.regs (.rsi, .bin .add .W64 (.load 0 192 8) (.lit 384)) (by simp [toF4])).trans ?_
    show (Sym.load 0 192 8).eval _ + BitVec.ofNat 64 384 = _
    rw [q']
  · refine (W3.regs (.rdx, .bin .and .W64 (.load 0 80 8) (.lit 144115188075855868)) (by simp [toF4])).trans ?_
    show (Sym.load 0 80 8).eval _ &&& BitVec.ofNat 64 144115188075855868 = _
    rw [ev_loadV wT, and_mask4 (by omega)]
  · have := sm.symm.trans (W3.conds (smF, false) (by simp [toF4]))
    simp only [Bool.not_eq_false', decide_eq_true_eq] at this
    omega

end

end

#guard_axioms FirstMid.toHead

end ProverX64V3Clmul.KeccakGkr.OpenFn
