module

public import ProverX64V3Clmul.KeccakGkr.OpenFn.Round.SlotZero
public import ProverX64V3Clmul.KeccakGkr.OpenFn.Round.Draw
import ProverAsm.Heavy

/-!
# The workers' slots of a round's dispatch are allocated (x86-64)

The dispatch that folds the rows (directives `1316` to `1399`) reads the number `T` of threads from `TOPOLOGY`, asks `posix_memalign` for `128 * T` bytes and empties the slots.

- `AtCall.memalign`: a call of `posix_memalign`, its refusal left to the caller's walk;
- `ovB_low`, `ovC_none`: the code's test for too many bytes, when they are not too many;
- `next_slots`: from the first read of `TOPOLOGY` to the slots, or to a refused allocation.
-/

namespace ProverX64V3Clmul.KeccakGkr.OpenFn

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime hiding Disp eq_add_of_inRange line_pos
open ProverAsm.Statement.TranscriptTier (Region VecHdr InRegions)
open ProverX64V3Clmul.DispKit hiding eq_add_of_inRange inRange_of_lt
open ProverAsm.Contract.Prove.Cut (allocOf RefusedExit)
open ProverX64V3Clmul.KeccakGkr.Prove (eq_add_of_inRange inRange_of_lt)
open ProverX64V3Clmul.KeccakGkr.OpenOpen (code jumpTargets)
open ProverX64V3Clmul.KeccakGkr.ProveLayer.Round (ranOk_get shl7 mod4_apply decNat nat64 eax0)
open LeanVM.Parameters LeanVM.Protocol.Compile

set_option Elab.async false

@[expose] public section

/-! ## The walks' ends -/

/-- The byte that `seta` leaves: whether `v` is above `t`. -/
def ovB (old v t : Sym) : Sym := .bin .merge .W8 old (.ite (.and (.not (.cmp .ult .W64 v t)) (.not (.cmp .eq .W64 v t))) (.lit 1) (.lit 0))
/-- Neither byte is set. -/
def ovC (a b : Sym) : SBool := .cmp .eq .W8 (.bin .or .W8 a b) (.lit 0)

/-- `TOPOLOGY` is not initialised. -/
abbrev tpC : SBool := .not (.cmp .eq .W32 (.bin .and .W32 (.load 1 16 4) (.load 1 16 4)) (.lit 0))
abbrev thS : Sym := .bin .add .W64 (.load 1 8 8) (.load 1 0 8)
abbrev byS : Sym := .bin .shl .W64 thS (.lit 7)
abbrev nsC : SBool := .cmp .eq .W64 (.bin .and .W64 byS byS) (.lit 0)
abbrev ovN : SBool := .not (ovC (ovB (.reg .rcx) byS (.load 0 368 8)) (ovB thS thS (.load 0 136 8)))

def toTdead (i : Nat) (b : SBool) : To where
  stop := .at i
  conds := [(b, true)]
  fr := [(96, 104)]

/-- At the call. -/
def toTa : To where
  stop := .call "posix_memalign" 1341
  rsp := 8
  regs := [(.rdi, .ptr 0 272), (.rsi, .lit 128), (.rdx, byS), (.rbx, byS), (.r13, thS), (.rbp, .load 1 8 8), (.r14, .lit 128), (.r12, .reg .r12), (.r15, .reg .r15)]
  words := [(0, 96, .load 1 0 8)]
  fr := [(96, 104), (272, 280)]

/-- The answer: a refusal goes to `handle_error`. -/
abbrev rfC : SBool := .not (.cmp .eq .W32 (.bin .and .W32 (.reg .rax) (.reg .rax)) (.lit 0))
abbrev nlC (o : Nat) : SBool := .cmp .eq .W64 (.bin .and .W64 (.load 0 o 8) (.load 0 o 8)) (.lit 0)
def toTe (e : Nat) (al : Reg64) (cs : List (SBool × Bool)) : To where
  stop := .call hErrL e
  rsp := 8
  regs := [(.rdi, .reg al)]
  fr := [(0, 840)]
  conds := cs
abbrev smC (eff : Reg64) : SBool := .not (.cmp .ult .W64 (.bin .sub .W64 (.bin .add .W64 (.load 0 96 8) (.reg eff)) (.lit 1)) (.lit 3))
abbrev r3S : Sym := .bin .and .W32 (.un .trunc .W32 (.reg .r13)) (.lit 3)
abbrev tdC : SBool := .cmp .eq .W64 (.bin .and .W64 (.reg .r13) (.reg .r13)) (.lit 0)
def toTn : To where
  stop := .stuck 1407
  conds := [(tdC, true)]
  fr := [(0, 840)]
def toT4 (i : Nat) (b : Bool) (l : List (Reg64 × Sym)) : To where
  stop := .at i
  regs := l ++ [(.rax, r3S), (.rbx, .reg .r13), (.rcx, .lit 0), (.rdi, .load 0 272 8)] ++ same [.rbp, .r12, .r13, .r14, .r15]
  words := [(0, 616, .reg .r13)]
  fr := [(616, 624)]
  conds := [(smC .rbp, b), (rfC, false)]

end

public section

theorem taRun : ∃ lv, run code jumpTargets [1753, 1831, 1345] 1316 (vS [20, 8] [1, 2] [(.rsp, .ptr 0 16)] [⟨2, 0, 8, .label "posix_memalign"⟩] [(topologyLabel, 1)] [(.label "posix_memalign@GOTPCREL", 2, 0)]) = some lv ∧
    lv.all (fun lf ↦ deadLf [] lf || [toTdead 1753 tpC, toTdead 1831 ovN, toTdead 1345 nsC, toTa].any (·.ok lf)) = true := ranOk_get (by heavy_decide)
theorem tbRun : ∃ lv, run code jumpTargets [1377, 1388] 1341 (vS [] [] [(.rsp, .ptr 0 16)] [] [] []) = some lv ∧
    lv.all (fun lf ↦ deadLf [] lf || [toTe 1837 .r14 [(rfC, true)], toTe 1837 .r14 [(nlC 272, true)], toTn, toT4 1377 true [(.rsi, .bin .add .W64 (.load 0 272 8) (.lit 384)), (.rdx, .bin .and .W64 (.reg .r13) (.lit 144115188075855868))], toT4 1388 false []].any (·.ok lf)) = true :=
  ranOk_get (by heavy_decide)
theorem next_slots_site : (1340, some "posix_memalign@GOTPCREL") ∈ callsIn openCode 0 openCode.length := by decide +kernel

/-- A value that is not above the bound leaves the byte `0`. -/
theorem ovB_low [Kraken.Labels] {env : Env} {old v t : Sym} (h : (v.eval env).toNat ≤ (t.eval env).toNat) : ((ovB old v t).eval env).setWidth 8 = 0 := by
  have hc : (SBool.and (.not (.cmp .ult .W64 v t)) (.not (.cmp .eq .W64 v t))).eval env = false := by
    show (!decide (v.eval env < t.eval env) && !decide (v.eval env = t.eval env)) = false
    rw [Bool.and_eq_false_iff, Bool.not_eq_false', Bool.not_eq_false', decide_eq_true_eq, decide_eq_true_eq, BitVec.lt_def, ← BitVec.toNat_inj]
    omega
  unfold ovB
  rw [ev_bin, ev_ite, hc]
  show BitVec.setWidth 8 (BinOp.apply .merge .W8 (old.eval env) 0#64) = 0
  simp only [BinOp.apply, low, BitVec.replaceLow]
  generalize old.eval env = x
  bv_normalize

theorem ovC_none [Kraken.Labels] {env : Env} {a b : Sym} (ha : (a.eval env).setWidth 8 = 0) (hb : (b.eval env).setWidth 8 = 0) : (ovC a b).eval env = true := by
  show CmpOp.apply .eq .W8 (BinOp.apply .or .W8 (a.eval env) (b.eval env)) (BitVec.ofNat 64 0) = true
  generalize a.eval env = x at *
  generalize b.eval env = y at *
  simp only [CmpOp.apply, BinOp.apply, low, ext] at *
  bv_normalize

section
variable [Kraken.Labels] {c : OCall} {lines : Nat → BitVec 64 × Nat} {bl : List Region} {sp : Sponge} {pf : List UInt8} {pv : VecHdr} {σ : RtState} {m : MachineData}

/-- A byte that the dispatches share is kept. -/
theorem ORun.pub_keep (he : OEntry c) (h : ORun c lines bl sp pf pv σ m) {q : BitVec 64} (hq : ProverX64V3Clmul.Runtime.PubBytes c.X.it c.X.cell q) : Keep c σ m.dmem q := by
  have hs : c.X.Shared lines m.dmem q := .inr (.inl hq)
  exact ⟨h.disp.mapped q hs, (h.disp.own q hs).1, fun h' ↦ h.stackX q (.inl (he.stk_ret h')) hs⟩

/-- **`TOPOLOGY` as a region of a walk.** -/
theorem ORun.topoReg (he : OEntry c) (h : ORun c lines bl sp pf pv σ m) {r : Nat} (hr : rspOf m = c.l + BitVec.ofNat 64 r) (hdf : m.df = false) : Reg1 c.dc m (addrOf topologyLabel, 20) :=
  (h.lst he hr hdf).regX (by decide) h.disp.pub.topoNw fun q hq ↦ h.pub_keep he (.inl (.inl hq))

end

section
variable [Host] {k S T i o : Nat} {c : OCall} {lines : Nat → BitVec 64 × Nat} {bl : List Region} {sp : Sponge} {pf : List UInt8} {pv : VecHdr} {σ : RtState} {s st : MachineState} {A : MachineState → Prop}

/-- **A call of `posix_memalign`** for `n` bytes at a multiple of `128`: its block, whose address is in the frame's word `o`; or the code goes to the handler of a refused allocation. -/
theorem AtCall.memalign (L : Lib c S) (he : OEntry c) (h0 : Reaches s st) (H : AtCall k c lines bl sp pf pv σ "posix_memalign" (i + 1) st) {n : Nat} (hdi : reg st.data .rdi = c.l + BitVec.ofNat 64 o) (ho : 16 ≤ o) (ho' : o + 8 ≤ 840)
    (hsi : reg st.data .rsi = 128#64) (hdx : (reg st.data .rdx).toNat = n) (hpos : 0 < n) (hi : (i, some "posix_memalign@GOTPCREL") ∈ callsIn openCode 0 openCode.length)
    (ref : ∀ st' σ', AtL k c lines bl sp pf pv σ' (i + 1) st' → (reg st'.data .rax).setWidth 32 ≠ 0 → (∀ r, calleeSaved r = true → reg st'.data r = reg st.data r) → Eventually (step1 Host.exe) (fun st2 ↦ RefusedExit st2 ∧ Reaches st' st2) st')
    (cont : ∀ st' σ' q, AtL k c lines ((q, n) :: bl) sp pf pv σ' (i + 1) st' → (reg st'.data .rax).setWidth 32 = 0 → q ≠ 0 → q.toNat % 128 = 0 → WordAt st'.data.dmem (c.l + BitVec.ofNat 64 o) 8 q.toNat →
      (∀ r, calleeSaved r = true → reg st'.data r = reg st.data r) → Stay c bl [(0, 16), (o, o + 8)] st.data.dmem st'.data.dmem → Reaches s st' → Eventually (step1 Host.exe) (OutL k s A) st') : Eventually (step1 Host.exe) (OutL k s A) st := by
  refine withReach (P := fun st' ↦ ∃ σ', st'.pc = retOf st.data ∧ (∀ r, calleeSaved r = true → reg st'.data r = reg st.data r) ∧ LSt c.dc 16 (Keep c σ st.data.dmem) [(0, 16), (o, o + 8)] st.data σ' st'.data ∧
      (((reg st'.data .rax).setWidth 32 ≠ 0 ∧ ORun c lines bl sp pf pv σ' st'.data) ∨ ((reg st'.data .rax).setWidth 32 = 0 ∧ ∃ q : BitVec 64, WordAt st'.data.dmem (c.l + BitVec.ofNat 64 o) 8 q.toNat ∧ q.toNat % (reg st.data .rsi).toNat = 0 ∧
          Got c lines bl sp pf pv σ st.data.dmem q n σ' st'.data)))
    (fun R hR ↦ H.run.memalign L.memalign L.fits he H.rsp H.df H.pc hdi ho ho' ⟨7, by decide, by rw [hsi]; rfl⟩ hdx hpos fun st' σ' h1 h2 h3 h4 ↦ hR st' ⟨σ', h1, h2, h3, h4⟩) fun st' ⟨σ', h1, h2, h3, h4⟩ hre ↦ ?_
  have h3' : LSt c.dc 16 (KeepBut c σ st.data.dmem (fun _ ↦ False) fun _ ↦ False) [(0, 16), (o, o + 8)] st.data σ' st'.data := h3.sub fun q hq ↦ hq.1
  rcases h4 with ⟨h4, hR⟩ | ⟨h4, q, hq, hal, hne, hR, -⟩
  · refine (ref st' σ' (H.back he h1 h3' (fun q hq ↦ hq.elim False.elim False.elim) hR) h4 h2).mono fun st2 ⟨g1, g2⟩ ↦ .inr ?_
    exact .inl (stop_lib (fails := fun v ↦ v.setWidth 32 ≠ 0) (mem_libs hi rfl) h0 H.pc H.ret hre h1 (by rw [h3.rsp, H.rsp]; exact (add_add_ofNat c.l 8 8).symm) h4 g2 g1)
  · rw [hsi] at hal
    exact cont st' σ' q (H.back he h1 h3' (fun q hq ↦ hq.elim False.elim False.elim) hR) h4 hne hal hq h2 (stay_of he H.run h3' (fun _ h ↦ h) (fun _ h ↦ h) fun _ _ _ _ ↦ ⟨id, id⟩) (h0.trans hre)

omit [Host] in
/-- There is a thread. -/
theorem next_some [Kraken.Labels] {m : MachineData} {n : Nat} {vs : Nat → BitVec 64} {ret : BitVec 64} (h : reg m .r13 = BitVec.ofNat 64 n) (h1 : 1 ≤ n) (h2 : n < 2 ^ 64) : tdC.eval (VEnv m c.dc [] [] vs ret) ≠ true := by
  show ¬decide (reg m .r13 &&& reg m .r13 = BitVec.ofNat 64 0) = true
  rw [BitVec.and_self, h, decNat h2 (by decide), decide_eq_true_eq]
  omega

/-- **The slots of the fold's dispatch** (directive 1316): `T` of them, each empty. -/
theorem next_slots (L : Lib c S) (hp : Placed openCode k) (he : OEntry c) (hT : 128 * c.X.T < 2 ^ 63) (h0 : Reaches s st) (H : AtL k c lines bl sp pf pv σ 1316 st) (f1 : FW c st.data 120 144115188075855871) (f2 : FW c st.data 352 9223372036854775680)
    (cont : ∀ st' σ' sl pe ef, AtL k c lines ((sl, 128 * c.X.T) :: bl) sp pf pv σ' 1399 st' → pe + ef = c.X.T → sl.toNat % 128 = 0 → reg st'.data .rdi = sl → reg st'.data .rbx = BitVec.ofNat 64 c.X.T → reg st'.data .r13 = BitVec.ofNat 64 c.X.T →
      reg st'.data .rbp = BitVec.ofNat 64 ef → (∀ r ∈ [Reg64.r12, .r15], reg st'.data r = reg st.data r) → FW c st'.data 80 pe → FW c st'.data 600 c.X.T → Stay c bl [(0, 16), (96, 104), (272, 280), (616, 624)] st.data.dmem st'.data.dmem →
      (∀ w < c.X.T, WordAt st'.data.dmem (sl + BitVec.ofNat 64 (128 * w)) 8 0) → Reaches s st' → Eventually (step1 Host.exe) (OutL k s A) st') : Eventually (step1 Host.exe) (OutL k s A) st := by
  obtain ⟨pe, ef, w1, w2, w3, hsum, hT1⟩ := H.run.disp.pub.topo
  have hsum : c.X.T = pe + ef := hsum
  have hT1 : 1 ≤ c.X.T := hT1
  obtain ⟨g1, g2⟩ := H.got he (f := "posix_memalign") (by decide)
  rw [FW, of_eq] at f1 f2
  set env := VEnv st.data c.dc [(addrOf topologyLabel, 20), (gotAddr "posix_memalign", 8)] [1, 2] (fun _ ↦ 0) (Host.addrOf (k + 1341)).toBitVec with henv
  have hb1 : env.base 1 = addrOf topologyLabel := Env.base_eq (n := 20) rfl
  have l0 : (Sym.load 1 0 8).eval env = BitVec.ofNat 64 pe := ProverX64V3Clmul.Trace.eval_load (r := 1) (off := 0) (by rw [hb1, show addrOf topologyLabel + BitVec.ofNat 64 0 = addrOf topologyLabel from BitVec.add_zero _]; exact w1)
  have l1 : (Sym.load 1 8 8).eval env = BitVec.ofNat 64 ef := ProverX64V3Clmul.Trace.eval_load (r := 1) (off := 8) (by rw [hb1]; exact w2)
  have l2 : (Sym.load 1 16 4).eval env = BitVec.ofNat 64 0 := ProverX64V3Clmul.Trace.eval_load (r := 1) (off := 16) (by rw [hb1]; exact w3)
  have lT : thS.eval env = BitVec.ofNat 64 c.X.T := by
    show (Sym.load 1 8 8).eval env + (Sym.load 1 0 8).eval env = _
    rw [l0, l1, ← BitVec.ofNat_add, hsum, Nat.add_comm]
  have lB : byS.eval env = BitVec.ofNat 64 (128 * c.X.T) := by
    show BinOp.apply .shl .W64 (thS.eval env) (BitVec.ofNat 64 7) = _
    rw [lT, shl7]; exact congrArg _ (by omega)
  refine H.go hp he [(addrOf topologyLabel, 20), (gotAddr "posix_memalign", 8)] [1, 2] (fun _ ↦ 0) (Host.addrOf (k + 1341)).toBitVec (dead := []) taRun ⟨rfl, rfl, trivial⟩ ⟨H.run.topoReg he H.rsp H.df, g1, trivial⟩ (ap_ro (by simp; omega)) trivial
    ⟨by exact g2, trivial⟩ ⟨hb1, trivial⟩ ⟨got_al (r := 2) (n := 8) "posix_memalign" rfl rfl, trivial⟩ trivial ⟨trivial, trivial, trivial, rfl, trivial⟩ ⟨ours0 rfl, ours0 rfl, ours0 rfl, ours0 rfl, trivial⟩
    ⟨fun s1 W _ ↦ ?_, fun s1 W _ ↦ ?_, fun s1 W _ ↦ ?_, fun s1 W _ ↦ ?_, trivial⟩
  · have hc : (!CmpOp.apply .eq .W32 (BinOp.apply .and .W32 ((Sym.load 1 16 4).eval env) ((Sym.load 1 16 4).eval env)) (BitVec.ofNat 64 0)) = true := W.conds (tpC, true) (by simp [toTdead])
    rw [l2] at hc
    exact absurd hc (by decide)
  · have hc : ovN.eval env = true := W.conds (ovN, true) (by simp [toTdead])
    have e : (ovC (ovB (.reg .rcx) byS (.load 0 368 8)) (ovB thS thS (.load 0 136 8))).eval env = true := ovC_none
      (ovB_low (by rw [lB, show (Sym.load 0 368 8).eval env = _ from ev_loadV f2, nat64 (by omega), nat64 (by omega)]; omega)) (ovB_low (by rw [lT, show (Sym.load 0 136 8).eval env = _ from ev_loadV f1, nat64 (by omega), nat64 (by omega)]; omega))
    rw [show ovN.eval env = !(ovC (ovB (.reg .rcx) byS (.load 0 368 8)) (ovB thS thS (.load 0 136 8))).eval env from rfl, e] at hc
    cases hc
  · have hc : decide (byS.eval env &&& byS.eval env = BitVec.ofNat 64 0) = true := W.conds (nsC, true) (by simp [toTdead])
    rw [lB, BitVec.and_self, decNat (by omega) (by decide), decide_eq_true_eq] at hc
    omega
  have A1 := W.call he H (ours0 rfl) rfl rfl
  have Y1 : Stay c bl [(0, 16), (96, 104), (272, 280)] st.data.dmem s1.data.dmem := stay_of he H.run W.lst (fun _ h ↦ h) (fun _ h ↦ h) fun _ _ _ _ ↦ ⟨id, heap0 rfl⟩
  have b14 : reg s1.data .r14 = 128#64 := W.regs (.r14, .lit 128) (by simp [toTa])
  have b13 : ∀ {m : MachineData}, (∀ r, calleeSaved r = true → reg m r = reg s1.data r) → reg m .r13 = BitVec.ofNat 64 c.X.T := fun h ↦ (h .r13 rfl).trans ((W.regs (.r13, thS) (by simp [toTa])).trans lT)
  refine A1.memalign L he (h0.trans W.reach) (o := 272) ((W.regs (.rdi, .ptr 0 272) (by simp [toTa])).trans (ev_ptrV 272)) (by decide) (by decide) (W.regs (.rsi, .lit 128) (by simp [toTa])) (n := 128 * c.X.T)
    (by rw [(W.regs (.rdx, byS) (by simp [toTa])).trans lB, nat64 (by omega)]) (by omega) next_slots_site (fun s2 σ2 A2 hax h2 ↦ ?_) fun s2 σ2 q A2 hax hne hal hq h2 Y2 r2 ↦ ?_
  · -- A refusal.
    refine A2.go hp he [] [] (fun _ ↦ 0) (Host.addrOf (k + 1837)).toBitVec (dead := []) tbRun trivial trivial ap_nil trivial trivial trivial trivial trivial ⟨rfl, rfl, trivial, trivial, trivial, trivial⟩ ⟨ours0 rfl, ours0 rfl, ours0 rfl, ours0 rfl, ours0 rfl, trivial⟩
      ⟨fun s3 W3 _ ↦ .done _ ⟨.inl ⟨W3.stop.1, ?_⟩, W3.reach⟩, fun s3 W3 _ ↦ .done _ ⟨.inl ⟨W3.stop.1, ?_⟩, W3.reach⟩, fun s3 W3 _ ↦ absurd (W3.conds (tdC, true) (by simp [toTn])) ?_, fun s3 W3 _ ↦ absurd (W3.conds (rfC, false) (by simp [toT4])) ?_, fun s3 W3 _ ↦ absurd (W3.conds (rfC, false) (by simp [toT4])) ?_, trivial⟩
    · rw [(W3.regs (.rdi, .reg .r14) (by simp [toTe])).trans ((h2 .r14 rfl).trans b14)]; decide
    · rw [(W3.regs (.rdi, .reg .r14) (by simp [toTe])).trans ((h2 .r14 rfl).trans b14)]; decide
    · exact next_some (b13 h2) (by omega) (by omega)
    all_goals
      show ¬(!CmpOp.apply .eq .W32 (BinOp.apply .and .W32 (reg s2.data .rax) (reg s2.data .rax)) (BitVec.ofNat 64 0)) = false
      rw [eax0, decide_eq_false hax]; decide
  have q' : (Sym.load 0 272 8).eval (VEnv s2.data c.dc [] [] (fun _ ↦ 0) (Host.addrOf (k + 1837)).toBitVec) = q := (ev_loadV hq).trans (by simp)
  have wpe : WordAt s2.data.dmem (c.l + BitVec.ofNat 64 96) 8 pe := by
    have h := W.fw (o := 96) (v := .load 1 0 8) (by simp [toTa]) l0
    rw [nat64 (by omega)] at h
    have := Y2.fw (c := c) (m := s1.data) (m' := s2.data) (o := 80) (v := pe) rfl (by rw [FW, of_eq]; exact h)
    rwa [FW, of_eq] at this
  have bp2 : reg s2.data .rbp = BitVec.ofNat 64 ef := (h2 .rbp rfl).trans ((W.regs (.rbp, .load 1 8 8) (by simp [toTa])).trans l1)
  have kr : ∀ r ∈ [Reg64.r12, .r15], reg s2.data r = reg st.data r := fun r hr ↦ by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact (h2 .r12 rfl).trans (W.regs (.r12, .reg .r12) (by simp [toTa]))
    · exact (h2 .r15 rfl).trans (W.regs (.r15, .reg .r15) (by simp [toTa]))
  have sm : (smC .rbp).eval (VEnv s2.data c.dc [] [] (fun _ ↦ 0) (Host.addrOf (k + 1837)).toBitVec) = !decide (c.X.T - 1 < 3) := by
    show (!CmpOp.apply .ult .W64 (BinOp.apply .sub .W64 ((Sym.load 0 96 8).eval _ + reg s2.data .rbp) (BitVec.ofNat 64 1)) (BitVec.ofNat 64 3)) = _
    rw [ev_loadV wpe, bp2, ← BitVec.ofNat_add, ← hsum, sub_apply hT1, ProverX64V3Clmul.Trace.ult_apply (by omega) (by omega)]
  -- The slots are emptied.
  have fin : ∀ {u b l s3}, Went k c lines ((q, 128 * c.X.T) :: bl) sp pf pv σ2 (VEnv s2.data c.dc [] [] (fun _ ↦ 0) (Host.addrOf (k + 1837)).toBitVec) (toT4 u b l) s2 s3 →
      ((AtL k c lines ((q, 128 * c.X.T) :: bl) sp pf pv σ2 1377 s3 ∧ 4 ≤ c.X.T ∧ reg s3.data .rsi = q + BitVec.ofNat 64 384 ∧ reg s3.data .rdx = BitVec.ofNat 64 (4 * (c.X.T / 4))) ∨ AtL k c lines ((q, 128 * c.X.T) :: bl) sp pf pv σ2 1388 s3 ∧ c.X.T < 4) →
      Eventually (step1 Host.exe) (OutL k s A) s3 := fun {u b l s3} W3 h3 ↦ by
    have m3 : ∀ x ∈ ([(.rax, r3S), (.rbx, .reg .r13), (.rcx, .lit 0), (.rdi, .load 0 272 8)] ++ same [.rbp, .r12, .r13, .r14, .r15] : List (Reg64 × Sym)), x ∈ (toT4 u b l).regs := fun x hx ↦ by
      show x ∈ l ++ _ ++ _
      rw [List.append_assoc]
      exact List.mem_append_right _ hx
    have di3 : reg s3.data .rdi = q := (W3.regs _ (m3 (.rdi, .load 0 272 8) (by simp))).trans q'
    have ax3 : reg s3.data .rax = BitVec.ofNat 64 (c.X.T % 4) := (W3.regs _ (m3 (.rax, r3S) (by simp))).trans (by
      show BinOp.apply .and .W32 (UnOp.apply .trunc .W32 (reg s2.data .r13)) (BitVec.ofNat 64 3) = _
      rw [b13 h2]; exact mod4_apply _)
    have Y3 : Stay c bl [(0, 16), (616, 624)] s2.data.dmem s3.data.dmem := stay_of he A2.run W3.lst (fun _ h ↦ h) (fun _ h ↦ List.mem_cons_of_mem _ h) fun _ _ _ _ ↦ ⟨id, heap0 rfl⟩
    have w6 := W3.fw (o := 616) (v := .reg .r13) (by simp [toT4]) (b13 h2)
    rw [nat64 (by omega)] at w6
    refine withReach (P := fun st' ↦ AtL k c lines ((q, 128 * c.X.T) :: bl) sp pf pv σ2 1399 st' ∧ ZI c bl q [.rdi, .rbx, .rbp, .r12, .r13, .r14, .r15] s3 c.X.T st') (fun R hR ↦ (zCode9.slots hp he hT hT1 di3 (W3.regs _ (m3 (.rcx, .lit 0) (by simp))) ax3 h3).bind hR) fun s4 ⟨A4, Z⟩ r4 ↦ ?_
    have k4 : ∀ r ∈ [Reg64.rbp, .r12, .r13, .r15], reg s4.data r = reg s2.data r := fun r hr ↦ (Z.regs r (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr ⊢; tauto)).trans
      (W3.regs (r, .reg r) (m3 _ (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl | rfl | rfl <;> simp [same])))
    refine cont s4 σ2 q pe ef A4 hsum.symm hal ((Z.regs .rdi (by simp)).trans di3) ((Z.regs .rbx (by simp)).trans ((W3.regs _ (m3 (.rbx, .reg .r13) (by simp))).trans (b13 h2))) ((k4 _ (by simp)).trans (b13 h2)) ((k4 _ (by simp)).trans bp2)
      (fun r hr ↦ (k4 r (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr ⊢; tauto)).trans (kr r hr)) (Z.stay.fw rfl (Y3.fw rfl (by rw [FW, of_eq]; exact wpe))) (Z.stay.fw rfl (by rw [FW, of_eq]; exact w6))
      ((Y1.mono (fun _ h ↦ h) (by decide)).trans ((Y2.mono (fun _ h ↦ h) (by decide)).trans ((Y3.mono (fun _ h ↦ h) (by decide)).trans (Z.stay.mono (fun _ h ↦ h) (by decide))))) Z.zero (r2.trans (W3.reach.trans r4))
  refine A2.go hp he [] [] (fun _ ↦ 0) (Host.addrOf (k + 1837)).toBitVec (dead := []) tbRun trivial trivial ap_nil trivial trivial trivial trivial trivial ⟨rfl, rfl, trivial, trivial, trivial, trivial⟩ ⟨ours0 rfl, ours0 rfl, ours0 rfl, ours0 rfl, ours0 rfl, trivial⟩
    ⟨fun s3 W3 _ ↦ absurd (W3.conds (rfC, true) (by simp [toTe])) ?_, fun s3 W3 _ ↦ absurd (W3.conds (nlC 272, true) (by simp [toTe])) ?_, fun s3 W3 _ ↦ absurd (W3.conds (tdC, true) (by simp [toTn])) (next_some (b13 h2) (by omega) (by omega)),
      fun s3 W3 B3 ↦ fin W3 (.inl ⟨⟨B3, W3.stop⟩, ?_, ?_, ?_⟩), fun s3 W3 B3 ↦ fin W3 (.inr ⟨⟨B3, W3.stop⟩, ?_⟩), trivial⟩
  · show ¬(!CmpOp.apply .eq .W32 (BinOp.apply .and .W32 (reg s2.data .rax) (reg s2.data .rax)) (BitVec.ofNat 64 0)) = true
    rw [eax0, decide_eq_true hax]; decide
  · show ¬decide ((Sym.load 0 272 8).eval _ &&& (Sym.load 0 272 8).eval _ = BitVec.ofNat 64 0) = true
    rw [q', BitVec.and_self, decide_eq_true_eq]; exact hne
  · have := sm.symm.trans (W3.conds (smC .rbp, true) (by simp [toT4]))
    simp only [Bool.not_eq_true', decide_eq_false_iff_not] at this
    omega
  · refine (W3.regs (.rsi, .bin .add .W64 (.load 0 272 8) (.lit 384)) (by simp [toT4])).trans ?_
    show (Sym.load 0 272 8).eval _ + BitVec.ofNat 64 384 = _
    rw [q']
  · refine (W3.regs (.rdx, .bin .and .W64 (.reg .r13) (.lit 144115188075855868)) (by simp [toT4])).trans ?_
    show reg s2.data .r13 &&& BitVec.ofNat 64 144115188075855868 = _
    rw [b13 h2, and_mask4 (by omega)]
  · have := sm.symm.trans (W3.conds (smC .rbp, false) (by simp [toT4]))
    simp only [Bool.not_eq_false', decide_eq_true_eq] at this
    omega

end

end

#guard_axioms next_slots

end ProverX64V3Clmul.KeccakGkr.OpenFn
