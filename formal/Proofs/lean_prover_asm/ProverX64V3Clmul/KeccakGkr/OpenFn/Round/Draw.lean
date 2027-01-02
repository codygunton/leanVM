module

public import ProverX64V3Clmul.KeccakGkr.OpenFn.Round.Kit
public import ProverX64V3Clmul.KeccakGkr.OpenFn.Round.Model
public meta import ProverX64V3Clmul.KeccakGkr.OpenFn.RunArr
public meta import ProverX64V3Clmul.KeccakGkr.OpenFn.Alloc
public import ProverX64V3Clmul.KeccakGkr.ProveLayer.Round.Read
public import ProverX64V3Clmul.KeccakGkr.OpenFn.Round.RowsModel
public meta import ProverX64V3Clmul.KeccakGkr.ProveLayer.Round.Read
import ProverAsm.Bus.X64.FoldWindow.Inv
import ProverAsm.Transcript.X64Tier.Draw
import ProverAsm.Transcript.X64Tier.AddRoot.Store
import ProverX64V3Clmul.KeccakGkr.StepSums.Job
import ProverAsm.Model.KeccakGkr.Open.Open
import ProverAsm.Heavy

/-!
# A round over the step sends its two values and draws the challenge (x86-64)

`RoundCut.draw`: from `RoundCut r` (directive 1224) over the two calls of `add_scalar` and the call of `duplex` to `DrawnCut r` (directive 1273), where the challenge is in the frame at `144(%rsp)` and the last of the
point; or to a refused allocation of `add_scalar`'s.

- The sponge's `ground` is empty after a round's start, so the code takes the branch of `duplex`; its store of `0` to the tag changes no byte (`AtL.roundTag`).
- The point has its whole capacity from the start, so the vector does not grow: the branch to `grow_one` is not taken.
-/

namespace ProverX64V3Clmul.KeccakGkr.OpenFn

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime hiding Disp eq_add_of_inRange line_pos
open ProverAsm.Statement.Transcript (observed sampled)
open ProverAsm.Statement.TranscriptTier (Region VecHdr InRegions psSize DuplexSpec duplexSym addScalarSym addScalarStack)
open ProverAsm.Statement.Bus (EsAt)
open ProverAsm.Model.KeccakGkr.Stage (OpenInput StepState)
open ProverX64V3Clmul.DispKit hiding eq_add_of_inRange inRange_of_lt
open ProverX64V3Clmul.KeccakGkr.Prove (drive eq_add_of_inRange inRange_of_lt)
open ProverX64V3Clmul.KeccakGkr.OpenOpen (code jumpTargets)
open ProverX64V3Clmul.KeccakGkr.ProveLayer.Round (ranOk ranOk_get)
open LeanVM.Parameters LeanVM.Protocol.Compile

set_option Elab.async false

@[expose] public section

/-! ## The states -/

/-- **The frame's words that a round over the step keeps**, `r` challenges being in the point. -/
structure RoundWords [Kraken.Labels] (c : OCall) (P : StepPtrs) (gamma : E) (r : Nat) (m : MachineData) : Prop where
  wordsA : WordsA c P.inP m
  wordsB : WordsB c gamma m
  wordsC : WordsC c m
  wordsD : WordsD c m
  lim : FW c m 120 144115188075855871
  pos : FW c m 776 (c.ps + 8#64).toNat
  point : FW c m 328 c.nv ∧ FW c m 336 P.ptP.toNat ∧ FW c m 344 r
  sumsV : FW c m 576 c.mv.sb.2 ∧ FW c m 584 c.mv.sb.1.toNat
  packV : FW c m 680 (2 ^ c.P) ∧ FW c m 688 P.pkP.toNat
  inSumsV : FW c m 712 c.n ∧ FW c m 720 P.suP.toNat

/-- **The challenge of round `r` is drawn** (directive 1273). `x` is the state before the round, `ch` the challenge, `n = 2^(nv - r)` the rows, not folded yet. R12 has the rows' address, R13 their number, R14 the address of
the challenge, R15 that of `IN_TASK`. -/
structure DrawnCut [Kraken.Labels] (c : OCall) (r : Nat) (lines : Nat → BitVec 64 × Nat) (P : StepPtrs) (x : StepState) (ch : E) (sp : Sponge) (pf : List UInt8) (pv : VecHdr) (σc : RtState) (m : MachineData) : Prop where
  lt : r < c.nv
  body : Body c lines (P.blocks c (2 ^ (c.nv - r))) sp pf pv σc m
  rbp : reg m .rbp = c.of 624
  r12 : reg m .r12 = P.rwP
  r13 : reg m .r13 = BitVec.ofNat 64 (2 ^ (c.nv - r))
  r14 : reg m .r14 = c.of 144
  r15 : reg m .r15 = c.X.it
  words : RoundWords c P x.gamma (r + 1) m
  rows : FW c m 16 P.rwP.toNat
  chal : EsAt m.dmem (c.of 144) [ch]
  inputs : EsAt m.dmem P.inP c.inputsT.toList
  pointAt : EsAt m.dmem P.ptP (x.rs ++ [ch])
  rowsAt : EsAt m.dmem P.rwP (x.rows (2 ^ (c.nv - r)))
  held : HeldAs c c.tabs m
  shape : Shaped (2 ^ (c.nv - r)) x.st
  drive : drive (c.input.openSteps (r + 1)) c.sp c.pf = some (nextStep x ch, sp, pf)

/-! ## The walks' ends -/

/-- Eight variables from `b` on, the lanes of a vector register. -/
abbrev v8 (b : Nat) : List Sym := (List.range 8).map fun j ↦ .var (b + j)

/-- The lanes of `XMM0` to `XMM3` as the walk's variables. -/
def rv (m : MachineData) (n : Nat) : BitVec 64 := lane64 (m.zmms.get512 (if n < 8 then .mm0 else if n < 16 then .mm1 else if n < 24 then .mm2 else .mm3)) (n % 8)

/-- The two values are in the frame. -/
def toD1 : To where
  stop := .at 1231
  regs := [(.rbx, .reg .rbx), (.rbp, .reg .rbp), (.r13, .reg .r13), (.r14, .ptr 0 320)]
  words := [(0, 272, .var 8), (0, 280, .var 9), (0, 288, .var 17), (0, 320, .var 0), (0, 328, .var 1), (0, 336, .var 16)]
  fr := [(272, 344)]

/-- At the first `add_scalar`, at the second. -/
def toD2 : To where
  stop := .call addScalarSym 1236
  rsp := 8
  regs := [(.rdi, .reg .rbx), (.rsi, .ptr 0 272), (.r12, .load 0 32 8), (.rbx, .reg .rbx), (.rbp, .reg .rbp), (.r13, .reg .r13), (.r14, .reg .r14)]
def toD3 : To where
  stop := .call addScalarSym 1240
  rsp := 8
  regs := [(.rdi, .reg .rbx), (.rsi, .reg .r14), (.r15, .load 0 64 8), (.r12, .reg .r12), (.rbx, .reg .rbx), (.rbp, .reg .rbp), (.r13, .reg .r13)]

/-- The challenge is copied; the point has room, or not. -/
abbrev roomC : SBool := .not (.cmp .eq .W64 (.load 0 360 8) (.load 0 344 8))
def toD5 (i : Nat) (b : Bool) : To where
  stop := .at i
  regs := [(.rbx, .load 0 360 8), (.r12, .reg .r12), (.rbp, .reg .rbp), (.r13, .reg .r13), (.r14, .reg .r14), (.r15, .reg .r15)]
  words := [(0, 272, .load 0 160 8), (0, 280, .load 0 168 8), (0, 288, .load 0 176 8)]
  fr := [(272, 344)]
  conds := [(roomC, b)]

/-- The challenge is the point's last. -/
def toD6 : To where
  stop := .at 1273
  regs := [(.r12, .reg .r12), (.rbp, .reg .rbp), (.r13, .reg .r13), (.r14, .reg .r14), (.r15, .reg .r15)]
  words := [(0, 360, .bin .add .W64 (.var 1) (.lit 1)), (1, 0, .load 0 272 8), (1, 8, .load 0 280 8), (1, 16, .load 0 288 8)]
  fr := [(360, 368)]
  hp := [(1, [(0, 24)])]
/-- The place of the next challenge. -/
abbrev slotS : Sym := .bin .add .W64 (.var 0) (.bin .mul .W64 (.bin .add .W64 (.var 1) (.bin .mul .W64 (.var 1) (.lit 2))) (.lit 8))

/-- The transcript's tag is `0`: the store of `0` is written at the call of `duplex`. -/
def okTagR (lv : Option (List Leaf)) : Bool := match lv with
  | some [lf] => decide (lf.stop = .call duplexSym 1254) && ProverX64V3Clmul.Trace.writesIn [0, 1] lf.S && decide (lf.S.reg .rsp = some (.ptr 0 8)) && decide (lf.S.reg .rdi = some (.ptr 0 160)) && decide (lf.S.reg .rsi = some (.ptr 1 0)) &&
      decide (lf.S.reg .r14 = some (.ptr 0 160)) && [Reg64.rbp, .r12, .r13, .r15].all (fun r ↦ decide (lf.S.reg r = some (.reg r))) && ProveLayer.keepsBy 0 840 [(0, 16)] lf.S.mem && ProverX64V3Clmul.Runtime.wroteAt 1 0 8 (.lit 0) lf.S.mem
  | _ => false

/-- What the stretch writes of the frame. -/
abbrev drawR : List (Nat × Nat) := [(0, 16), (160, 184), (272, 344), (360, 368)]

end

public section

theorem d1Run : ∃ lv, run code jumpTargets [1231] 1224 (withB [frAl] (withV [(.mm0, v8 0), (.mm1, v8 8), (.mm2, v8 16), (.mm3, v8 24)] (vS [] [] [(.rsp, .ptr 0 16), (.rcx, .ptr 0 296), (.r14, .ptr 0 320)] [] [] []))) = some lv ∧
    lv.all (fun lf ↦ deadLf [] lf || [toD1].any (·.ok lf)) = true := ranOk_get (by heavy_decide)
theorem d2Run : ∃ lv, run code jumpTargets [] 1231 (vS [] [] [(.rsp, .ptr 0 16)] [] [] []) = some lv ∧ lv.all (fun lf ↦ deadLf [] lf || [toD2].any (·.ok lf)) = true := ranOk_get (by heavy_decide)
theorem d3Run : ∃ lv, run code jumpTargets [] 1236 (vS [] [] [(.rsp, .ptr 0 16)] [] [] []) = some lv ∧ lv.all (fun lf ↦ deadLf [] lf || [toD3].any (·.ok lf)) = true := ranOk_get (by heavy_decide)
theorem d4Run : okTagR (run code jumpTargets [] 1240 (vS [8] [] [(.rsp, .ptr 0 16), (.rbx, .ptr 1 0)] [⟨1, 0, 8, .lit 0⟩] [] [])) = true := by heavy_decide
theorem d5Run : ∃ lv, run code jumpTargets [1262, 1264] 1254 (withB [frAl] (withV [] (vS [] [] [(.rsp, .ptr 0 16)] [] [] []))) = some lv ∧ lv.all (fun lf ↦ deadLf [] lf || [toD5 1262 false, toD5 1264 true].any (·.ok lf)) = true :=
  ranOk_get (by heavy_decide)
theorem d6Run : ∃ lv, run code jumpTargets [1273] 1264 (withB [frAl] (withV [] (vS [24] [] [(.rsp, .ptr 0 16), (.rbx, .var 1)] [⟨0, 352, 8, .var 0⟩] [] [(slotS, 1, 0)]))) = some lv ∧ lv.all (fun lf ↦ deadLf [] lf || [toD6].any (·.ok lf)) = true :=
  ranOk_get (by heavy_decide)

theorem draw_calls : (1235, some addScalarSym) ∈ callsIn openCode 0 openCode.length ∧ (1239, some addScalarSym) ∈ callsIn openCode 0 openCode.length := by decide +kernel

section
variable [Host] {k S r : Nat} {c : OCall} {lines : Nat → BitVec 64 × Nat} {bl : List Region} {sp : Sponge} {pf : List UInt8} {pv : VecHdr} {σ : RtState} {s st : MachineState} {A : MachineState → Prop} {P : StepPtrs} {x : StepState}

omit [Host] in
theorem ev_ptrV [Kraken.Labels] {m : MachineData} {rs : List (BitVec 64 × Nat)} {ro : List Nat} {vs : Nat → BitVec 64} {ret : BitVec 64} (o : Nat) : (Sym.ptr 0 (.ofNat o)).eval (VEnv m c.dc rs ro vs ret) = c.l + BitVec.ofNat 64 o := by
  show c.l + BitVec.ofInt 64 (o : Int) = _
  rw [BitVec.ofInt_natCast]

omit [Host] in
theorem ev_loadV [Kraken.Labels] {m : MachineData} {rs : List (BitVec 64 × Nat)} {ro : List Nat} {vs : Nat → BitVec 64} {ret : BitVec 64} {o v : Nat} (h : WordAt m.dmem (c.l + BitVec.ofNat 64 o) 8 v) :
    (Sym.load 0 o 8).eval (VEnv m c.dc rs ro vs ret) = BitVec.ofNat 64 v := ProverX64V3Clmul.Trace.eval_load (env := VEnv m c.dc rs ro vs ret) (r := 0) h

omit [Host] in
/-- No region past the frame. -/
theorem ap_nil {ro : List Nat} : ∀ i j a b, ([] : List (BitVec 64 × Nat))[i]? = some a → ([] : List (BitVec 64 × Nat))[j]? = some b → i ≠ j → i + 1 ∉ ro → Apart a.1 a.2 b.1 b.2 := fun i _ _ _ h ↦ by simp at h

/-- **The store of `0` to the transcript's empty tag, and the call of `duplex`.** -/
theorem AtL.roundTag {R : MachineState → Prop} (hp : Placed openCode k) (he : OEntry c) (H : AtL k c lines bl sp pf pv σ 1240 st) (hbx : reg st.data .rbx = c.ps) (hgr : sp.ground = none)
    (cont : ∀ st', AtCall k c lines bl sp pf pv σ duplexSym 1254 st' → reg st'.data .rdi = c.l + BitVec.ofNat 64 160 → reg st'.data .rsi = c.ps → reg st'.data .r14 = c.l + BitVec.ofNat 64 160 →
      (∀ r ∈ [Reg64.rbp, .r12, .r13, .r15], reg st'.data r = reg st.data r) → Stay c bl [(0, 16)] st.data.dmem st'.data.dmem → Reaches st st' → Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  have tag := ProverAsm.Transcript.X64Tier.FsAt.tag_zero H.run.ps.1 hgr
  have hst8 : 8 ≤ psSize := by decide
  have hps : Reg1 c.dc st.data (c.ps, 8) := by
    refine ⟨Nat.succ_pos 7, fun i hi ↦ by rw [tag i hi]; rfl, ?_, fun q hq hf ↦ H.run.obj_ps he (.inl (he.stk_ret (he.frameOk.1.frame_stk hf))) (.inl (Nat.lt_of_lt_of_le (show (q - c.ps).toNat < 8 from hq) hst8))⟩
    have : c.ps.toNat + psSize ≤ 2 ^ 64 := he.psNoWrap
    show c.ps.toNat + 8 ≤ _
    omega
  have h4 := d4Run
  unfold okTagR at h4
  split at h4
  swap
  · cases h4
  rename_i lf hw
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h4
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨t1, t2⟩, t3⟩, t4⟩, t5⟩, t6⟩, t7⟩, t8⟩, t9⟩ := h4
  set env := VEnv st.data c.dc [(c.ps, 8)] [] (fun _ ↦ 0) (Host.addrOf (k + 1254)).toBitVec with henv
  have L := H.run.lst he H.rsp H.df
  have hwf : env.WFRo := L.wfV (fun e h ↦ List.mem_singleton.mp h ▸ hps) (ap_one _ _)
  have hb1 : env.regions[1]? = some (c.ps, 8) := rfl
  have hm0 : Match env (vS [8] [] [(.rsp, .ptr 0 16), (.rbx, .ptr 1 0)] [⟨1, 0, 8, .lit 0⟩] [] []) st.data := by
    refine vS_match ⟨rfl, trivial⟩ (fun p hp ↦ ?_) (fun w hw ↦ ?_) (fun p h ↦ absurd h List.not_mem_nil) fun p h ↦ absurd h List.not_mem_nil
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl
      · exact H.rsp
      · refine hbx.trans ?_
        show _ = env.base 1 + BitVec.ofInt 64 0
        rw [Env.base_eq hb1]
        exact (BitVec.add_zero _).symm
    · rw [List.mem_singleton.mp hw]
      show WordAt st.data.dmem (env.base 1 + BitVec.ofNat 64 0) 8 0
      rw [Env.base_eq hb1, BitVec.add_zero]
      exact wordAt_of_digits (by decide) fun i hi ↦ by rw [tag i hi]; simp
  have hev : Eventually (step1 Host.exe) (fun st' ↦ lf.Holds env k st') st := walk_cases hp hw hwf (fun l hl ↦ by rw [List.mem_singleton.mp hl, t1]; rfl) H.pc hm0 fun l hl st' h ↦ .done _ (List.mem_singleton.mp hl ▸ h)
  refine (eventually_reaches hev).bind fun st' ⟨⟨hm, _, hst⟩, hre⟩ ↦ ?_
  rw [t1] at hst
  have hk : Kept st.data.dmem st'.data.dmem := hm.kept_ro hwf
  have hs : SameOutside st.data.dmem st'.data.dmem (InRange c.l 840) := fun q hq ↦ by
    by_cases hin : InRange c.ps 8 q
    · obtain ⟨i, hi, rfl⟩ := eq_add_of_inRange hin
      have := hm.bytesAt_write hb1 (by decide) (ProverX64V3Clmul.Runtime.wroteAt_get t9) i (by simp; exact hi)
      rw [show c.ps + BitVec.ofNat 64 0 = c.ps from BitVec.add_zero _] at this
      rw [this, tag i hi]
      simp [Sym.byteOf, Sym.eval]
    · refine ProverX64V3Clmul.Trace.get?_of_unwritten hm hwf t2 fun r hr b sz hb hin' ↦ ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · cases hb; exact hq hin'
      · rw [hb1] at hb; cases hb; exact hin hin'
  have hR : ORun c lines bl sp pf pv σ st'.data := H.run.writeStk he hk fun q hq ↦ hs q fun h ↦ hq (he.frameOk.1.frame_stk h)
  have hrsp : rspOf st'.data = c.l + BitVec.ofNat 64 8 := (hm.regs .rsp _ t3).trans (ev_ptrV 8)
  have L2 : LSt c.dc 8 (Keep c σ st.data.dmem) [(0, 16)] st.data σ st'.data := L.writes (fun _ h ↦ h) hrsp (hm.df.trans H.df) hk hs fun j hj ho ↦ by
    have := hm.mem 0 c.l 840 rfl j hj
    unfold memByte at this
    rw [ProveLayer.keepsBy_none t8 hj ho] at this
    exact this
  have L3 := L2.sub (X' := KeepBut c σ st.data.dmem (fun _ ↦ False) (fun _ ↦ False)) fun q hq ↦ hq.1
  have hrbx : env.base 1 + BitVec.ofInt 64 0 = c.ps := by rw [Env.base_eq hb1]; exact BitVec.add_zero _
  refine cont st' ⟨⟨hrsp, hm.df.trans H.df, saved_keep he H.run H.saved L3 fun _ h ↦ (h.elim id id).elim, hR⟩, hst.1, hst.2⟩ ((hm.regs .rdi _ t4).trans (ev_ptrV 160)) ((hm.regs .rsi _ t5).trans hrbx)
    ((hm.regs .r14 _ t6).trans (ev_ptrV 160)) (fun r hr ↦ hm.regs r _ (of_decide_eq_true (List.all_eq_true.mp t7 r hr))) (stay_of he H.run L3 (fun _ h ↦ h) (fun _ h ↦ h) fun _ _ _ _ ↦ ⟨id, id⟩) hre

end

section
variable [Host] {k S r : Nat} {c : OCall} {lines : Nat → BitVec 64 × Nat} {bl : List Region} {sp : Sponge} {pf : List UInt8} {pv : VecHdr} {σ : RtState} {s st : MachineState} {A : MachineState → Prop} {P : StepPtrs} {x : StepState}

omit [Host] in
theorem StepPtrs.nodup_pt [Kraken.Labels] {m : MachineData} {n : Nat} (R : ORun c lines (P.blocks c n) sp pf pv σ m) {b : Region} (hb : b ∈ (P.inP, 98304) :: (P.suP, 24 * c.n) :: (P.pkP, 24 * 2 ^ c.P) :: (P.rwP, 96 * n) :: c.mv.taken) :
    b ∈ P.blocks c n ∧ Apart b.1 b.2 P.ptP (24 * c.nv) := by
  have h := R.blApart
  have hm : b ∈ P.blocks c n := by
    simp only [StepPtrs.blocks, List.mem_cons] at hb ⊢
    tauto
  refine ⟨hm, ?_⟩
  simp only [StepPtrs.blocks, List.pairwise_cons] at h
  obtain ⟨h1, h2, h3, h4, -⟩ := h
  simp only [List.mem_cons] at hb
  rcases hb with rfl | rfl | rfl | rfl | hb
  · exact h1 (P.ptP, 24 * c.nv) (by simp)
  · exact h2 (P.ptP, 24 * c.nv) (by simp)
  · exact h3 (P.ptP, 24 * c.nv) (by simp)
  · exact Or.symm (h4 (P.rwP, 96 * n) (by simp))
  · exact Or.symm (h4 b (by simp [hb]))

omit [Host] in
/-- The words that the stretch does not write. -/
theorem RoundWords.stay [Kraken.Labels] {m m' : MachineData} {g : E} {r' : Nat} (h : RoundWords c P g r m) (Y : Stay c bl drawR m.dmem m'.dmem) (hl : FW c m' 344 r') : RoundWords c P g r' m' := by
  have t : ∀ {o v : Nat}, okF drawR o 8 = true → FW c m o v → FW c m' o v := fun ho hw ↦ Y.fw ho hw
  obtain ⟨⟨a1, a2, a3, a4, a5⟩, ⟨b1, b2, b3, b4, b5, b6, b7⟩, ⟨c1, c2, c3, c4⟩, ⟨d1, d2, d3⟩, e1, e2, ⟨f1, f2, -⟩, ⟨g1, g2⟩, ⟨h1, h2⟩, i1, i2⟩ := h
  exact ⟨⟨t rfl a1, t rfl a2, t rfl a3, t rfl a4, t rfl a5⟩, ⟨t rfl b1, t rfl b2, t rfl b3, t rfl b4, t rfl b5, Y.es rfl b6, t rfl b7⟩, ⟨t rfl c1, t rfl c2, t rfl c3, t rfl c4⟩, ⟨t rfl d1, t rfl d2, t rfl d3⟩, t rfl e1, t rfl e2,
    ⟨t rfl f1, t rfl f2, hl⟩, ⟨t rfl g1, t rfl g2⟩, ⟨t rfl h1, t rfl h2⟩, t rfl i1, t rfl i2⟩

omit [Host] in
theorem RoundCut.words [Kraken.Labels] {m : MachineData} (H : RoundCut c r lines P x sp pf pv σ m) : RoundWords c P x.gamma r m := ⟨H.wordsA, H.wordsB, H.wordsC, H.wordsD, H.lim, H.pos, H.point, H.sumsV, H.packV, H.inSumsV⟩

omit [Host] in
/-- The two tables of weights are blocks of a round. -/
theorem tabs_blocks {n : Nat} : ∀ b ∈ c.tabs, b ∈ P.blocks c n := fun b hb ↦ by
  rcases List.mem_cons.mp hb with rfl | hb
  · simp [StepPtrs.blocks, Prove.OpenMoved.taken]
  · rw [List.mem_singleton.mp hb]
    simp [StepPtrs.blocks, Prove.OpenMoved.taken]

omit [Host] in
/-- The state's two pairs of tables, along the rounds. -/
theorem OEntry.shape [Kraken.Labels] (he : OEntry c) (hr : r ≤ c.nv) (h : drive (c.input.openSteps r) c.sp c.pf = some (x, sp, pf)) : Shaped (2 ^ (c.nv - r)) x.st := openSteps_shape (i := c.input) he.facts.eq hr h

/-- **A round sends its two values and draws the challenge.** -/
theorem RoundCut.draw (hp : Placed openCode k) (he : OEntry c) (hadd : AddScalarAt c.rt S) (hSi : Fits c (addScalarStack S)) (hdup : DuplexSpec) (H : RoundCut c r lines P x sp pf pv σ st.data) (hpc : st.pc = Host.addrOf (k + 1224))
    (h0 : Reaches s st) (cont : ∀ st' σ' pv' ch sp' pf', DrawnCut c r lines P x ch sp' pf' pv' σ' st'.data → st'.pc = Host.addrOf (k + 1273) → Reaches s st' → Eventually (step1 Host.exe) (OutL k s A) st') :
    Eventually (step1 Host.exe) (OutL k s A) st := by
  have hgr := openSteps_ground H.drive
  have hpl := openSteps_sent H.drive
  have hrl := ProverAsm.Model.KeccakGkr.Stage.openSteps_length H.drive
  have hlt := H.lt
  have A0 := H.body.atL hpc
  have hnv : c.nv < 2 ^ 32 := by
    have h1 : NoWrap P.suP (24 * 2 ^ c.nv) := (A0.run.block_reg he (b := (P.suP, 24 * c.n)) (by simp [StepPtrs.blocks])).2.2.1
    have h2 : c.nv < 2 ^ c.nv := Nat.lt_two_pow_self
    unfold NoWrap at h1
    by_contra h
    have h3 : 2 ^ 64 ≤ 2 ^ c.nv := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have hpf := he.facts.proof
  have hzb : ∀ y : E, y.toBytes.length = 24 := ProverX64V3Clmul.KeccakGkr.StepSums.toBytes_length
  -- The two values in the frame.
  refine A0.goW hp he [] (rv st.data) (ro := []) (dead := []) d1Run trivial rfl trivial ap_nil ⟨H.rcx.trans ((of_eq c 280).trans (ev_ptrV 296).symm), H.r14.trans ((of_eq c 304).trans (ev_ptrV 320).symm), trivial⟩ trivial trivial ?_ ⟨frAl_ok he, trivial⟩ trivial
    ⟨ours0 rfl, trivial⟩ ⟨fun s1 A1 W1 ↦ ?_, trivial⟩
  · refine ⟨?_, ?_, ?_, ?_, trivial⟩ <;> intro j hj <;> have hj : j < 8 := by omega
    all_goals interval_cases j <;> rfl
  have Y0 : Stay c (P.blocks c (2 ^ (c.nv - r))) [(0, 16), (272, 344)] st.data.dmem s1.data.dmem := stay_of he A0.run W1.lst (fun _ h ↦ h) (fun _ h ↦ h) fun _ _ _ _ ↦ ⟨id, heap0 rfl⟩
  have Y1 := Y0.mono (dr' := drawR) (fun _ h ↦ h) (by decide)
  have z1 : BytesAt s1.data.dmem (c.l + BitVec.ofNat 64 272) (zeroOf x.st).toBytes := bytes_of3 (by rw [Prove.add_add_ofNat]; exact W1.fw (o := 272) (v := .var 8) (by simp [toD1]) H.x1.1)
    (by rw [Prove.add_add_ofNat]; exact W1.fw (o := 280) (v := .var 9) (by simp [toD1]) H.x1.2) (by rw [Prove.add_add_ofNat]; exact W1.fw (o := 288) (v := .var 17) (by simp [toD1]) H.x2.2)
  have z2 : BytesAt s1.data.dmem (c.l + BitVec.ofNat 64 320) (infOf x.st).toBytes := bytes_of3 (by rw [Prove.add_add_ofNat]; exact W1.fw (o := 320) (v := .var 0) (by simp [toD1]) H.x0.1)
    (by rw [Prove.add_add_ofNat]; exact W1.fw (o := 328) (v := .var 1) (by simp [toD1]) H.x0.2) (by rw [Prove.add_add_ofNat]; exact W1.fw (o := 336) (v := .var 16) (by simp [toD1]) H.x2.1)
  have bx1 : reg s1.data .rbx = c.ps := (W1.regs (.rbx, .reg .rbx) (by simp [toD1])).trans H.rbx
  have bp1 : reg s1.data .rbp = c.of 624 := (W1.regs (.rbp, .reg .rbp) (by simp [toD1])).trans H.rbp
  have b13 : reg s1.data .r13 = BitVec.ofNat 64 (2 ^ (c.nv - r)) := (W1.regs (.r13, .reg .r13) (by simp [toD1])).trans H.r13
  have b14 : reg s1.data .r14 = c.l + BitVec.ofNat 64 320 := (W1.regs (.r14, .ptr 0 320) (by simp [toD1])).trans (ev_ptrV 320)
  have w16 : FW c s1.data 16 P.rwP.toNat := Y1.fw rfl H.rows
  have W1w : RoundWords c P x.gamma r s1.data := H.words.stay Y1 (Y0.fw rfl H.point.2.2)
  -- The first value is sent.
  refine A1.go hp he [] [] (fun _ ↦ 0) (Host.addrOf (k + 1236)).toBitVec (dead := []) d2Run trivial trivial ap_nil trivial trivial trivial trivial trivial ⟨rfl, trivial⟩ ⟨ours0 rfl, trivial⟩ ⟨fun s2 W2 _ ↦ ?_, trivial⟩
  have A2 := W2.call he A1 (ours0 rfl) rfl rfl
  have Y2 : Stay c (P.blocks c (2 ^ (c.nv - r))) [(0, 16)] s1.data.dmem s2.data.dmem := stay_of he A1.run W2.lst (fun _ h ↦ h) (fun _ h ↦ h) fun _ _ _ _ ↦ ⟨id, heap0 rfl⟩
  have keepB : ∀ {d d' : DataMem} {o : Nat} {y : E}, 16 ≤ o → o + 24 ≤ 840 → Stay c (P.blocks c (2 ^ (c.nv - r))) [(0, 16)] d d' → BytesAt d (c.l + BitVec.ofNat 64 o) y.toBytes → BytesAt d' (c.l + BitVec.ofNat 64 o) y.toBytes :=
    fun {d d' o y} h1 h2 Y h i hi ↦ by
      have hi' : i < 24 := hzb y ▸ hi
      rw [Prove.add_add_ofNat, Y.fr (o + i) (by omega) (fun ab hab hin ↦ by rw [List.mem_singleton.mp hab] at hin; simp only at hin; omega), ← Prove.add_add_ofNat]
      exact h i hi
  have r2 : ∀ r ∈ [Reg64.rbx, .rbp, .r13, .r14], reg s2.data r = reg s1.data r := fun r hr ↦ W2.regs (r, .reg r) (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl | rfl | rfl <;> simp [toD2])
  have r12 : reg s2.data .r12 = P.rwP := (W2.regs (.r12, .load 0 32 8) (by simp [toD2])).trans ((ev_loadV (by rw [← of_eq c 16]; exact w16)).trans (by simp))
  refine A2.addScalar hadd hSi he (h0.trans (W1.reach.trans W2.reach)) draw_calls.1 ((W2.regs (.rdi, .reg .rbx) (by simp [toD2])).trans bx1) ((W2.regs (.rsi, .ptr 0 272) (by simp [toD2])).trans (ev_ptrV 272)) (by decide) (by decide)
    (keepB (by decide) (by decide) Y2 z1) hgr (by omega) fun s3 σ3 pv3 A3 r3 Y3 h3 ↦ ?_
  -- The second.
  refine A3.go hp he [] [] (fun _ ↦ 0) (Host.addrOf (k + 1240)).toBitVec (dead := []) d3Run trivial trivial ap_nil trivial trivial trivial trivial trivial ⟨rfl, trivial⟩ ⟨ours0 rfl, trivial⟩ ⟨fun s4 W4 _ ↦ ?_, trivial⟩
  have A4 := W4.call he A3 (ours0 rfl) rfl rfl
  have Y4 : Stay c (P.blocks c (2 ^ (c.nv - r))) [(0, 16)] s3.data.dmem s4.data.dmem := stay_of he A3.run W4.lst (fun _ h ↦ h) (fun _ h ↦ h) fun _ _ _ _ ↦ ⟨id, heap0 rfl⟩
  have Y14 := (Y2.trans Y3).trans Y4
  have r4 : ∀ r ∈ [Reg64.rbx, .rbp, .r12, .r13], reg s4.data r = reg s3.data r := fun r hr ↦ W4.regs (r, .reg r) (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl | rfl | rfl <;> simp [toD3])
  have bx3 : reg s3.data .rbx = c.ps := (r3 .rbx rfl).trans ((r2 .rbx (by simp)).trans bx1)
  have b143 : reg s3.data .r14 = c.l + BitVec.ofNat 64 320 := (r3 .r14 rfl).trans ((r2 .r14 (by simp)).trans b14)
  have r15 : reg s4.data .r15 = c.X.it := (W4.regs (.r15, .load 0 64 8) (by simp [toD3])).trans ((ev_loadV (by rw [← of_eq c 48]; exact (Y2.trans Y3).fw rfl W1w.wordsB.inTask)).trans (by simp))
  refine A4.addScalar hadd hSi he (h3.trans W4.reach) draw_calls.2 ((W4.regs (.rdi, .reg .rbx) (by simp [toD3])).trans bx3) ((W4.regs (.rsi, .reg .r14) (by simp [toD3])).trans b143) (by decide) (by decide)
    (keepB (by decide) (by decide) Y14 z2) ((ProverAsm.Transcript.X64Tier.AddRoot.observed_ground _ _).trans hgr) (by rw [List.length_append, hzb]; omega) fun s5 σ5 pv5 A5 r5 Y5 h5 ↦ ?_
  have hgr5 : (sentRound x sp).ground = none := (ProverAsm.Transcript.X64Tier.AddRoot.observed_ground _ _).trans ((ProverAsm.Transcript.X64Tier.AddRoot.observed_ground _ _).trans hgr)
  -- The challenge is drawn.
  refine A5.roundTag hp he ((r5 .rbx rfl).trans ((r4 .rbx (by simp)).trans bx3)) hgr5 fun s6 A6 d6 i6 b6 r6 Y6 h6 ↦ ?_
  refine A6.duplex hdup he (h5.trans h6) d6 i6 (by decide) (by decide) hgr5 fun s7 A7 r7 Y7 z7 h7 ↦ ?_
  set ch := (sampled (sentRound x sp)).1 with hch
  have Y17 : Stay c (P.blocks c (2 ^ (c.nv - r))) drawR st.data.dmem s7.data.dmem := Y1.trans ((((Y14.trans Y5).trans Y6).mono (fun _ h ↦ h) (by decide)).trans (Y7.mono (fun _ h ↦ h) (by decide)))
  have W7 : RoundWords c P x.gamma r s7.data := H.words.stay Y17 (((((Y14.trans Y5).trans Y6)).fw rfl W1w.point.2.2 |> fun h ↦ Y7.fw rfl h))
  have l344 := W7.point.2.2
  have l328 := W7.point.1
  rw [FW, of_eq] at l344 l328
  have z7 : BytesAt s7.data.dmem (c.l + BitVec.ofNat 64 160) ch.toBytes := z7
  obtain ⟨c0, c1, c2⟩ := words_of1 z7
  rw [Prove.add_add_ofNat] at c0 c1 c2
  -- The point has room.
  refine A7.goW hp he [] (fun _ ↦ 0) (ro := []) (dead := []) d5Run trivial rfl trivial ap_nil trivial trivial trivial trivial ⟨frAl_ok he, trivial⟩ trivial ⟨ours0 rfl, ours0 rfl, trivial⟩ ⟨fun s8 _ W8 ↦ ?_, fun s8 A8 W8 ↦ ?_, trivial⟩
  · have hc : roomC.eval (VEnv s7.data c.dc [] [] fun _ ↦ 0) = false := W8.conds (roomC, false) (by simp [toD5])
    have hc : (!decide ((Sym.load 0 360 8).eval (VEnv s7.data c.dc [] [] fun _ ↦ 0) = (Sym.load 0 344 8).eval (VEnv s7.data c.dc [] [] fun _ ↦ 0))) = false := hc
    rw [ev_loadV l344, ev_loadV l328, Bool.not_eq_false', decide_eq_true_eq, ← BitVec.toNat_inj, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hc
    omega
  have hb : (P.ptP, 24 * c.nv) ∈ P.blocks c (2 ^ (c.nv - r)) := by simp [StepPtrs.blocks]
  have hsl : 24 * r + 24 ≤ 24 * c.nv := by omega
  have Y8 : Stay c (P.blocks c (2 ^ (c.nv - r))) [(0, 16), (272, 344)] s7.data.dmem s8.data.dmem := stay_of he A7.run W8.lst (fun _ h ↦ h) (fun _ h ↦ h) fun _ _ _ _ ↦ ⟨id, heap0 rfl⟩
  have rb8 : reg s8.data .rbx = BitVec.ofNat 64 r := (W8.regs (.rbx, .load 0 360 8) (by simp [toD5])).trans (ev_loadV l344)
  have n0 := W8.fw (o := 272) (v := .load 0 160 8) (by simp [toD5]) (ev_loadV c0)
  have n1 := W8.fw (o := 280) (v := .load 0 168 8) (by simp [toD5]) (ev_loadV c1)
  have n2 := W8.fw (o := 288) (v := .load 0 176 8) (by simp [toD5]) (ev_loadV c2)
  have l336 := Y8.fw rfl W7.point.2.1
  rw [FW, of_eq] at l336
  have hreg := (A8.run.block_reg he hb).sub (o := 24 * r) (k := 24) (by decide) hsl
  have hnwP : NoWrap P.ptP (24 * c.nv) := (A8.run.block_reg he hb).2.2.1
  refine A8.goW hp he [(P.ptP + BitVec.ofNat 64 (24 * r), 24)] (vals [P.ptP, BitVec.ofNat 64 r]) (ro := []) (dead := []) d6Run ⟨rfl, trivial⟩ rfl ⟨hreg, trivial⟩ (ap_one _ _) ⟨rb8, trivial⟩ ⟨l336, trivial⟩ ⟨?_, trivial⟩ trivial ⟨frAl_ok he, trivial⟩ trivial
    ⟨fun q hq ↦ .inr ⟨_, hb, inRange_sub (heap1 rfl rfl hq) hsl⟩, trivial⟩ ⟨fun s9 A9 W9 ↦ ?_, trivial⟩
  · show P.ptP + (BitVec.ofNat 64 r + BitVec.ofNat 64 r * BitVec.ofNat 64 2) * BitVec.ofNat 64 8 = (P.ptP + BitVec.ofNat 64 (24 * r)) + BitVec.ofInt 64 0
    rw [← BitVec.ofNat_mul, ← BitVec.ofNat_add, ← BitVec.ofNat_mul, show (r + r * 2) * 8 = 24 * r by omega]
    exact (BitVec.add_zero _).symm
  -- What stays to the end.
  have hst : ∀ b ∈ (P.inP, 98304) :: (P.suP, 24 * c.n) :: (P.pkP, 24 * 2 ^ c.P) :: (P.rwP, 96 * 2 ^ (c.nv - r)) :: c.mv.taken, b ∈ P.blocks c (2 ^ (c.nv - r)) := fun b h ↦ (StepPtrs.nodup_pt A8.run h).1
  have Y9 : Stay c ((P.inP, 98304) :: (P.suP, 24 * c.n) :: (P.pkP, 24 * 2 ^ c.P) :: (P.rwP, 96 * 2 ^ (c.nv - r)) :: c.mv.taken) [(0, 16), (360, 368)] s8.data.dmem s9.data.dmem := stay_of he A8.run W9.lst (fun _ h ↦ h) hst fun b h q hq ↦
    ⟨id, fun hT ↦ ProverX64V3Clmul.Runtime.not_inRange_of_apart (StepPtrs.nodup_pt A8.run h).2 (A8.run.block_reg he (hst b h)).2.2.1 hnwP (inRange_sub (heap1 rfl rfl hT) hsl) hq⟩
  have YY := ((Y17.trans (Y8.mono (fun _ h ↦ h) (by decide))).mono hst fun _ h ↦ h).trans (Y9.mono (fun _ h ↦ h) (by decide))
  have WW : RoundWords c P x.gamma (r + 1) s9.data := H.words.stay YY (by
    rw [FW, of_eq]
    have := W9.fw (o := 360) (v := .bin .add .W64 (.var 1) (.lit 1)) (by simp [toD6]) (x := BitVec.ofNat 64 (r + 1)) (show BitVec.ofNat 64 r + BitVec.ofNat 64 1 = _ from (BitVec.ofNat_add ..).symm)
    rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this)
  have hbase : (VEnv s8.data c.dc [(P.ptP + BitVec.ofNat 64 (24 * r), 24)] [] (vals [P.ptP, BitVec.ofNat 64 r])).base 1 = P.ptP + BitVec.ofNat 64 (24 * r) := Env.base_eq (n := 24) rfl
  have wr : ∀ {o o' v : Nat}, (1, o, Sym.load 0 o' 8) ∈ toD6.words → WordAt s8.data.dmem (c.l + BitVec.ofNat 64 o') 8 v → v < 2 ^ 64 → WordAt s9.data.dmem (P.ptP + BitVec.ofNat 64 (24 * r) + BitVec.ofNat 64 o) 8 v := fun {o o' v} hm h hv ↦ by
    have h' := W9.words _ hm
    rw [show (1, o, Sym.load 0 o' 8).1 = 1 from rfl, hbase, show ((Sym.load 0 o' 8).eval _) = _ from ev_loadV h, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hv] at h'
    exact h'
  have zc : BytesAt s9.data.dmem (P.ptP + BitVec.ofNat 64 (24 * r)) ch.toBytes := bytes_of3 (wr (o' := 272) (by simp [toD6]) (by simpa using n0) (BitVec.isLt _)) (wr (o' := 280) (by simp [toD6]) (by simpa using n1) (BitVec.isLt _))
    (wr (o' := 288) (by simp [toD6]) (by simpa using n2) (BitVec.isLt _))
  have hpt0 : EsAt s8.data.dmem P.ptP x.rs := (Y17.trans (Y8.mono (fun _ h ↦ h) (by decide))).blk hb (by rw [hrl]; omega) H.pointAt
  have hpt : EsAt s9.data.dmem P.ptP (x.rs ++ [ch]) := by
    refine ProverAsm.Bus.X64.FoldWindow.esAt_append (ProverAsm.Bus.X64.FoldWindow.esAt_keep hpt0 fun i hi ↦ ?_) ?_ ?_
    · rw [hrl] at hi
      unfold NoWrap at hnwP
      exact A8.run.block_keep he hb W9.lst (inRange_of_lt _ (by omega)) id fun hT ↦ not_part (o := 24 * r) (k := 24) (.inl hi) (by omega) (by omega) (heap1 rfl rfl hT)
    · rw [hrl]
      refine ⟨hreg.2.2.1, ?_⟩
      simpa using zc
    · rw [hrl, List.length_singleton]
      unfold NoWrap at hnwP ⊢
      omega
  have cr : ∀ r ∈ [Reg64.rbp, .r12, .r13, .r15], reg s9.data r = reg s4.data r := fun r hr ↦ by
    have hr' : calleeSaved r = true ∧ (r, Sym.reg r) ∈ (toD5 1264 true).regs ∧ (r, Sym.reg r) ∈ toD6.regs := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl <;> exact ⟨rfl, by simp [toD5], by simp [toD6]⟩
    exact (W9.regs _ hr'.2.2).trans ((W8.regs _ hr'.2.1).trans ((r7 r hr'.1).trans ((r6 r hr).trans (r5 r hr'.1))))
  have c14 : reg s9.data .r14 = c.of 144 := ((W9.regs (.r14, .reg .r14) (by simp [toD6])).trans ((W8.regs (.r14, .reg .r14) (by simp [toD5])).trans ((r7 .r14 rfl).trans b6))).trans (of_eq c 144).symm
  have z9 : EsAt s7.data.dmem (c.of 144) [ch] := by
    refine ⟨?_, by rw [of_eq]; simpa using z7⟩
    have h1 := he.l_ok.2
    have h2 := he.rsp_toNat.2.1
    rw [of_eq]
    unfold NoWrap
    rw [Sym.toNat_add_ofNat _ _ (by omega)]
    simp only [List.length_singleton]
    omega
  have hz : c.inputsT.toList.length = 4096 := by
    rw [Array.length_toList]
    exact (ProverAsm.Model.KeccakGkr.size_slotWeights ..).trans (by rw [show c.shape.slotLog = 6 from ProverAsm.Model.KeccakGkr.slotLog_shapeOf c.P]; norm_num)
  have hro : (x.rows (2 ^ (c.nv - r))).length = 4 * 2 ^ (c.nv - r) := by simp [StepState.rows, List.length_flatMap, Nat.mul_comm]
  exact cont s9 σ5 pv5 ch _ _ ⟨H.lt, A9.body, (cr .rbp (by simp)).trans ((r4 .rbp (by simp)).trans ((r3 .rbp rfl).trans ((r2 .rbp (by simp)).trans bp1))), (cr .r12 (by simp)).trans ((r4 .r12 (by simp)).trans ((r3 .r12 rfl).trans r12)),
    (cr .r13 (by simp)).trans ((r4 .r13 (by simp)).trans ((r3 .r13 rfl).trans ((r2 .r13 (by simp)).trans b13))), c14, (cr .r15 (by simp)).trans r15, WW, YY.fw rfl H.rows, Y9.es rfl (Y8.es rfl z9),
    YY.blk (b := (P.inP, 98304)) (by simp) (by rw [hz]) H.inputs, hpt, YY.blk (b := (P.rwP, 96 * 2 ^ (c.nv - r))) (by simp) (by rw [hro]; omega) H.rowsAt, YY.held (fun b hb ↦ by rcases List.mem_cons.mp hb with rfl | hb <;> [skip; rw [List.mem_singleton.mp hb]] <;> simp [Prove.OpenMoved.taken]) H.held, he.shape (Nat.le_of_lt H.lt) H.drive, openSteps_next H.drive⟩ A9.pc (h7.trans (W8.reach.trans W9.reach))

end

end

#guard_axioms AtL.roundTag
#guard_axioms RoundCut.draw

end ProverX64V3Clmul.KeccakGkr.OpenFn
