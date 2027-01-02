module

public import ProverX64V3Clmul.KeccakGkr.OpenFn.Round.SlotAlloc
import ProverAsm.Heavy

/-!
# From a round's challenge to the dispatch that folds the rows (x86-64)

After the challenge the code asks for the buffer of the new rows, half as many, puts the closure's captures and the job's view in the frame, and allocates the workers' slots (directives `1273` to `1407`).

- `NextHead`: the state at the dispatch's head;
- `RoundWords.keep`: the frame's words of a round, across what writes none of them;
- `DrawnCut.toHead`: from the challenge to the head, or to a refused allocation.
-/

namespace ProverX64V3Clmul.KeccakGkr.OpenFn

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime hiding Disp eq_add_of_inRange line_pos
open ProverAsm.Statement.TranscriptTier (Region VecHdr InRegions)
open ProverAsm.Statement.Bus (EsAt)
open ProverAsm.Model.KeccakGkr.Stage (OpenInput StepState)
open ProverX64V3Clmul.DispKit hiding eq_add_of_inRange inRange_of_lt
open ProverX64V3Clmul.KeccakGkr.Prove (drive eq_add_of_inRange inRange_of_lt)
open ProverX64V3Clmul.KeccakGkr.OpenOpen (code jumpTargets)
open ProverX64V3Clmul.KeccakGkr.ProveLayer.Round (ranOk_get decNat nat64)
open LeanVM.Parameters LeanVM.Protocol.Compile

set_option Elab.async false

@[expose] public section

/-! ## The states -/

/-- The run's blocks at the dispatch: the slots, the new rows, and those of the round. -/
def headBl (c : OCall) (P : StepPtrs) (r : Nat) (rwN sl : BitVec 64) : List Region := (sl, 128 * c.X.T) :: (rwN, 96 * 2 ^ (c.nv - (r + 1))) :: P.blocks c (2 ^ (c.nv - r))

/-- **At the dispatch that folds the rows** (directive 1407), after the challenge `ch` of round `r`. The new rows, half as many as the old, go to `rwN`; each of the `T` slots at `sl` is empty. The frame has the job's view and its closure's captures. -/
structure NextHead [Kraken.Labels] (c : OCall) (r : Nat) (lines : Nat → BitVec 64 × Nat) (P : StepPtrs) (x : StepState) (ch : E) (sp : Sponge) (pf : List UInt8) (pv : VecHdr) (σc : RtState) (rwN sl : BitVec 64) (pe ef : Nat) (m : MachineData) : Prop where
  lt : r < c.nv
  body : Body c lines (headBl c P r rwN sl) sp pf pv σc m
  rdi : reg m .rdi = sl
  rbx : reg m .rbx = BitVec.ofNat 64 c.X.T
  r13 : reg m .r13 = BitVec.ofNat 64 c.X.T
  r12 : reg m .r12 = BitVec.ofNat 64 (2 ^ (c.nv - (r + 1)))
  r15 : reg m .r15 = c.X.it
  rbp : reg m .rbp = BitVec.ofNat 64 ef
  sum : pe + ef = c.X.T
  al : sl.toNat % 128 = 0
  nz : rwN ≠ 0
  words : RoundWords c P x.gamma (r + 1) m
  view : FW c m 256 sl.toNat ∧ FW c m 264 1 ∧ FW c m 272 c.X.T ∧ FW c m 400 (c.of 256).toNat ∧ FW c m 408 (c.of 176).toNat
  wrap : FW c m 192 (c.of 424).toNat ∧ FW c m 424 (c.of 616).toNat ∧ FW c m 432 (c.of 496).toNat
  new : FW c m 496 rwN.toNat ∧ FW c m 504 1024 ∧ FW c m 512 (2 ^ (c.nv - (r + 1)))
  caps : FW c m 616 (c.of 624).toNat ∧ FW c m 624 (c.of 88).toNat ∧ FW c m 632 (c.of 144).toNat
  old : FW c m 88 (2 ^ (c.nv - r)) ∧ FW c m 96 P.rwP.toNat ∧ FW c m 104 (2 ^ (c.nv - r))
  kept : FW c m 8 (2 ^ (c.nv - r)) ∧ FW c m 16 rwN.toNat ∧ FW c m 80 pe ∧ FW c m 600 c.X.T
  chal : EsAt m.dmem (c.of 144) [ch]
  inputs : EsAt m.dmem P.inP c.inputsT.toList
  pointAt : EsAt m.dmem P.ptP (x.rs ++ [ch])
  rowsAt : EsAt m.dmem P.rwP (x.rows (2 ^ (c.nv - r)))
  zero : ∀ w < c.X.T, WordAt m.dmem (sl + BitVec.ofNat 64 (128 * w)) 8 0
  held : HeldAs c c.tabs m
  shape : Shaped (2 ^ (c.nv - r)) x.st
  drive : drive (c.input.openSteps (r + 1)) c.sp c.pf = some (nextStep x ch, sp, pf)

/-- The offsets of a round's words, the challenge's weight aside. -/
def rwOff : List Nat := [360, 792, 656, 664, 784, 48, 112, 464, 544, 608, 672, 40, 136, 128, 488, 392, 648, 352, 120, 776, 328, 336, 344, 576, 584, 680, 688, 712, 720]

/-! ## The walks' ends -/

abbrev hfS : Sym := .bin .shr .W64 (.reg .r13) (.lit 1)
abbrev h32S : Sym := .bin .shl .W64 hfS (.lit 5)
abbrev bsS : Sym := .bin .add .W64 h32S (.bin .mul .W64 h32S (.lit 2))
abbrev hzC : SBool := .cmp .eq .W64 (.bin .and .W64 hfS hfS) (.lit 0)
def toNd : To where
  stop := .at 1290
  conds := [(hzC, true)]
  fr := [(0, 840)]
def toNa : To where
  stop := .call "malloc" 1289
  rsp := 8
  regs := [(.rdi, bsS), (.r12, hfS), (.rbp, .reg .rbp), (.r15, .reg .r15)]
  words := [(0, 648, .reg .r14), (0, 640, .ptr 0 104), (0, 24, .reg .r13), (0, 120, .reg .r13), (0, 112, .reg .r12), (0, 104, .reg .r13)]
  fr := [(24, 32), (104, 128), (640, 656)]

abbrev raxC : SBool := .cmp .eq .W64 (.bin .and .W64 (.reg .rax) (.reg .rax)) (.lit 0)
def toNn : To where
  stop := .call hErrL 3780
  rsp := 8
  conds := [(raxC, true)]
  fr := [(0, 840)]
def toNb : To where
  stop := .at 1316
  regs := same [.r12, .r15]
  words := [(0, 208, .ptr 0 440), (0, 448, .ptr 0 512), (0, 440, .ptr 0 632), (0, 528, .reg .r12), (0, 520, .lit 1024), (0, 512, .reg .rax), (0, 32, .reg .rax), (0, 632, .reg .rbp)]
  fr := [(32, 40), (192, 216), (440, 456), (512, 536), (632, 640)]

def toNc : To where
  stop := .at 1407
  regs := same [.rdi, .rbx, .rbp, .r12, .r13, .r15]
  words := [(0, 424, .ptr 0 192), (0, 416, .ptr 0 272), (0, 288, .reg .rbx), (0, 280, .lit 1), (0, 272, .reg .rdi)]
  fr := [(272, 296), (416, 432)]

/-- What the stretch writes of the frame. -/
abbrev headR : List (Nat × Nat) := [(0, 16), (24, 40), (96, 128), (192, 216), (272, 296), (416, 432), (440, 456), (512, 536), (616, 624), (632, 656)]

end

public section

theorem naRun : ∃ lv, run code jumpTargets [1290] 1273 (vS [8] [1] [(.rsp, .ptr 0 16)] [⟨1, 0, 8, .label "malloc"⟩] [] [(.label "malloc@GOTPCREL", 1, 0)]) = some lv ∧ lv.all (fun lf ↦ deadLf [] lf || [toNd, toNa].any (·.ok lf)) = true := ranOk_get (by heavy_decide)
theorem nnRun : ∃ lv, run code jumpTargets [1290, 1316] 1289 (vS [] [] [(.rsp, .ptr 0 16), (.rax, .lit 0)] []) = some lv ∧ lv.all (fun lf ↦ deadLf [] lf || [toErr 3780 8].any (·.ok lf)) = true := ranOk_get (by heavy_decide)
theorem nbRun : ∃ lv, run code jumpTargets [1290, 1316] 1289 (vS [] [] [(.rsp, .ptr 0 16)] [] [] []) = some lv ∧ lv.all (fun lf ↦ deadLf [] lf || [toNn, toNb].any (·.ok lf)) = true := ranOk_get (by heavy_decide)
theorem ncRun : ∃ lv, run code jumpTargets [1407] 1399 (withB [frAl] (withV [] (vS [] [] [(.rsp, .ptr 0 16)] [] [] []))) = some lv ∧ lv.all (fun lf ↦ deadLf [] lf || [toNc].any (·.ok lf)) = true := ranOk_get (by heavy_decide)
theorem next_rows_site : (1288, some "malloc@GOTPCREL") ∈ callsIn openCode 0 openCode.length := by decide +kernel

/-- The ranges may grow: each is inside one of the larger. -/
theorem Stay.widen {c : OCall} {bl : List Region} {dr dr' : List (Nat × Nat)} {d d' : DataMem} (h : Stay c bl dr d d') (hd : ∀ x ∈ dr, ∃ y ∈ dr', y.1 ≤ x.1 ∧ x.2 ≤ y.2) : Stay c bl dr' d d' :=
  ⟨fun j hj ho ↦ h.fr j hj fun x hx hin ↦ by
    obtain ⟨y, hy, h1, h2⟩ := hd x hx
    exact ho y hy ⟨Nat.le_trans h1 hin.1, Nat.lt_of_lt_of_le hin.2 h2⟩, h.bl⟩

/-- **The words of a round stay** across what writes none of them. -/
theorem RoundWords.keep [Kraken.Labels] {c : OCall} {P : StepPtrs} {g : E} {r : Nat} {bl : List Region} {dr : List (Nat × Nat)} {m m' : MachineData} (h : RoundWords c P g r m) (Y : Stay c bl dr m.dmem m'.dmem)
    (ho : ((rwOff.all fun o ↦ okF dr o 8) && okF dr 736 24) = true) : RoundWords c P g r m' := by
  rw [Bool.and_eq_true, List.all_eq_true] at ho
  have t : ∀ {o v : Nat}, o ∈ rwOff → FW c m o v → FW c m' o v := fun hm hw ↦ Y.fw (ho.1 _ hm) hw
  obtain ⟨⟨a1, a2, a3, a4, a5⟩, ⟨b1, b2, b3, b4, b5, b6, b7⟩, ⟨c1, c2, c3, c4⟩, ⟨d1, d2, d3⟩, e1, e2, ⟨f1, f2, f3⟩, ⟨g1, g2⟩, ⟨h1, h2⟩, i1, i2⟩ := h
  exact ⟨⟨t (by decide) a1, t (by decide) a2, t (by decide) a3, t (by decide) a4, t (by decide) a5⟩, ⟨t (by decide) b1, t (by decide) b2, t (by decide) b3, t (by decide) b4, t (by decide) b5, Y.es ho.2 b6, t (by decide) b7⟩,
    ⟨t (by decide) c1, t (by decide) c2, t (by decide) c3, t (by decide) c4⟩, ⟨t (by decide) d1, t (by decide) d2, t (by decide) d3⟩, t (by decide) e1, t (by decide) e2, ⟨t (by decide) f1, t (by decide) f2, t (by decide) f3⟩,
    ⟨t (by decide) g1, t (by decide) g2⟩, ⟨t (by decide) h1, t (by decide) h2⟩, t (by decide) i1, t (by decide) i2⟩

section
variable [Host] {k S r : Nat} {c : OCall} {lines : Nat → BitVec 64 × Nat} {sp : Sponge} {pf : List UInt8} {pv : VecHdr} {σ : RtState} {s st : MachineState} {A : MachineState → Prop} {P : StepPtrs} {x : StepState} {ch : E}

/-- **From the challenge to the dispatch's head.** -/
theorem DrawnCut.toHead (L : Lib c S) (hp : Placed openCode k) (he : OEntry c) (hT : 128 * c.X.T < 2 ^ 63) (H : DrawnCut c r lines P x ch sp pf pv σ st.data) (hpc : st.pc = Host.addrOf (k + 1273)) (h0 : Reaches s st)
    (cont : ∀ st' σ' rwN sl pe ef, NextHead c r lines P x ch sp pf pv σ' rwN sl pe ef st'.data → st'.pc = Host.addrOf (k + 1407) → Reaches s st' → Eventually (step1 Host.exe) (OutL k s A) st') : Eventually (step1 Host.exe) (OutL k s A) st := by
  have hlt := H.lt
  have A0 := H.body.atL hpc
  set h := 2 ^ (c.nv - (r + 1)) with hh
  have h1 : 1 ≤ h := Nat.one_le_two_pow
  have hn : 2 ^ (c.nv - r) = 2 * h := by rw [hh, show c.nv - r = c.nv - (r + 1) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
  have hnw : 96 * (2 * h) ≤ 2 ^ 64 := by
    have := (A0.run.block_reg he (b := (P.rwP, 96 * 2 ^ (c.nv - r))) (by simp [StepPtrs.blocks])).2.2.1
    rw [hn] at this
    unfold NoWrap at this
    omega
  have hxl : (x.rows (2 ^ (c.nv - r))).length * 24 ≤ 96 * 2 ^ (c.nv - r) := by
    have : (x.rows (2 ^ (c.nv - r))).length = 4 * 2 ^ (c.nv - r) := by simp [StepState.rows, Nat.mul_comm]
    omega
  have hrl : (x.rs ++ [ch]).length = r + 1 := ProverAsm.Model.KeccakGkr.Stage.openSteps_length H.drive
  have hz : c.inputsT.toList.length = 4096 := by
    rw [Array.length_toList]
    exact (ProverAsm.Model.KeccakGkr.size_slotWeights ..).trans (by rw [show c.shape.slotLog = 6 from ProverAsm.Model.KeccakGkr.slotLog_shapeOf c.P]; norm_num)
  -- The captures; the new rows' buffer.
  obtain ⟨g1, g2⟩ := A0.got he (f := "malloc") (by decide)
  have b13 : reg st.data .r13 = BitVec.ofNat 64 (2 * h) := by rw [H.r13, hn]
  have ehf : ∀ {rs : List (BitVec 64 × Nat)} {ro : List Nat} {vs : Nat → BitVec 64} {ret : BitVec 64}, hfS.eval (VEnv st.data c.dc rs ro vs ret) = BitVec.ofNat 64 h := by
    intro rs ro vs ret
    show BinOp.apply .shr .W64 (reg st.data .r13) (BitVec.ofNat 64 1) = _
    rw [b13, ProverX64V3Clmul.Trace.shr_apply (by omega) 1 (by decide)]
    exact congrArg _ (by omega)
  have ebs : ∀ {rs : List (BitVec 64 × Nat)} {ro : List Nat} {vs : Nat → BitVec 64} {ret : BitVec 64}, bsS.eval (VEnv st.data c.dc rs ro vs ret) = BitVec.ofNat 64 (96 * h) := by
    intro rs ro vs ret
    show BinOp.apply .shl .W64 (hfS.eval _) (BitVec.ofNat 64 5) + BinOp.apply .shl .W64 (hfS.eval _) (BitVec.ofNat 64 5) * BitVec.ofNat 64 2 = _
    rw [ehf, ProverX64V3Clmul.Trace.shl_apply _ 5 (by decide), ← BitVec.ofNat_mul, ← BitVec.ofNat_add]
    exact congrArg _ (by omega)
  refine A0.go hp he [(gotAddr "malloc", 8)] [1] (fun _ ↦ 0) (Host.addrOf (k + 1289)).toBitVec (dead := []) naRun ⟨rfl, trivial⟩ ⟨g1, trivial⟩ (ap_ro (by simp)) trivial ⟨by exact g2, trivial⟩ trivial
    ⟨got_al (r := 1) (n := 8) "malloc" rfl rfl, trivial⟩ trivial ⟨trivial, rfl, trivial⟩ ⟨ours0 rfl, ours0 rfl, trivial⟩ ⟨fun s1 W1 _ ↦ ?_, fun s1 W1 _ ↦ ?_, trivial⟩
  · have hc : decide (hfS.eval _ &&& hfS.eval _ = BitVec.ofNat 64 0) = true := W1.conds (hzC, true) (by simp [toNd])
    rw [ehf, BitVec.and_self, decNat (by omega) (by decide), decide_eq_true_eq] at hc
    omega
  have A1 := W1.call he A0 (ours0 rfl) rfl rfl
  have Y1 : Stay c (P.blocks c (2 ^ (c.nv - r))) [(0, 16), (24, 32), (104, 128), (640, 656)] st.data.dmem s1.data.dmem := stay_of he A0.run W1.lst (fun _ h ↦ h) (fun _ h ↦ h) fun _ _ _ _ ↦ ⟨id, heap0 rfl⟩
  have f1 : ∀ {o : Nat} {v : Sym} {y : BitVec 64}, (0, o + 16, v) ∈ toNa.words → v.eval _ = y → FW c s1.data o y.toNat := fun {o v y} hm hy ↦ by rw [FW, of_eq]; exact W1.fw hm hy
  have a1 : FW c s1.data 8 (2 ^ (c.nv - r)) := by have := f1 (o := 8) (v := .reg .r13) (by simp [toNa]) b13; rwa [nat64 (by omega), ← hn] at this
  have a2 : FW c s1.data 88 (2 ^ (c.nv - r)) := by have := f1 (o := 88) (v := .reg .r13) (by simp [toNa]) b13; rwa [nat64 (by omega), ← hn] at this
  have a3 : FW c s1.data 104 (2 ^ (c.nv - r)) := by have := f1 (o := 104) (v := .reg .r13) (by simp [toNa]) b13; rwa [nat64 (by omega), ← hn] at this
  have a4 : FW c s1.data 96 P.rwP.toNat := f1 (v := .reg .r12) (by simp [toNa]) H.r12
  have a5 : FW c s1.data 624 (c.of 88).toNat := f1 (v := .ptr 0 104) (by simp [toNa]) ((ev_ptrV 104).trans (of_eq c 88).symm)
  have a6 : FW c s1.data 632 (c.of 144).toNat := f1 (v := .reg .r14) (by simp [toNa]) H.r14
  refine A1.malloc L hp he (h0.trans W1.reach) (n := 96 * h) (by rw [(W1.regs (.rdi, bsS) (by simp [toNa])).trans ebs, nat64 (by omega)]) (by omega) next_rows_site (v := 8) (by decide) nnRun fun s2 σ2 A2 hne K2 _ _ r2 ↦ ?_
  have Y2 : Stay c (P.blocks c (2 ^ (c.nv - r))) [(0, 16)] s1.data.dmem s2.data.dmem := stay_of he A1.run K2.lst (fun _ h ↦ h) (fun _ h ↦ h) fun _ _ _ _ ↦ ⟨id, id⟩
  have c12 : reg s2.data .r12 = BitVec.ofNat 64 h := (K2.regs .r12 rfl).trans ((W1.regs (.r12, hfS) (by simp [toNa])).trans ehf)
  have cbp : reg s2.data .rbp = c.of 624 := (K2.regs .rbp rfl).trans ((W1.regs (.rbp, .reg .rbp) (by simp [toNa])).trans H.rbp)
  have c15 : reg s2.data .r15 = c.X.it := (K2.regs .r15 rfl).trans ((W1.regs (.r15, .reg .r15) (by simp [toNa])).trans H.r15)
  -- The result's view.
  refine A2.go hp he [] [] (fun _ ↦ 0) (Host.addrOf (k + 3780)).toBitVec (dead := []) nbRun trivial trivial ap_nil trivial trivial trivial trivial trivial ⟨rfl, trivial, trivial⟩ ⟨ours0 rfl, ours0 rfl, trivial⟩ ⟨fun s3 W3 _ ↦ ?_, fun s3 W3 B3 ↦ ?_, trivial⟩
  · have hc : decide (reg s2.data .rax &&& reg s2.data .rax = BitVec.ofNat 64 0) = true := W3.conds (raxC, true) (by simp [toNn])
    rw [BitVec.and_self, decide_eq_true_eq] at hc
    exact absurd hc hne
  have A3 : AtL k c lines _ sp pf pv σ2 1316 s3 := ⟨B3, W3.stop⟩
  set rwN := reg s2.data .rax with hrwN
  have Y3 : Stay c (P.blocks c (2 ^ (c.nv - r))) [(0, 16), (32, 40), (192, 216), (440, 456), (512, 536), (632, 640)] s2.data.dmem s3.data.dmem := stay_of he A2.run W3.lst (fun _ h ↦ h) (fun _ h ↦ List.mem_cons_of_mem _ h) fun _ _ _ _ ↦ ⟨id, heap0 rfl⟩
  have f3 : ∀ {o : Nat} {v : Sym} {y : BitVec 64}, (0, o + 16, v) ∈ toNb.words → v.eval _ = y → FW c s3.data o y.toNat := fun {o v y} hm hy ↦ by rw [FW, of_eq]; exact W3.fw hm hy
  have b1 : FW c s3.data 192 (c.of 424).toNat := f3 (v := .ptr 0 440) (by simp [toNb]) ((ev_ptrV 440).trans (of_eq c 424).symm)
  have b2 : FW c s3.data 432 (c.of 496).toNat := f3 (v := .ptr 0 512) (by simp [toNb]) ((ev_ptrV 512).trans (of_eq c 496).symm)
  have b3 : FW c s3.data 424 (c.of 616).toNat := f3 (v := .ptr 0 632) (by simp [toNb]) ((ev_ptrV 632).trans (of_eq c 616).symm)
  have b4 : FW c s3.data 512 h := by have := f3 (o := 512) (v := .reg .r12) (by simp [toNb]) c12; rwa [nat64 (by omega)] at this
  have b5 : FW c s3.data 504 1024 := f3 (v := .lit 1024) (y := 1024#64) (by simp [toNb]) rfl
  have b6 : FW c s3.data 496 rwN.toNat := f3 (v := .reg .rax) (by simp [toNb]) rfl
  have b7 : FW c s3.data 16 rwN.toNat := f3 (v := .reg .rax) (by simp [toNb]) rfl
  have b8 : FW c s3.data 616 (c.of 624).toNat := f3 (v := .reg .rbp) (by simp [toNb]) cbp
  have Y13 : Stay c (P.blocks c (2 ^ (c.nv - r))) headR st.data.dmem s3.data.dmem := (Y1.widen (by decide)).trans ((Y2.widen (by decide)).trans (Y3.widen (by decide)))
  have R3 : RoundWords c P x.gamma (r + 1) s3.data := H.words.keep Y13 (by decide)
  -- The slots.
  refine next_slots L hp he hT (r2.trans W3.reach) A3 R3.lim R3.wordsD.lim fun s4 σ4 sl pe ef A4 hsum hal di4 bx4 b134 bp4 k4 e1 e2 Y4' z4 r4 ↦ ?_
  have Y4 := Y4'.mono (bl' := P.blocks c (2 ^ (c.nv - r))) (fun _ h ↦ List.mem_cons_of_mem _ h) fun _ h ↦ h
  refine A4.goW hp he [] (fun _ ↦ 0) (ro := []) (dead := []) ncRun trivial rfl trivial ap_nil trivial trivial trivial trivial ⟨frAl_ok he, trivial⟩ trivial ⟨ours0 rfl, trivial⟩ ⟨fun s5 A5 W5 ↦ ?_, trivial⟩
  have Y5' : Stay c ((sl, 128 * c.X.T) :: P.blocks c (2 ^ (c.nv - r))) [(0, 16), (272, 296), (416, 432)] s4.data.dmem s5.data.dmem := stay_of he A4.run W5.lst (fun _ h ↦ h) (fun b hb ↦ by
    rcases List.mem_cons.mp hb with rfl | hb
    · exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hb)) fun _ _ _ _ ↦ ⟨id, heap0 rfl⟩
  have Y5 := Y5'.mono (bl' := P.blocks c (2 ^ (c.nv - r))) (fun _ h ↦ List.mem_cons_of_mem _ h) fun _ h ↦ h
  have f5 : ∀ {o : Nat} {v : Sym} {y : BitVec 64}, (0, o + 16, v) ∈ toNc.words → v.eval _ = y → FW c s5.data o y.toNat := fun {o v y} hm hy ↦ by rw [FW, of_eq]; exact W5.fw hm hy
  have YY : Stay c (P.blocks c (2 ^ (c.nv - r))) headR st.data.dmem s5.data.dmem := Y13.trans ((Y4.widen (by decide)).trans (Y5.widen (by decide)))
  have t3 : ∀ {o v : Nat}, okF [(0, 16), (96, 104), (272, 280), (616, 624)] o 8 = true → okF [(0, 16), (272, 296), (416, 432)] o 8 = true → FW c s3.data o v → FW c s5.data o v := fun h1 h2 hw ↦ Y5.fw h2 (Y4.fw h1 hw)
  have t1 : ∀ {o v : Nat}, okF [(0, 16)] o 8 = true → okF [(0, 16), (32, 40), (192, 216), (440, 456), (512, 536), (632, 640)] o 8 = true → okF [(0, 16), (96, 104), (272, 280), (616, 624)] o 8 = true → okF [(0, 16), (272, 296), (416, 432)] o 8 = true →
      FW c s1.data o v → FW c s5.data o v := fun h1 h2 h3 h4 hw ↦ t3 h3 h4 (Y3.fw h2 (Y2.fw h1 hw))
  have k5 : ∀ r ∈ [Reg64.rdi, .rbx, .rbp, .r12, .r13, .r15], reg s5.data r = reg s4.data r := fun r hr ↦ W5.regs (r, .reg r) (List.mem_map.mpr ⟨r, hr, rfl⟩)
  have v3 : FW c s5.data 272 c.X.T := by have := f5 (o := 272) (v := .reg .rbx) (by simp [toNc]) bx4; rwa [nat64 (by omega)] at this
  refine cont s5 σ4 rwN sl pe ef ?_ A5.pc (r4.trans W5.reach)
  exact
    { lt := hlt
      body := A5.body
      rdi := (k5 _ (by simp)).trans di4
      rbx := (k5 _ (by simp)).trans bx4
      r13 := (k5 _ (by simp)).trans b134
      r12 := (k5 _ (by simp)).trans ((k4 _ (by simp)).trans ((W3.regs (.r12, .reg .r12) (by simp [toNb, same])).trans c12))
      r15 := (k5 _ (by simp)).trans ((k4 _ (by simp)).trans ((W3.regs (.r15, .reg .r15) (by simp [toNb, same])).trans c15))
      rbp := (k5 _ (by simp)).trans bp4
      sum := hsum
      al := hal
      nz := hne
      words := H.words.keep YY (by decide)
      view := ⟨f5 (v := .reg .rdi) (by simp [toNc]) di4, f5 (v := .lit 1) (y := 1#64) (by simp [toNc]) rfl, v3, f5 (v := .ptr 0 272) (by simp [toNc]) ((ev_ptrV 272).trans (of_eq c 256).symm), f5 (v := .ptr 0 192) (by simp [toNc]) ((ev_ptrV 192).trans (of_eq c 176).symm)⟩
      wrap := ⟨t3 rfl rfl b1, t3 rfl rfl b3, t3 rfl rfl b2⟩
      new := ⟨t3 rfl rfl b6, t3 rfl rfl b5, t3 rfl rfl b4⟩
      caps := ⟨t3 rfl rfl b8, t1 rfl rfl rfl rfl a5, t1 rfl rfl rfl rfl a6⟩
      old := ⟨t1 rfl rfl rfl rfl a2, t1 rfl rfl rfl rfl a4, t1 rfl rfl rfl rfl a3⟩
      kept := ⟨t1 rfl rfl rfl rfl a1, t3 rfl rfl b7, Y5.fw rfl e1, Y5.fw rfl e2⟩
      chal := YY.es rfl H.chal
      inputs := YY.blk (b := (P.inP, 98304)) (by simp [StepPtrs.blocks]) (by rw [hz]) H.inputs
      pointAt := YY.blk (b := (P.ptP, 24 * c.nv)) (by simp [StepPtrs.blocks]) (by rw [hrl]; show 24 * (r + 1) ≤ 24 * c.nv; omega) H.pointAt
      rowsAt := YY.blk (b := (P.rwP, 96 * 2 ^ (c.nv - r))) (by simp [StepPtrs.blocks]) (by omega) H.rowsAt
      zero := fun w hw ↦ (z4 w hw).of_agree fun u hu ↦ by
        rw [Prove.add_add_ofNat]
        exact Y5'.bl (sl, 128 * c.X.T) (List.mem_cons_self ..) _ (inRange_of_lt _ (by omega))
      held := YY.held tabs_blocks H.held
      shape := H.shape
      drive := H.drive }

end

end

#guard_axioms DrawnCut.toHead

end ProverX64V3Clmul.KeccakGkr.OpenFn
