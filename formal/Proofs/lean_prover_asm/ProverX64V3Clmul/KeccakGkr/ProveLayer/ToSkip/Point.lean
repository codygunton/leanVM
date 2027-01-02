module

public import ProverX64V3Clmul.KeccakGkr.ProveLayer.ToSkip.Kit
public import ProverX64V3Clmul.KeccakGkr.ProveLayer.ToSkip.FieldCalls
public import ProverX64V3Clmul.KeccakGkr.ProveLayer.ToSkip.Keep
public import ProverX64V3Clmul.KeccakGkr.ProveLayer.CutRow
public meta import ProverX64V3Clmul.KeccakGkr.ProveLayer.ToSkip.Kit
public import ProverAsm.Transcript.X64Tier.Draw
import ProverAsm.Transcript.X64Tier.AddRoot.Store
public meta import ProverX64V3Clmul.KeccakGkr.ProveLayer.SlotInit
import ProverAsm.Heavy

/-!
# `prove_layer` draws the layer's point (x86-64)

`point_run`: from the product polynomial sent (`ProductCut`, 1239) to the return of `mu_at` (`PointCut`, 1282): the challenge `t` is drawn, the point is `s = (t² + t + x⁶¹) / y`, and the 16 instance weights at `s` are in
the frame.

The draw is inlined: the code takes the waiting challenge of a grind, if there is one. None waits, so it stores `0` over `0` (`take_ground`) and calls `duplex`.
-/

namespace ProverX64V3Clmul.KeccakGkr.ProveLayer.ToSkip

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.KeccakGkr.ProverProveLayer
open ProverAsm.Runtime hiding Disp eq_add_of_inRange line_pos
open ProverAsm.Statement.TranscriptTier (Region VecHdr InRegions psSize DuplexSpec duplexSym ProverStateAt)
open ProverAsm.Contract.Prove.EntryImage (proveImageAll)
open ProverAsm.Bus.X64.LayoutTables (ESquareSpec eSquareLabel EMulSpec eMulLabel)
open ProverAsm.Model.KeccakGkr.Stage (LayerState)
open ProverAsm.Model.KeccakGkr.Callees (toF)
open ProverX64V3Clmul.DispKit hiding eq_add_of_inRange inRange_of_lt add_add_ofNat
open ProverAsm.Statement.Transcript (observed sampled)
open ProverAsm.Model.KeccakGkr.Stage (layerSent layerAt packLog)
open LeanVM.Prover LeanVM.Prover.KeccakGkr
open ProverX64V3Clmul.KeccakGkr.Prove (drive drive_bind eq_add_of_inRange inRange_of_lt add_add_ofNat)
open ProverX64V3Clmul.Runtime (wroteAt AllocAbort)
open ProverX64V3Clmul.Trace (writesIn get?_of_unwritten)
open Layer.MuAt (muAtLabel muFrame)
open ProverX64V3Clmul.Field.Powers (powersFrame)
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open ProverX64V3Clmul.KeccakGkr.Rows (LayerArgs lf)

set_option Elab.async false

@[expose] public section

/-- Before the grind's challenge is taken: region `1` its tag, which is `0`. -/
def gdS : SState := (init [74480, 8] [(.rsp, .ptr 0 16), (.r15, .ptr 1 0)]).withKnownBytes 1 0 8 (.lit 0)

/-- The registers but RAX and RSP. -/
abbrev keptG : List Reg64 := [.rbx, .rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14]

/-- The tag is taken, at directive `j`. -/
def okG (j : Nat) (l : Leaf) : Bool :=
  decide (l.stop = .at j) && decide (l.S.mem = [⟨1, 0, 8, .lit 0⟩]) && decide (l.S.reg .rsp = some (.ptr 0 16)) && decide (l.S.reg .r15 = some (.ptr 1 0)) && decide (l.S.reg .rax = some (.lit 0)) &&
    keepR keptG l.S && writesIn [1] l.S

/-- At `duplex`. -/
def toDuplex : To where
  stop := .call duplexSym 1252
  rsp := 8
  regs := [(.rdi, .ptr 0 (.ofNat 2384)), (.rsi, .reg .r15), (.r14, .reg .r14), (.r15, .reg .r15)]

/-- At `E::square`: `t` in its argument. -/
def toSquare : To where
  stop := .call eSquareLabel 1261
  rsp := 8
  regs := [(.rdi, .ptr 0 (.ofNat 11472)), (.rsi, .ptr 0 (.ofNat 49872)), (.rbx, .load 0 2384 8), (.r14, .reg .r14)]
  words := [(0, 49872, .load 0 2384 8), (0, 49880, .load 0 2392 8), (0, 49888, .load 0 2400 8), (0, 48, .load 0 2392 8), (0, 56, .load 0 2400 8)]
  fr := [(48, 64), (49872, 49896)]

abbrev ptXor (a b : Sym) : Sym := .bin .xor .W64 a b

/-- At `<E as Mul>::mul`: `t² + t + x⁶¹`. -/
def toMul : To where
  stop := .call eMulLabel 1272
  rsp := 8
  regs := [(.rdi, .ptr 0 (.ofNat 2416)), (.rsi, .ptr 0 (.ofNat 11472)), (.rdx, .label ".Lanon.94652743c5a109e45c8ff487e7f2c5e1.199"), (.r14, .reg .r14)]
  words := [(0, 11472, ptXor (.lit 2305843009213693952) (ptXor (.reg .rbx) (.load 0 11472 8))), (0, 11480, ptXor (.load 0 48 8) (.load 0 11480 8)), (0, 11488, ptXor (.load 0 56 8) (.load 0 11488 8))]
  fr := [(11472, 11496)]

/-- At `mu_at`: the point. -/
def toMu : To where
  stop := .call muAtLabel 1282
  rsp := 8
  regs := [(.rdi, .ptr 0 (.ofNat 11472)), (.rsi, .ptr 0 (.ofNat 49872)), (.r15, .load 0 2416 8), (.r12, .load 0 2424 8), (.rbx, .load 0 2432 8), (.r14, .reg .r14)]
  words := [(0, 49872, .load 0 2416 8), (0, 49880, .load 0 2424 8), (0, 49888, .load 0 2432 8), (0, 48, .load 0 2416 8), (0, 56, .load 0 2424 8)]
  fr := [(48, 64), (49872, 49896)]

/-- The states of the four walks. -/
abbrev s1241 : SState := fS [] [(.rax, .lit 0)] (al16 [2368]) [] []
abbrev s1252 : SState := fS [] [] (al16 [32, 2368]) [] []
abbrev s1261 : SState := fS [] [] (al16 [32, 11456]) [] []
abbrev s1272 : SState := fS [] [] (al16 [32, 2400, 49856]) [] []

end

public section

sym_walk kGd := run code jumpTargets [1241] 1239 gdS
sym_walk k1241 := run code jumpTargets [] 1241 s1241
sym_walk k1252 := run code jumpTargets [] 1252 s1252
sym_walk k1261 := run code jumpTargets [] 1261 s1261
sym_walk k1272 := run code jumpTargets [] 1272 s1272

theorem gd_run : ∃ lv, run code jumpTargets [1241] 1239 gdS = some lv ∧ lv.all (okG 1241) = true := ⟨_, kGd, by heavy_decide⟩
theorem w1241 : ∃ lv, run code jumpTargets [] 1241 s1241 = some lv ∧ lv.all (fun lf ↦ [toDuplex].any (·.ok lf)) = true := ⟨_, k1241, by heavy_decide⟩
theorem w1252 : ∃ lv, run code jumpTargets [] 1252 s1252 = some lv ∧ lv.all (fun lf ↦ [toSquare].any (·.ok lf)) = true := ⟨_, k1252, by heavy_decide⟩
theorem w1261 : ∃ lv, run code jumpTargets [] 1261 s1261 = some lv ∧ lv.all (fun lf ↦ [toMul].any (·.ok lf)) = true := ⟨_, k1261, by heavy_decide⟩
theorem w1272 : ∃ lv, run code jumpTargets [] 1272 s1272 = some lv ∧ lv.all (fun lf ↦ [toMu].any (·.ok lf)) = true := ⟨_, k1272, by heavy_decide⟩

section
variable [Host] {k : Nat} {c : LCall} {lines : Nat → BitVec 64 × Nat} {bl : List Region} {sp' : Sponge} {pf' : List UInt8} {pv : VecHdr} {σc : RtState} {st : MachineState}

/-- **The tag of a grind's challenge is taken** by the code from `i` to `j`: it is `0`, and `0` is stored over it. -/
theorem take_ground {i j : Nat} (hrun : ∃ lv, run code jumpTargets [j] i gdS = some lv ∧ lv.all (okG j) = true) (hp : Placed code k) (he : LEntry c) (h : AtL k c lines bl sp' pf' pv σc i st) (h15 : reg st.data .r15 = c.ps) (hgr : sp'.ground = none) {Q : MachineState → Prop}
    (cont : ∀ st', AtL k c lines bl sp' pf' pv σc j st' → st'.data.dmem = st.data.dmem → (∀ r ∈ .r15 :: keptG, reg st'.data r = reg st.data r) → reg st'.data .rax = 0 → Eventually (step1 Host.exe) Q st') :
    Eventually (step1 Host.exe) Q st := by
  have tag := ProverAsm.Transcript.X64Tier.FsAt.tag_zero h.run.ps.1 hgr
  have hnw : NoWrap c.ps 8 := Nat.le_trans (Nat.add_le_add_left (by decide) _) he.psNoWrap
  have hsub : ∀ q, InRange c.ps 8 q → InRange c.ps psSize q := fun q hq ↦ Nat.lt_of_lt_of_le hq (by decide)
  have hst : ∀ q, InRange c.l 74480 q → scratchRet c.m0 c.N q := fun q hq ↦ he.stk_ret (he.frameOk.1.frame_stk hq)
  have hwf : (LEnv st.data c.dc [(c.ps, 8)] [] 0).WFRo := by
    refine ProverAsm.Commit.X64.wfro_of (fun x hx ↦ ?_) (fun x hx ↦ ?_) ?_
    · rcases List.mem_cons.mp hx with rfl | hx
      · exact he.frameOk.1.frame_nw
      · rw [List.mem_singleton.mp hx]; exact hnw
    · rcases List.mem_cons.mp hx with rfl | hx
      · exact fun t ht ↦ h.run.stackMapped he (hst _ (inRange_of_lt _ ht))
      · rw [List.mem_singleton.mp hx]
        exact fun t ht ↦ by
          show (st.data.dmem.get? (c.ps + BitVec.ofNat 64 t)).isSome = true
          rw [tag t ht]; rfl
    · exact List.pairwise_cons.mpr ⟨fun x hx ↦ by
        rw [List.mem_singleton.mp hx]
        exact apartB (a := (c.l, 74480)) (b := (c.ps, 8)) he.frameOk.1.frame_nw hnw (Nat.succ_pos _) (Nat.succ_pos _) fun q h1 h2 ↦ h.run.obj_ps he (.inl (hst q h1)) (.inl (hsub q h2)), List.pairwise_singleton _ _⟩
  have hb1 : (LEnv st.data c.dc [(c.ps, 8)] [] 0).base 1 = c.ps := Env.base_eq (n := 8) rfl
  have hp1 : c.ps = (LEnv st.data c.dc [(c.ps, 8)] [] 0).base 1 + BitVec.ofInt 64 0 := ((congrArg (· + BitVec.ofInt 64 0) hb1).trans (BitVec.add_zero _)).symm
  have hm1 : Match (LEnv st.data c.dc [(c.ps, 8)] [] 0) (init [74480, 8] [(.rsp, .ptr 0 16), (.r15, .ptr 1 0)]) st.data := by
    refine match_ofMachine_ro (ro := []) ?_ ?_ ?_ ?_ ?_
    · exact ⟨rfl, rfl, trivial⟩
    · exact ⟨h.rsp, h15.trans hp1, trivial⟩
    · trivial
    · trivial
    · trivial
  have hm0 : Match (LEnv st.data c.dc [(c.ps, 8)] [] 0) gdS st.data := by
    refine hm1.withKnownBytes fun i hi ↦ ?_
    show st.data.dmem.get? ((LEnv st.data c.dc [(c.ps, 8)] [] 0).base 1 + BitVec.ofNat 64 (0 + i)) = _
    rw [hb1, Nat.zero_add, tag i hi]
    simp [Sym.eval, Sym.byteOf]
  obtain ⟨lv, hw, hall⟩ := hrun
  refine walk_cases hp hw hwf (fun lf hlf ↦ ?_) h.pc hm0 fun lf hlf s1 ⟨hm, _, hpc⟩ ↦ ?_
  · have := List.all_eq_true.mp hall lf hlf
    simp only [okG, Bool.and_eq_true, decide_eq_true_eq] at this
    rw [this.1.1.1.1.1.1]; trivial
  have hl := List.all_eq_true.mp hall lf hlf
  simp only [okG, Bool.and_eq_true, decide_eq_true_eq] at hl
  obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := hl
  rw [h1] at hpc
  have kr := keepR_get h6 hm (m := st.data) fun _ ↦ rfl
  have hbs := hm.bytesAt_write (r := 1) (b := c.ps) (n := 8) (o := 0) (v := .lit 0) rfl (by decide) (ProverX64V3Clmul.Runtime.wroteAt_get (by rw [h2]; decide))
  have hmem : s1.data.dmem = st.data.dmem := by
    refine Std.ExtHashMap.ext_getElem? fun q ↦ ?_
    rw [← Std.ExtHashMap.get?_eq_getElem?, ← Std.ExtHashMap.get?_eq_getElem?]
    by_cases hq : InRange c.ps 8 q
    · obtain ⟨i, hi, rfl⟩ := eq_add_of_inRange hq
      rw [tag i hi]
      have := hbs i (by simpa using hi)
      rw [BitVec.add_zero] at this
      refine this.trans ?_
      simp [Sym.eval, Sym.byteOf]
    · exact get?_of_unwritten hm hwf h7 fun r hr b sz hb hin ↦ by
        rw [List.mem_singleton] at hr; subst hr; cases hb; exact hq hin
  have hbp : reg s1.data .rbp = reg st.data .rbp := kr .rbp (by simp)
  refine cont s1 ⟨⟨(hm.regs .rsp _ h3).trans rfl, hbp.trans h.rbp, hm.df.trans h.df, by rw [hmem]; exact h.saved, h.run.write he (by rw [hmem]; exact fun _ h ↦ h) (Wk := fun _ ↦ False) (fun _ _ ↦ by rw [hmem]) fun _ h ↦ h.elim⟩, hpc⟩ hmem
    (fun r hr ↦ ?_) (hm.regs .rax _ h5)
  rcases List.mem_cons.mp hr with rfl | hr
  · exact (hm.regs .r15 _ h4).trans (hp1.symm.trans h15.symm)
  · exact kr r hr

end

/-! ## The arithmetic of the point -/

theorem toF_add (x y : E) : toF (x + y) = ⟨(toF x).c0 ^^^ (toF y).c0, (toF x).c1 ^^^ (toF y).c1, (toF x).c2 ^^^ (toF y).c2⟩ := rfl

theorem toF_offset : toF keccakPointOffset = ⟨2305843009213693952#64, 0#64, 0#64⟩ := by
  have h : (toF keccakPointOffset).c0 = 2305843009213693952#64 ∧ (toF keccakPointOffset).c1 = 0#64 ∧ (toF keccakPointOffset).c2 = 0#64 := by decide +kernel
  show (⟨(toF keccakPointOffset).c0, (toF keccakPointOffset).c1, (toF keccakPointOffset).c2⟩ : ProverAsm.FieldE.F192) = _
  rw [h.1, h.2.1, h.2.2]

theorem ev_xor [Kraken.Labels] (a b : Sym) (env : Env) : (ptXor a b).eval env = a.eval env ^^^ b.eval env := by
  show BinOp.apply .xor .W64 _ _ = _
  simp [BinOp.apply]

/-- The limbs that the code makes are those of `t² + t + x⁶¹`. -/
theorem toF_num (t : E) : toF (t * t + t + keccakPointOffset) =
    ⟨2305843009213693952#64 ^^^ ((toF t).c0 ^^^ (toF (t * t)).c0), (toF t).c1 ^^^ (toF (t * t)).c1, (toF t).c2 ^^^ (toF (t * t)).c2⟩ := by
  rw [toF_add, toF_add, toF_offset]
  have e1 : ∀ x y w : BitVec 64, x ^^^ y ^^^ w = w ^^^ (y ^^^ x) := fun x y w ↦ by rw [BitVec.xor_comm, BitVec.xor_comm x y]
  have e2 : ∀ x y : BitVec 64, x ^^^ y ^^^ 0#64 = y ^^^ x := fun x y ↦ by rw [BitVec.xor_zero, BitVec.xor_comm]
  congr 1
  · exact e1 _ _ _
  · exact e2 _ _
  · exact e2 _ _

/-- **`1 / y`** is in the linked file. -/
theorem yInv_image : (".Lanon.94652743c5a109e45c8ff487e7f2c5e1.199", yInv.toBytes) ∈ proveImageAll.tables := by decide +kernel

/-- What the message leaves: no challenge of a grind waits. -/
theorem sendList_ground : ∀ (xs : List E) {sp sp' : Sponge} {pf pf' : List UInt8}, drive (LeanVM.Prover.Script.sendList xs) sp pf = some ((), sp', pf') → sp.ground = none → sp'.ground = none
  | [], _, _, _, _, h, hg => by cases h; exact hg
  | x :: xs, sp, _, _, _, h, hg => sendList_ground xs (sp := observed sp x) h ((ProverAsm.Transcript.X64Tier.AddRoot.observed_ground sp x).trans hg)

/-- **The specification draws the point.** -/
theorem drive_point [Kraken.Labels] {a : LayerArgs} {d : Nat} {sp : Sponge} {pf : List UInt8} (h : drive (layerSent a.word (packLog a.steps) d a.claim) a.sponge a.proof = some ((), sp, pf)) :
    drive (a.at_ d 0) a.sponge a.proof = some (⟨keccakLayerPoint (sampled sp).1, [], packStart (layerMasks a.word (packLog a.steps) (11 - d)) (keccakInstanceWeights (keccakLayerPoint (sampled sp).1)) a.claim.point⟩,
      (sampled sp).2, pf) := by
  show drive (layerAt a.word (packLog a.steps) d a.claim 0) _ _ = _
  unfold layerAt
  rw [drive_bind, h]
  rfl

section
variable [Host] {rt : Runtime} {S : Nat} {a : LayerArgs} {d : Nat} {m0 : MachineData} {lines : Nat → BitVec 64 × Nat} {P : Ptrs1} {sp : Sponge} {pf : List UInt8} {pv : VecHdr} {σc : RtState} {k Sq Sm Sw : Nat}
  {st : MachineState}

/-- The ranges of the frame that the piece keeps. -/
abbrev keptP : List (Nat × Nat) := (640, 648) :: (3800, 4928) :: commonR

/-- **The entry of `mu_at`**: `s` is made. -/
structure AtMu [Host] (k : Nat) (c : LCall) (lines : Nat → BitVec 64 × Nat) (P : Ptrs1) (sp : Sponge) (pf : List UInt8) (pv : VecHdr) (σc : RtState) (s : E) (ms : DataMem) (st : MachineState) : Prop
    extends PlCall k c lines P.blocks sp pf pv σc muAtLabel 1282 keptP P.blocks ms st where
  args : reg st.data .rdi = c.l + BitVec.ofNat 64 11472 ∧ reg st.data .rsi = c.l + BitVec.ofNat 64 49872
  sRegs : reg st.data .r15 = (toF s).c0 ∧ reg st.data .r12 = (toF s).c1 ∧ reg st.data .rbx = (toF s).c2
  r14 : reg st.data .r14 = P.packW
  arg : ElemAt st.data.dmem (c.l + BitVec.ofNat 64 49872) s
  low : LowAt st.data.dmem (lf c.m0 32) s

/-- **From the draw to `mu_at`** (1239 to its call before 1282). -/
theorem point_arg (hp : Placed Rows.layerCode k) (he : LEntry (a.call rt S m0)) (hdup : DuplexSpec) (hsq : ESquareSpec Sq) (hSq : Fits (a.call rt S m0) Sq) (hmul : EMulSpec Sm) (hSm : Fits (a.call rt S m0) Sm)
    (hgr : sp.ground = none) (hpc : st.pc = Host.addrOf (k + 1239)) (H : ProductCut rt S a d m0 lines P sp pf pv σc st.data) :
    Eventually (step1 Host.exe) (AtMu k (a.call rt S m0) lines P (sampled sp).2 pf pv σc (keccakLayerPoint (sampled sp).1) st.data.dmem) st := by
  have hlf : ∀ o, lf m0 o = (a.call rt S m0).l + BitVec.ofNat 64 (o + 16) := lf_eq (a.call rt S m0)
  generalize hc : a.call rt S m0 = c at *
  have hcm : c.m0 = m0 := by rw [← hc]; rfl
  have hcp : c.ps = reg m0 .rsi := by rw [← hc]; rfl
  have B := H.body
  have P0 : Pl k c lines P.blocks sp pf pv σc 1239 keptP P.blocks st.data.dmem st :=
    ⟨⟨⟨by rw [B.rsp, hlf], by rw [hcm]; exact B.rbp, B.df, by rw [hcm]; exact B.saved, hc ▸ B.run⟩, hpc⟩, fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩
  have hL : P.blocks ⊆ P.blocks := List.Subset.refl _
  have hN : ∀ q, BlB P.blocks q → ¬False ∧ ¬False := fun _ _ ↦ ⟨id, id⟩
  -- the waiting challenge: none
  refine take_ground gd_run hp he P0.toAtL (H.r15.trans hcp.symm) hgr fun s1 A1 e1 k1 a1 ↦ ?_
  have P1 : Pl k c lines P.blocks sp pf pv σc 1241 keptP P.blocks st.data.dmem s1 := ⟨A1, fun _ _ ↦ by rw [e1], fun _ _ ↦ by rw [e1]⟩
  refine A1.walk hp he (rs := []) (fun _ h ↦ absurd h List.not_mem_nil) (ret := (Host.addrOf (k + 1252)).toBitVec)
    (frame_match he A1.rsp (by decide) (fun p hp ↦ by rw [List.mem_singleton.mp hp]; exact a1) (fun _ h ↦ absurd h List.not_mem_nil) fun _ h ↦ absurd h List.not_mem_nil) (T := toDuplex) rfl w1241 rfl fun s2 W2 ↦ ?_
  have C2 := P1.toCall he (W2.call he A1 (fun q h ↦ (noHeap rfl h).elim) rfl rfl) W2.lst (by decide) hL fun q _ ↦ ⟨id, fun h ↦ noHeap rfl h⟩
  refine C2.run.duplex hdup he C2.rsp C2.df C2.pc (o := 2384) ((W2.regs _ (List.mem_cons_self ..)).trans (ev_ptr0 _))
    ((W2.regs (.rsi, .reg .r15) (by simp [toDuplex])).trans ((k1 .r15 (by simp)).trans (H.r15.trans hcp.symm))) (by decide) (by decide) hgr fun s3 pc3 sv3 R3 L3 b3 ↦ ?_
  have A3 := C2.toAtCall.back he pc3 sv3 L3 (fun q hq ↦ ps_stk he C2.run hq) R3
  have P3 := C2.step he A3 L3 (by decide) hL fun q ⟨b, hb, hq⟩ ↦ by
    have h' := (C2.run.block_off he hb hq).2.1
    exact ⟨fun ⟨b', hb', hq'⟩ ↦ h' (.inr ⟨b', List.mem_append_left _ (List.mem_append_left _ hb'), hq'⟩), fun hq' ↦ h' (.inl hq')⟩
  have r14a : reg s3.data .r14 = P.packW := (sv3 .r14 rfl).trans ((W2.regs (.r14, .reg .r14) (by simp [toDuplex])).trans ((k1 .r14 (by simp)).trans H.r14))
  generalize ht : (sampled sp).1 = t at *
  have t012 : WordAt s3.data.dmem (c.l + BitVec.ofNat 64 2384) 8 (toF t).c0.toNat ∧ WordAt s3.data.dmem (c.l + BitVec.ofNat 64 2392) 8 (toF t).c1.toNat ∧ WordAt s3.data.dmem (c.l + BitVec.ofNat 64 2400) 8 (toF t).c2.toNat :=
    elem_frame.mp (ElemAt.of_bytes b3)
  obtain ⟨t0, t1, t2⟩ := t012
  -- `t²`
  refine A3.walk hp he (rs := []) (fun _ h ↦ absurd h List.not_mem_nil) (ret := (Host.addrOf (k + 1261)).toBitVec)
    (frame_match he A3.rsp (by decide) (fun _ h ↦ absurd h List.not_mem_nil) (fun _ h ↦ absurd h List.not_mem_nil) fun _ h ↦ absurd h List.not_mem_nil) (T := toSquare) rfl w1252 rfl fun s4 W4 ↦ ?_
  have C4 := P3.toCall he (W4.call he A3 (fun q h ↦ (noHeap rfl h).elim) rfl rfl) W4.lst (by decide) hL fun q _ ↦ ⟨id, fun h ↦ noHeap rfl h⟩
  have x4 : ElemAt s4.data.dmem (c.l + BitVec.ofNat 64 49872) t := elem_frame.mpr
    ⟨W4.fw (o := 49872) (by simp [toSquare]) (ev_load0 t0), W4.fw (o := 49880) (by simp [toSquare]) (ev_load0 t1), W4.fw (o := 49888) (by simp [toSquare]) (ev_load0 t2)⟩
  have y1 := W4.fw (o := 48) (by simp [toSquare]) (ev_load0 t1)
  have y2 := W4.fw (o := 56) (by simp [toSquare]) (ev_load0 t2)
  refine C4.run.square hsq hSq he C4.rsp C4.df C4.pc (o := 11472) (p := 49872) ((W4.regs _ (List.mem_cons_self ..)).trans (ev_ptr0 _)) ((W4.regs (.rsi, .ptr 0 (.ofNat 49872)) (by simp [toSquare])).trans (ev_ptr0 _))
    (by decide) (by decide) x4 fun s5 pc5 sv5 R5 L5 b5 ↦ ?_
  have A5 := C4.toAtCall.back he pc5 sv5 L5 (fun _ h ↦ (h.elim id id).elim) R5
  have P5 := C4.step he A5 L5 (by decide) hL hN
  have r14b : reg s5.data .r14 = P.packW := (sv5 .r14 rfl).trans ((W4.regs (.r14, .reg .r14) (by simp [toSquare])).trans r14a)
  have rbx5 : reg s5.data .rbx = (toF t).c0 := (sv5 .rbx rfl).trans ((W4.regs (.rbx, .load 0 2384 8) (by simp [toSquare])).trans (ev_load0 t0))
  have q012 : WordAt s5.data.dmem (c.l + BitVec.ofNat 64 11472) 8 (toF (t * t)).c0.toNat ∧ WordAt s5.data.dmem (c.l + BitVec.ofNat 64 11480) 8 (toF (t * t)).c1.toNat ∧ WordAt s5.data.dmem (c.l + BitVec.ofNat 64 11488) 8 (toF (t * t)).c2.toNat :=
    elem_frame.mp b5
  obtain ⟨q0, q1, q2⟩ := q012
  have sm5 : Same (FrB c.m0 [(32, 48)]) s4.data.dmem s5.data.dmem := LSt.sameFr rfl L5 (by decide)
  have z1 : WordAt s5.data.dmem (c.l + BitVec.ofNat 64 48) 8 (toF t).c1.toNat := by
    have := fwSame sm5 (o := 32) (n := 8) (by decide) (by rw [lf_eq c]; exact y1)
    rwa [lf_eq c] at this
  have z2 : WordAt s5.data.dmem (c.l + BitVec.ofNat 64 56) 8 (toF t).c2.toNat := by
    have := fwSame sm5 (o := 40) (n := 8) (by decide) (by rw [lf_eq c]; exact y2)
    rwa [lf_eq c] at this
  -- `s = (t² + t + x⁶¹) / y`
  have hz := toF_num t
  rw [show keccakLayerPoint t = (t * t + t + keccakPointOffset) * yInv from rfl]
  generalize t * t + t + keccakPointOffset = z at *
  refine A5.walk hp he (rs := []) (fun _ h ↦ absurd h List.not_mem_nil) (ret := (Host.addrOf (k + 1272)).toBitVec)
    (frame_match he A5.rsp (by decide) (fun _ h ↦ absurd h List.not_mem_nil) (fun _ h ↦ absurd h List.not_mem_nil) fun _ h ↦ absurd h List.not_mem_nil) (T := toMul) rfl w1261 rfl fun s6 W6 ↦ ?_
  have C6 := P5.toCall he (W6.call he A5 (fun q h ↦ (noHeap rfl h).elim) rfl rfl) W6.lst (by decide) hL fun q _ ↦ ⟨id, fun h ↦ noHeap rfl h⟩
  have x6 : ElemAt s6.data.dmem (c.l + BitVec.ofNat 64 11472) z := by
    refine elem_frame.mpr ⟨?_, ?_, ?_⟩
    · exact W6.fw (o := 11472) (List.mem_cons_self ..) (by rw [ev_xor, ev_xor, ev_load0 q0, hz]; exact congrArg (fun x ↦ 2305843009213693952#64 ^^^ (x ^^^ _)) rbx5)
    · exact W6.fw (o := 11480) (List.mem_cons_of_mem _ (List.mem_cons_self ..)) (by rw [ev_xor, ev_load0 z1, ev_load0 q1, hz])
    · exact W6.fw (o := 11488) (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))) (by rw [ev_xor, ev_load0 z2, ev_load0 q2, hz])
  have K6 := C6.run.const he yInv_image
  have dx6 := W6.regs (.rdx, .label ".Lanon.94652743c5a109e45c8ff487e7f2c5e1.199") (by simp [toMul])
  refine C6.run.mul hmul hSm he C6.rsp C6.df C6.pc (o := 2416) (p := 11472) (y := yInv) ((W6.regs _ (List.mem_cons_self ..)).trans (ev_ptr0 _)) ((W6.regs (.rsi, .ptr 0 (.ofNat 11472)) (by simp [toMul])).trans (ev_ptr0 _))
    (by decide) (by decide) x6 (by rw [dx6]; exact K6) fun s7 pc7 sv7 R7 L7 b7 ↦ ?_
  have A7 := C6.toAtCall.back he pc7 sv7 L7 (fun _ h ↦ (h.elim id id).elim) R7
  have P7 := C6.step he A7 L7 (by decide) hL hN
  have r14c : reg s7.data .r14 = P.packW := (sv7 .r14 rfl).trans ((W6.regs (.r14, .reg .r14) (by simp [toMul])).trans r14b)
  generalize z * yInv = s at *
  have u012 : WordAt s7.data.dmem (c.l + BitVec.ofNat 64 2416) 8 (toF s).c0.toNat ∧ WordAt s7.data.dmem (c.l + BitVec.ofNat 64 2424) 8 (toF s).c1.toNat ∧ WordAt s7.data.dmem (c.l + BitVec.ofNat 64 2432) 8 (toF s).c2.toNat :=
    elem_frame.mp b7
  obtain ⟨u0, u1, u2⟩ := u012
  refine A7.walk hp he (rs := []) (fun _ h ↦ absurd h List.not_mem_nil) (ret := (Host.addrOf (k + 1282)).toBitVec)
    (frame_match he A7.rsp (by decide) (fun _ h ↦ absurd h List.not_mem_nil) (fun _ h ↦ absurd h List.not_mem_nil) fun _ h ↦ absurd h List.not_mem_nil) (T := toMu) rfl w1272 rfl fun s8 W8 ↦ .done _ ?_
  have C8 := P7.toCall he (W8.call he A7 (fun q h ↦ (noHeap rfl h).elim) rfl rfl) W8.lst (by decide) hL fun q _ ↦ ⟨id, fun h ↦ noHeap rfl h⟩
  exact
    { C8 with
      args := ⟨(W8.regs _ (List.mem_cons_self ..)).trans (ev_ptr0 _), (W8.regs (.rsi, .ptr 0 (.ofNat 49872)) (by simp [toMu])).trans (ev_ptr0 _)⟩
      sRegs := ⟨(W8.regs (.r15, .load 0 2416 8) (by simp [toMu])).trans (ev_load0 u0), (W8.regs (.r12, .load 0 2424 8) (by simp [toMu])).trans (ev_load0 u1), (W8.regs (.rbx, .load 0 2432 8) (by simp [toMu])).trans (ev_load0 u2)⟩
      r14 := (W8.regs (.r14, .reg .r14) (by simp [toMu])).trans r14c
      arg := elem_frame.mpr ⟨W8.fw (o := 49872) (by simp [toMu]) (ev_load0 u0), W8.fw (o := 49880) (by simp [toMu]) (ev_load0 u1), W8.fw (o := 49888) (by simp [toMu]) (ev_load0 u2)⟩
      low := by
        have v0 := W8.fw (o := 48) (by simp [toMu]) (ev_load0 u0)
        have v1 := W8.fw (o := 56) (by simp [toMu]) (ev_load0 u1)
        exact ⟨by rw [lf_eq c]; exact v0, by rw [show lf c.m0 32 + 8#64 = lf c.m0 40 from lf_add c.m0 32 8, lf_eq c]; exact v1⟩ }

/-- **The point** (1239 to 1282), or a refused allocation of `mu_at`. Conditions not shown together: no example state yet. -/
theorem point_run (hp : Placed Rows.layerCode k) (he : LEntry (a.call rt S m0)) (hdup : DuplexSpec) (hsq : ESquareSpec Sq) (hSq : Fits (a.call rt S m0) Sq) (hmul : EMulSpec Sm) (hSm : Fits (a.call rt S m0) Sm) (hmu : MuAtAt rt Sw)
    (hSw : Fits (a.call rt S m0) (Sw + muFrame + powersFrame)) (hg0 : a.sponge.ground = none) (hpc : st.pc = Host.addrOf (k + 1239)) (H : ProductCut rt S a d m0 lines P sp pf pv σc st.data) :
    Eventually (step1 Host.exe) (fun st' ↦ (st'.pc = Host.addrOf (k + 1282) ∧ ∃ x sp' σ', PointCut rt S a d m0 lines P x sp' pf pv σ' st'.data) ∨ Refused k st st') st := by
  have hgr := sendList_ground _ H.drive hg0
  refine (eventually_reaches (point_arg hp he hdup hsq hSq hmul hSm hgr hpc H)).bind fun s1 ⟨C, hre⟩ ↦ ?_
  have hdr := drive_point H.drive
  have hg' := ProverAsm.Transcript.X64Tier.sampled_ground sp
  generalize (sampled sp).1 = t at *
  generalize (sampled sp).2 = sp2 at *
  refine C.run.muAt hmu hSw he C.rsp C.df C.pc (o := 11472) (p := 49872) C.args.1 C.args.2 (by decide) (by decide) (by decide) C.arg
    (fun s2 hab h2 ↦ .inr (.inl (stop_sub (mem_subs (i := 1281) (by decide +kernel) (by decide +kernel)) hre C.pc h2 hab))) fun s2 σ2 pc2 sv2 R2 L2 b2 ↦ .done _ (.inl ?_)
  have A2 := C.toAtCall.back he pc2 sv2 L2 (fun _ h ↦ (h.elim id id).elim) R2
  have P2 := C.toPlCall.step he A2 L2 (by decide) (List.Subset.refl _) fun _ _ ↦ ⟨id, id⟩
  have hfr : Same (FrB m0 keptP) st.data.dmem s2.data.dmem := P2.fr
  have low2 := LowAt.congr (m0 := m0) (R := [(32, 48)]) (LSt.sameFr (c := a.call rt S m0) rfl L2 (by decide)) (o := 32) (by decide) (by decide) C.low
  refine ⟨A2.pc, _, sp2, σ2,
    { run := A2.run, rbp := A2.rbp, df := A2.df, saved := A2.saved
      words0 := H.words0.congr (hfr.mono fun _ h ↦ h.sub (by decide)), words1 := H.words1.congr (hfr.mono fun _ h ↦ h.sub (by decide))
      words2 := Words2.congr H.words2 (hfr.mono fun _ h ↦ h.sub (by decide)) P2.hp
      ground := hg', drive := hdr
      rsp := A2.rsp.trans (lf_eq (a.call rt S m0) 0).symm
      r14 := (sv2 .r14 rfl).trans C.r14
      sRegs := ⟨(sv2 .r15 rfl).trans C.sRegs.1, (sv2 .r12 rfl).trans C.sRegs.2.1, (sv2 .rbx rfl).trans C.sRegs.2.2⟩
      sLow := low2
      limit := fwSame hfr (by decide) H.limit
      mu := by rw [show lf m0 11456 = (a.call rt S m0).l + BitVec.ofNat 64 11472 from lf_eq (a.call rt S m0) 11456]; exact b2
      perPack := PerPackAt.congr H.perPack P2.hp
      product := elemsFrame hfr (by decide) H.product }⟩

end

end

end ProverX64V3Clmul.KeccakGkr.ProveLayer.ToSkip

#guard_axioms ProverX64V3Clmul.KeccakGkr.ProveLayer.ToSkip.point_run
