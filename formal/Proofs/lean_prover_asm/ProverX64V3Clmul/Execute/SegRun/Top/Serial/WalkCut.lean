module

public import ProverX64V3Clmul.Execute.SegRun.Top.Serial.TwoPred
import all ProverX64V3Clmul.Execute.SegRun.Top.Serial.Walks1a
import all ProverX64V3Clmul.Execute.SegRun.Top.Serial.WalksM
import all ProverX64V3Clmul.Execute.SegRun.Top.Serial.WalksZ
import ProverAsm.Heavy

/-!
# The calls of `walk::<Mem>` in a pass of `segments::run` as cuts (x86-64): the first three

`head_next`, `mark_next` and `two_walk` go over a call of `walk::<Mem>`. Here the state at the call is named, and the run goes on from it. The proofs up to the call are theirs.

- `AtWalk`: at the entry of `walk::<Mem>`, for the model's state `x` and the stop `stop`, with its precondition; `at_walk`: `walk_call`'s premises give it;
- `head_cut`, `mark_cut`, `two_cut`: the walk to the first mark, and the walks to iterations 1 and 2;
- `two_any_walked`: `two_any`, with the model's walks to iterations 1 and 2.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Serial

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier (Region InRegions VecHdr VecHdrAt)
open ProverAsm.Model.Execute (WalkState walkEmits interpMark Stream)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Segments (Walk execInterp execDriver prep)
open ProverX64V3Clmul.Execute.SegRun.Top.Leave (EntryPre)
open ProverX64V3Clmul.Execute.SegRun.Top.Prep (FrLim leaf_of leaf_rsp)
open ProverX64V3Clmul.Hints (GPowHdr DlogTableAt inRange_off0)
open ProverX64V3Clmul.Execute.WalkMem
open ProverX64V3Clmul.Execute.ExecOnce
open ProverX64V3Clmul.Execute.SegmentsRun (code)
open ProverX64V3Clmul.Runtime (AllocAbort)

/-- **At the entry of `walk::<Mem>`, called from `x` to `stop`**, with its precondition. `i`: the directive after the call. -/
@[expose] public def AtWalk [Host] (c : Ctx) (i : Nat) (x : WalkState GPow) (stop : ProverAsm.Model.Execute.Stop) (st : MachineState) : Prop :=
  st.pc = Kraken.label! ExecuteMem.entryLabel ∧ retOf st.data = Host.addrOf (c.k + i) ∧
    ∃ σ es bl tb, WalkMemPre c.K c.rt c.S σ c.plan c.prog x es stop bl tb st.data

public section

section
variable [Host] {c : Ctx} {σ : RtState} {bl own : List Region} {tb : Option GPowHdr} {x : WalkState GPow} {es : List ProverAsm.Model.Trace.Emit} {stop : ProverAsm.Model.Execute.Stop}

/-- **The leaf before a call of `walk::<Mem>` is at the call** (`AtWalk`). The premises are among `walk_call`'s. -/
theorem at_walk (hpre0 : EntryPre c) (hL : Layout c) {A : Cut2} {i' : Nat} {g : Nat → BitVec 64} {P : (Nat → BitVec 64) → MachineData → Prop} {st : MachineState}
    (hA : At2 c.k c.m0 frameSize (Out c) NoH A P g st c.rel) (hAr : ∀ r < 13, (A.regions g)[r]? = (baseRegions c)[r]?)
    (h : SegRunPre c.K c.E c.rt c.S σ c.plan c.prog c.threads x es bl tb (c.virt st.data.dmem)) (hso : Sofar c σ (bl ++ own) tb st.data.dmem) (hdf : st.data.df = false)
    {S : SState} {st1 : MachineState} (hm : Match (A.envAt c.k g st.data) S st1.data) (hregs : WalkRegs S) {lim0 : List (Nat × Nat × Nat)} (hw : writesWithin S lim0 = true)
    (hlim0 : FrLim lim0) (hpc : Stop.Ok (A.envAt c.k g st.data) c.k st1 (.call ExecuteMem.entryLabel i')) (hstop : StopAtE st1.data.dmem (Ctx.R c + 1744#64) stop) :
    AtWalk c i' x stop st1 := by
  have h0 : (A.regions g)[0]? = some (c.R - 8#64, 2456) := (hAr 0 (by decide)).trans rfl
  have hl := leaf_of hA h0 hso hm hw hlim0
  have hso1 := hl.sofar
  have h1 := h.leaf hpre0 hL (fun _ ↦ Iff.rfl) hso hl
  set E := A.envAt c.k g st.data
  have hEr : ∀ r < 13, E.regions[r]? = (baseRegions c)[r]? := hAr
  obtain ⟨s1, s2, s3, s4, s5, s6, s7⟩ := hregs
  -- the call's registers
  have ev : ∀ {r : Reg64} {k o : Nat} {b : Region}, S.reg r = some (.ptr k ((o : Nat) : Int)) →
      k < 13 → (baseRegions c)[k]? = some b →
      reg st1.data r = b.1 + BitVec.ofNat 64 o := fun {_ _ o _} hr hk hb ↦
    (hm.regs _ _ hr).trans (eval_ptr ((hEr _ hk).trans hb) o)
  have hz : ∀ a : BitVec 64, a + BitVec.ofNat 64 0 = a := fun a ↦ BitVec.add_zero a
  have hc : CallAt c st1.data :=
    { rsp := leaf_rsp h0 hm s1
      rdi := (ev (o := 1032) s2 (by decide) rfl).trans (Merge.frame_add c 1024)
      rsi := (ev (o := 0) s3 (by decide) rfl).trans (hz _)
      rdx := (ev (o := 0) s4 (by decide) rfl).trans (hz _)
      rcx := (ev (o := 0) s5 (by decide) rfl).trans (hz _)
      r8 := (ev (o := 0) s6 (by decide) rfl).trans (hz _)
      r9 := (ev (o := 1752) s7 (by decide) rfl).trans (Merge.frame_add c 1744)
      df := hm.df.trans hdf }
  exact ⟨hpc.1, hpc.2, _, _, _, _, walkPre_of hc h1 hstop h1.cnts⟩

end

section
variable [Host] {c : Ctx} {it : BitVec 64} {σ : RtState} {bl : List Region} {tb : Option GPowHdr} {st : MachineState} {s y : WalkState GPow} {es' : List ProverAsm.Model.Trace.Emit}

/-- **`head_next`, cut at its call**: from the loop's head (44) to the call of `walk::<Mem>` to the first mark, and from there to its return (56), or to a stop. -/
theorem head_cut (hp : Placed code c.k) (hpre : EntryPre c) (hL : Layout c) {Stp : MachineState → Prop} (hwalk : WalkFrom c s .first Stp)
    (htb0 : DlogTableAt c.σ0 c.m0.dmem c.tb0) (hH : Head c s es' bl σ tb st) :
    Eventually (step1 Host.exe) (fun w ↦ AtWalk c 56 s .first w ∧ Eventually (step1 Host.exe) (fun st' ↦ Stp st' ∨
      ∃ it g, it = c.σ0.tls 0 + addrOf ProverAsm.Runtime.inTaskDtpoffLabel ∧
        At2 c.k c.m0 frameSize (Out c) NoH w1 (AfterWalk c it s (c.es0 ++ es') .first σ bl [] tb limHead st.data.dmem) g st' c.rel) w) st := by
  obtain ⟨it, hs⟩ := hH.slots
  have hg : BaseG c it (baseGhosts c it fun _ ↦ 0) := baseG_baseGhosts c it _
  set g := baseGhosts c it fun _ ↦ 0
  have hR : head.regions g = baseRegions c :=
    (hg.regions 44 [] [] [] [] [] [] [] 56 [] [] []).trans (List.append_nil _)
  have hA : At2 c.k c.m0 frameSize (Out c) NoH head (fun _ _ ↦ True) g st c.rel :=
    at2_of_base hH.base hL hg hs (C := head) (regs := []) (words := []) (rs := []) (al := [])
      (ro := []) (born := []) (vregs := []) (ret := 56) (labs := []) (bnds := []) (dty := []) rfl
      (fun _ h ↦ absurd h List.not_mem_nil) (fun _ h ↦ absurd h List.not_mem_nil)
      (fun _ h ↦ absurd h List.not_mem_nil) (fun _ h ↦ absurd h List.not_mem_nil)
      (fun _ h ↦ absurd h List.not_mem_nil) (fun _ h ↦ absurd h List.not_mem_nil)
      (fun _ h ↦ absurd h List.not_mem_nil)
      (fun r b n hr h ↦ by
        rw [hR, List.getElem?_eq_none (by rw [baseRegions_length]; exact hr)] at h
        cases h) trivial
  obtain ⟨hregs, hw, hws, hok, hcv⟩ := head_leaf
  refine At2.walk hp hA wHead ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, _, hpc⟩ ↦ ?_, trivial⟩
  have h0 : (head.regions g)[0]? = some (c.R - 8#64, 2456) := by rw [hR]; rfl
  have hl := Prep.leaf_of hA h0 hH.base.sofar hm hw limHead_fr
  have hstop : StopAtE st1.data.dmem (Ctx.R c + 1744#64) .first := by
    refine ⟨?_, Nums.mapped_R (Nums.of_stackOk hl.sofar.rtPre.1) hl.sofar.rtPre.1 (o := 1744)
      (n := 24) (by decide) (by decide)⟩
    have hx := Ends.Match.word_written hm hws (List.mem_singleton_self _)
      (show (head.envAt c.k g st.data).regions[0]? = _ from h0) (show 1752 + 4 ≤ 2456 by decide)
    rwa [Merge.frame_add c 1744, show ((Sym.lit 1).eval (head.envAt c.k g st.data)).toNat %
      256 ^ 4 = 1 from rfl] at hx
  refine .done _ ⟨at_walk hpre hL (own := []) hA (fun r _ ↦ by rw [hR]) hH.pre (by rw [List.append_nil]; exact hH.base.sofar) hH.base.df hm hregs hw limHead_fr hpc hstop, (walk_call hpre hL hwalk htb0 (own := []) (i' := 56) (ret' := 98) (B := w1) rfl hg hA
    (fun r _ ↦ by rw [hR]) hH.pre (by rw [List.append_nil]; exact hH.base.sofar)
    (fun _ h ↦ absurd h List.not_mem_nil) hH.base.df hm hregs hw limHead_fr (by decide)
    (by rw [List.append_nil]; exact hH.site) hpc hstop
    (fun r b n hr h ↦ by
      rw [hR, List.getElem?_eq_none (by rw [baseRegions_length]; exact hr)] at h
      cases h)
    (σs := []) (res := []) (resM := resHead) (lim := [(0, 0, 2400)]) (by decide) (by decide)
    hok hcv).mono fun st' h ↦ h.symm.imp id fun h ↦ ⟨it, _, hH.site.it_eq hs, h⟩⟩

/-- **`mark_next`, cut at its call**: from a mark (56) to the call of `walk::<Mem>` to iteration 1, and from there to its return (98), or to a stop. -/
theorem mark_cut (hp : Placed code c.k) (hpre : EntryPre c) (hL : Layout c) {Stp : MachineState → Prop}
    (hwalk : ∀ mk, interpMark c.plan y.2.1.pc = some mk → WalkFrom c y (.at y.2.1.pc mk 1) Stp)
    (htb0 : DlogTableAt c.σ0 c.m0.dmem c.tb0) (hM : Marked c it s y es' bl σ tb st) :
    Eventually (step1 Host.exe) (fun w ↦ ∃ mk, interpMark c.plan y.2.1.pc = some mk ∧ AtWalk c 98 y (.at y.2.1.pc mk 1) w ∧ Eventually (step1 Host.exe) (fun st' ↦ Stp st' ∨
      SecondRet c it y (c.es0 ++ es' ++ walkEmits c.plan c.prog .first s.2.2 s.1 s.2.1) σ bl tb st') w) st := by
  obtain ⟨mk, atv, aA, aL, sp, aS, sn, e, t, hK⟩ := mark_mem hL hM
  have hg := baseG_baseGhosts c it (mkOwn c st.data.dmem aA aL sp aS sn)
  set g := baseGhosts c it (mkOwn c st.data.dmem aA aL sp aS sn)
  obtain ⟨hA, l13, l14, l15, l15', hpc, hfp, hnf⟩ :=
    mark_at hL hM hK hg fun j hj ↦ baseGhosts_own hj
  have hso := hM.base.sofar
  obtain ⟨hwA, hspA, hedA, hcvA⟩ := mkA_leaf
  have hmk : mk < 2 ^ 32 := by have := hK.markLt; omega
  have hsn : sn < 2 ^ 64 := by
    rw [← hK.lenW.2]
    exact (ProverX64V3Clmul.Trace.wordOf_lt' _ _ _).trans_eq (by norm_num)
  have hatv : atv < 2 ^ 32 := by
    rw [← hK.atW.2]
    exact ProverX64V3Clmul.Trace.wordOf_lt' _ _ _
  have g53 : g 53 = BitVec.ofNat 64 sn :=
    (baseGhosts_own (own := mkOwn c st.data.dmem aA aL sp aS sn) (j := 53) (by decide)).trans rfl
  have ev53 : (mkA.envAt c.k g st.data).vars 53 = BitVec.ofNat 64 sn := g53
  refine At2.walk hp hA wMkA ⟨trivial, trivial, trivial, trivial, trivial⟩
    ⟨fun _ ⟨_, hc, _⟩ ↦ ?_, fun _ ⟨_, hc, _⟩ ↦ ?_, fun _ ⟨_, hc, _⟩ ↦ ?_,
      fun st1 ⟨hm1, _, hpc1⟩ ↦ ?_, trivial⟩
  · -- the lists' bound
    refine absurd ?_ (Nat.not_lt_of_ge hK.atLe)
    have h : (SBool.not (.cmp .ult .W64 (.bin .sub .W64 (.load 13 0 4) (.lit 1)) (.var 42))).eval
        (mkA.envAt c.k g st.data) = true := hc.1
    have he : (Sym.bin .sub .W64 (.load 13 0 4) (.lit 1)).eval (mkA.envAt c.k g st.data) =
        BitVec.ofNat 64 (atv - 1) := by
      show BinOp.apply .sub .W64 ((mkA.envAt c.k g st.data).load 13 0 4) (BitVec.ofNat 64 1) = _
      rw [l13, ProverX64V3Clmul.Trace.Append.sub_ofNat_apply hK.atPos (by omega)]
    simp only [SBool.eval, he] at h
    simp only [Sym.eval, CmpOp.apply, low_W64, Bool.not_eq_true', BitVec.ult,
      decide_eq_false_iff_not, BitVec.toNat_ofNat, Width.bits] at h
    have h42 : ((mkA.envAt c.k g st.data).vars 42).toNat =
        wordOf c.m0.dmem (c.pl + 40#64) 8 := hg.plan40
    rw [h42] at h
    have := hK.atPos
    omega
  · -- the mark is a stream
    have h : (SBool.cmp .eq .W64 (.load 14 24 4) (.lit 4294967295)).eval
        (mkA.envAt c.k g st.data) = true := hc.1
    simp only [SBool.eval, CmpOp.apply, low_W64, beq_iff_eq] at h
    have h' : BitVec.ofNat 64 mk = BitVec.ofNat 64 4294967295 := l14.symm.trans h
    have := congrArg BitVec.toNat h'
    simp only [BitVec.toNat_ofNat] at this
    have := hK.markLt
    omega
  · -- the streams' bound
    have h : (SBool.or (.cmp .ult .W64 (.var 53) (.load 14 24 4))
        (.cmp .eq .W64 (.var 53) (.load 14 24 4))).eval (mkA.envAt c.k g st.data) = true := hc.1
    have he : (Sym.load 14 24 4).eval (mkA.envAt c.k g st.data) = BitVec.ofNat 64 mk := l14
    have he' : (Sym.var 53).eval (mkA.envAt c.k g st.data) = BitVec.ofNat 64 sn := ev53
    simp only [SBool.eval, he, he', CmpOp.apply, low_W64, Bool.or_eq_true, BitVec.ult,
      decide_eq_true_eq, beq_iff_eq] at h
    have hin := hK.markIn
    rcases h with h | h
    · simp only [BitVec.toNat_ofNat, Width.bits] at h
      omega
    · have := congrArg BitVec.toNat h
      simp only [BitVec.toNat_ofNat] at this
      omega
  · -- past the stream's reads
    have hR0 : (mkA.regions g)[0]? = some (c.R - 8#64, 2456) := by
      have h : mkA.regions g = _ := hg.regions _ _ _ [(48, 4), (50, 28), (54, 40)] _ _ _ _ _ _ _ _
      rw [h]
      rfl
    have hl := Prep.leaf_of hA hR0 hso hm1 hwA (by decide)
    obtain ⟨hB, hg1⟩ := sc_next hL hg (B := mkB) rfl hA hm1 (σs := mkσ) (by decide) hedA hcvA hpc1
      (P' := fun _ _ ↦ True) trivial
    set E := mkA.envAt c.k g st.data
    set g1 := gOf mkσ E
    have g51 : g1 51 = BitVec.ofNat 64 mk := l14
    have g55 : g1 55 = e.1 := l15
    have g56 : g1 56 = BitVec.ofNat 64 e.2 := l15'
    have h1 := hM.pre.leaf (own := []) hpre hL (by simp) hso hl
    obtain ⟨hregs, hwB, hww, hok, hcv⟩ := mkB_leaf
    refine At2.walk hp hB wMkB ⟨rfl, trivial⟩ ⟨fun st2 ⟨hm2, _, hpc2⟩ ↦ ?_, trivial⟩
    have hRB : ∀ r < 13, (mkB.regions g1)[r]? = (baseRegions c)[r]? := fun r _ ↦ by
      have h : mkB.regions g1 = _ := hg1.regions _ _ _ [] _ _ _ _ _ _ _ _
      rw [h]
      exact congrArg (·[r]?) (List.append_nil _)
    have hB0 : (mkB.envAt c.k g1 st1.data).regions[0]? = some (c.R - 8#64, 2456) :=
      (hRB 0 (by decide)).trans rfl
    have hstop : StopAtE st2.data.dmem (Ctx.R c + 1744#64) (.at y.2.1.pc mk 1) :=
      stop_written hm2 hww hB0 hpc g51 hmk (by decide)
    refine .done _ ⟨mk, hK.mark, at_walk hpre hL (own := []) hB hRB h1 (by rw [List.append_nil]; exact hl.sofar) (hm1.df.trans hM.base.df) hm2 hregs hwB limB_fr hpc2 hstop,
      (walk_call hpre hL (hwalk _ hK.mark) htb0 (own := []) (i' := 98) (ret' := w2.ret) (B := w2) rfl hg1 hB
      hRB h1 (by rw [List.append_nil]; exact hl.sofar)
      (fun _ h ↦ absurd h List.not_mem_nil) (hm1.df.trans hM.base.df)
      hm2 hregs hwB limB_fr (by decide) (by
        rw [List.append_nil]
        exact hM.site.leaf hL hso hl (by decide)) hpc2 hstop
      (fun r b n hr h ↦ by
        have h' : mkB.regions g1 = _ := hg1.regions _ _ _ [] _ _ _ _ _ _ _ _
        rw [h', List.map_nil, List.append_nil,
          List.getElem?_eq_none (by rw [baseRegions_length]; exact hr)] at h
        cases h)
      (σs := []) (res := []) (resM := resM2) (lim := [(0, 0, 2400)]) (by decide) (by decide)
      hok hcv).mono fun st' h ↦ h.symm.imp id fun h ↦ ?_⟩
    have gk : ∀ j, (exOf [] resM2).contains j = false →
        gC [] [] resM2 (mkB.envAt c.k g1 st1.data) st'.data j = g1 j := fun j hj ↦
      gC_gok [] [] resM2 (mkB.envAt c.k g1 st1.data) st'.data j hj
    exact ⟨mk, e, t, gC [] [] resM2 (mkB.envAt c.k g1 st1.data) st'.data, _, hK.mark, hK.stream,
      hK.next, hK.entries.present, hK.entries.size,
      { pc := by rw [gk 47 (by decide)]; exact hpc
        fp := by rw [gk 47 (by decide)]; exact hfp
        nextFree := by rw [gk 58 (by decide)]; exact hnf
        mark := by rw [gk 51 (by decide)]; exact g51
        markLt := hmk
        ents := by rw [gk 55 (by decide)]; exact g55
        len := by rw [gk 56 (by decide)]; exact g56 }, h⟩

/-- **`two_walk`, cut at its call**: from 360 to the call of `walk::<Mem>` to iteration 2, and from there to its return (373), or to a stop. -/
theorem two_cut (G : Lib c) (h : One360 c s es' st) {Stp : MachineState → Prop} (hwalk : ∀ y t mk,
      Walk (execInterp c.plan) .first s (.ok (true, y)) → interpMark c.plan y.2.1.pc = some mk →
      Walk (execInterp c.plan) (.at y.2.1.pc mk 1) y (.ok (true, t)) → WalkFrom c t (.at y.2.1.pc mk 2) Stp) :
    Eventually (step1 Host.exe) (fun w ↦ ∃ y t mk, Walk (execInterp c.plan) .first s (.ok (true, y)) ∧ interpMark c.plan y.2.1.pc = some mk ∧
      Walk (execInterp c.plan) (.at y.2.1.pc mk 1) y (.ok (true, t)) ∧ AtWalk c 373 t (.at y.2.1.pc mk 2) w ∧
        Eventually (step1 Host.exe) (fun st' ↦ Two373 c s es' st' ∨ Stp st') w) st := by
  obtain ⟨y, t, mk, e, sm, g, bl, tb, σ, fb, hO, h65, hH, hF⟩ := h
  obtain ⟨hregs, hw, hlim, hS, hww, hok, hcv⟩ := two_leaf
  have hso := hH.core.sofar
  have hAr : (zc.withRet 373).regions g = baseRegions c :=
    (hH.baseG.regions 360 _ _ [] [] [] [] [] 373 [] [] []).trans (List.append_nil _)
  have hA : At2 c.k c.m0 frameSize (Out c) NoH (zc.withRet 373) (fun _ _ ↦ True) g st c.rel := At2.withRet hH.at2 hS 373
  refine At2.walkRet G.placed hH.at2 hS wZz 373 ⟨fun _ ↦ rfl, trivial⟩ ⟨fun st1 ⟨hm1, _, hpc1⟩ ↦ ?_, trivial⟩
  have h0 : ((zc.withRet 373).envAt c.k g st.data).regions[0]? = some (c.R - 8#64, 2456) := by
    show ((zc.withRet 373).regions g)[0]? = _
    rw [hAr]; rfl
  have hstop : StopAtE st1.data.dmem (Ctx.R c + 1744#64) (.at y.2.1.pc mk 2) := stop_written hm1 hww h0 hO.it1.ghosts.pc hO.it1.ghosts.mark hO.it1.ghosts.markLt (by decide)
  refine .done _ ⟨y, t, mk, hO.it1.walk1, hO.it1.mark, hO.it1.walk2, at_walk G.pre G.layout hA (fun _ _ ↦ by rw [hAr]) (hH.core.pre G.pre G.layout) hso hH.df hm1 hregs hw hlim hpc1 hstop,
    (walk_call G.pre G.layout (hwalk _ _ _ hO.it1.walk1 hO.it1.mark hO.it1.walk2) G.pre.table.1 (i' := 373) (ret' := 0) (B := w3) rfl hH.baseG hA (fun _ _ ↦ by rw [hAr])
    (hH.core.pre G.pre G.layout) hso (fun b hb hm ↦ ?_) hH.df hm1 hregs hw hlim (by decide) hH.core.site hpc1
    hstop
    (fun r b n hr h ↦ by
      rw [hAr, List.getElem?_eq_none (by rw [baseRegions_length]; exact hr)] at h
      cases h)
    (σs := []) (res := []) (resM := resM3) (by decide) (by decide) hok hcv).mono fun st2 h ↦ h.imp_left fun h ↦ ?_⟩
  · exact not_apart_self (hH.core.pos (List.mem_append_right _ hb))
      ((List.pairwise_append.mp hH.core.apart.2).2.2 b hm b hb)
  · have gk : ∀ j, (exOf [] resM3).contains j = false →
        gC [] [] resM3 ((zc.withRet 373).envAt c.k g st.data) st2.data j = g j := fun j hj ↦
      gC_gok [] [] resM3 ((zc.withRet 373).envAt c.k g st.data) st2.data j hj
    obtain ⟨-, m1, σ', nb, tb', hl, hW, -⟩ := h.p
    refine ⟨y, t, mk, e, sm, _, bl, tb, σ, fb, st.data.dmem, hO.congr fun j hj ↦ gk j ?_, by rw [gk 65 (by decide)]; exact h65,
      hH.core.going.go.counts.2, hF.congr (fun j hj ↦ gk j ?_) fun q hq ↦ ?_, by rw [gk 65 (by decide)]; exact hH.core.apart, by
      rw [gk 65 (by decide)]; exact h⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
      rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
      rcases hj with rfl | rfl | rfl | rfl <;> decide
    · obtain ⟨b, hb, hin⟩ := hq
      exact (hW.back.own_same G.layout hH.core.apart q ⟨b, hb, hin⟩).trans
        (hl.out q (hso.live_safe (hso.live_of_lv (List.mem_append_right _ hb)) hin).2)

/-- **`two_any`, with the model's walks to iterations 1 and 2.** -/
theorem two_any_walked (G : Lib c) (hres : ReserveAbort c.rt (c.S + walkFrame)) (hsh : Short c s) (h : Two373 c s es' st) :
    Eventually (step1 Host.exe) (fun st' ↦ (∃ X σ g, X.s = s ∧ Walk (execInterp c.plan) (.at X.y.2.1.pc X.ms 1) X.y (.ok (true, X.t)) ∧
      Walk (execInterp c.plan) (.at X.y.2.1.pc X.ms 2) X.t (.ok (true, X.u)) ∧ PredAt704 c X 0 [] σ g st') ∨
      (AtRet c st' ∧ PassEnds c s) ∨ (AtHead c s st' ∧ NoReady c s) ∨ AllocAbort st') st := by
  refine (two_back G h).bind fun st1 h1 ↦ ?_
  rcases h1 with ⟨y, t, u, mk, e, sm, g1, bl, tb, σ1, fb, hT, hF, hcu, hH⟩ | h1 | h1
  · let p : Ps := ⟨s, y, t, u, mk, e, sm, es', bl, tb, fb⟩
    have hB : Bas c p [] a2j σ1 g1 st1 := ⟨⟨hT, hF, hcu⟩, hH⟩
    have hw := hT.one.it1.walk1
    have kX : ∀ st', Quit c p st' → AtHead c s st' ∧ NoReady c s := fun _ ⟨hq, σ2, h2⟩ ↦
      ⟨⟨y, u, _, _, _, _, hw, hq, h2⟩, .of_exit hw hq⟩
    exact steps_start G hres hB (fun _ h ↦ .inr (.inr (.inr h))) (fun _ h ↦ .inr (.inr (.inl (kX _ h)))) fun cp pp σ2 g2 st2 h2 h141 h140 ↦
      (dj_step G h2 h141 h140 (hsh y mk hw hT.one.it1.mark)).mono fun _ h ↦
        h.elim (fun ⟨σ3, g3, h3⟩ ↦ .inl ⟨p.X c, σ3, g3, rfl, hT.one.it1.walk2, hT.two.walk, h3⟩) fun h ↦ .inr (.inr (.inl (kX _ h)))
  · exact .done _ (.inr (.inl h1))
  · exact .done _ (.inr (.inr (.inr h1)))

end

end

end ProverX64V3Clmul.Execute.SegRun.Top.Serial

#guard_axioms ProverX64V3Clmul.Execute.SegRun.Top.Serial.head_cut
#guard_axioms ProverX64V3Clmul.Execute.SegRun.Top.Serial.mark_cut
#guard_axioms ProverX64V3Clmul.Execute.SegRun.Top.Serial.two_cut
#guard_axioms ProverX64V3Clmul.Execute.SegRun.Top.Serial.two_any_walked
