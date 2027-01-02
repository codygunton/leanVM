module

public import ProverX64V3Clmul.Execute.SegRun.Top.LaunchFence
public import ProverX64V3Clmul.Execute.GrowContract
public import ProverX64V3Clmul.Execute.SegRun.Top.Serial.A2.BoundsEnd
public import ProverX64V3Clmul.Execute.SegRun.Top.Serial.A2.CopyAll
public import ProverX64V3Clmul.Execute.SegRun.Top.Serial.A2.OwnCall
public import ProverX64V3Clmul.Execute.SegRun.Top.Serial.A2.PredAll
public import ProverX64V3Clmul.Execute.SegRun.Top.Serial.A2.Reserve.Extend
public import ProverX64V3Clmul.Execute.SegRun.Top.Serial.A2.TabAll
public import ProverX64V3Clmul.Execute.SegRun.Top.Serial.A2.WalkIn
public import ProverX64V3Clmul.Runtime.GrowOneAbort
import all ProverX64V3Clmul.Execute.SegRun.Top.Serial.A2.Walks

/-!
# `segments::run`'s part a2 (x86-64): one checked iteration

- `A2Lib`: the callees of the part besides `Lib`'s;
- `aw_walk`: from the walk's return (1134) to the start's cursors copied (1251);
- `iter_walk`: from 1134 to 1451, the start and the arguments as predicted;
- `next_check`: from 1451 to the next iteration's check (1123).
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Serial.A2

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverAsm.Model.Execute (WalkState interpCursors)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Segments (Prediction Arg execDriver argsHold)
open ProverX64V3Clmul.Runtime (AllocAbort GrowOneAbortFor)
open ProverX64V3Clmul.Execute.Ends (cT_eval ofNat_eq_zero)
open ProverX64V3Clmul.Execute.SegRun.Args (argsFrame)
open ProverX64V3Clmul.Execute.Grow (cellGrowOneSym)
open ProverX64V3Clmul.Execute.WalkMem (walkFrame MemExtendHoleSpec)
open ProverX64V3Clmul.Execute.SegRun.Top.Prep (FrLim)
open ProverX64V3Clmul.Execute.SegRun.Top.Serial.Pred (PCore)
open ProverX64V3Clmul.Execute.SegWalk.Arith.Back.Get (eq64)

@[expose] public section

/-- **The callees of part a2**, below its frame. `Lib` has `walk::<Mem>`, `malloc` and `free`. -/
structure A2Lib [Host] (c : Ctx) : Prop where
  args : Args.ArgsSpec c.rt (c.S + walkFrame - argsFrame)
  own : OwnAbort c.rt (c.S + walkFrame - ownFrame)
  bcmp : BcmpSpecDf (c.S + walkFrame)
  alloc : RustAllocSpec c.rt (c.S + walkFrame)
  calloc : CallocSpec c.rt (c.S + walkFrame)
  grow : GrowOneAbortFor cellGrowOneSym 8 8 c.rt (c.S + walkFrame)
  extend : MemExtendHoleSpec c.rt (c.S + walkFrame)

/-- The ghosts of the pass that the next check keeps: all but `k`. -/
abbrev chkFx (j : Nat) : Bool := decide (j < 220 ∨ j = 318)

end

public section

/-- `malloc`'s size, and the ghosts that its call leaves alone. -/
theorem aw_leaf : wAw.S3.reg .rdi = some (.bin .mul .W64 (.var 224) (.lit 8)) ∧ σFree a2Fx σAw3 = true ∧
    exFree a2Fx (exOf [(.rax, 227)] []) = true ∧ FrLim [(0, 0, 2400)] := by
  decide +kernel

/-- `ok_Fe` at the next check. -/
theorem fe_leaf : σFree chkFx σFe0 = true ∧ edgeOk2 σFe0 (fe.withRet 1471) chk 13 wFe.S0 [] = true ∧
    ((fe.withRet 1471).dirty ++ []).all (covered σFe0 [] (fe.withRet 1471) chk) = true := by
  decide +kernel

section
variable [Host] {E : Env}

/-- The walk's result is not an error. -/
theorem aw_ok (h : E.vars 221 = BitVec.ofNat 64 (2 ^ 64 - 1)) :
    (SBool.not (.cmp .eq .W64 (.var 221) (.lit 18446744073709551615))).eval E = false := by
  show (!CmpOp.apply .eq .W64 (E.vars 221) (BitVec.ofNat 64 18446744073709551615)) = false
  rw [h]
  decide

/-- The program did not end. -/
theorem aw_go (h : (E.vars 222).toNat % 256 = 1) :
    (SBool.cmp .eq .W8 (.bin .and .W8 (.un (.zext .W8) .W32 (.un (.bytes 0 1) .W64 (.var 222))) (.lit 1)) (.lit 0)).eval E =
      false := by
  have hb : UnOp.apply (.bytes 0 1) .W64 (E.vars 222) = 1#64 := by
    show BitVec.ofNat 64 ((E.vars 222).toNat / 2 ^ (8 * 0) % 2 ^ (8 * 1)) = _
    rw [show 2 ^ (8 * 0) = 1 from rfl, Nat.div_one, show 2 ^ (8 * 1) = 256 from rfl, h]
  show CmpOp.apply .eq .W8 (BinOp.apply .and .W8 (UnOp.apply (.zext .W8) .W32 (UnOp.apply (.bytes 0 1) .W64 (E.vars 222)))
    (BitVec.ofNat 64 1)) (BitVec.ofNat 64 0) = false
  rw [hb]
  decide

/-- `start_of(run)`'s frame and `next_free` at `malloc`'s return. -/
theorem aw_start (res : List (Reg64 × Nat)) (m : MachineData) (hr : (exOf res []).contains 317 = false) :
    gC σAw3 res [] E m 317 = runS.eval E := by
  rw [gC_gok σAw3 res [] E m 317 hr]
  rfl

end

variable [Host] {X : Px a2Fx} {c : Ctx} {p : Prediction Arg} {n k s : Nat} {hc hd ha hs : VecHdr} {fb : List Region}
  {w : WalkState GPow} {es : List ProverAsm.Model.Trace.Emit} {g : Nat → BitVec 64} {st : MachineState} {R :
      MachineState → Prop}

/-- **`start_of(run)`'s cursors** (1134 to 1251), in a block of the function's. -/
theorem aw_walk (G : Lib X.c) (H : AwI X X.c p n hc hd ha fb k w es g st) (hr : RunG X w hs) (h0 : 0 < w.2.1.streams.size)
    (hstop : ∀ st', AllocAbort st' → R st')
    (kB : ∀ b g' st', X.At bj [(b, 8 * w.2.1.streams.size)] (CpQ b ((interpCursors w).getD · 0) w.2.1.streams.size
      (BjP b (pair32 w.2.1.fp w.2.1.nextFree))) g' st' → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  have hX := H.ok
  have h60 := hr.lt60 hX h0
  have hA := H.atAw
  have hA' := At2.withRet hA free_Aw 1150
  obtain rfl : g = X.g0 := hA.p.2.2.2
  have c0 := aw_ok (E := (aw.withRet 1150).envAt X.c.k X.g0 st.data) H.g221
  have c1 := aw_go (E := (aw.withRet 1150).envAt X.c.k X.g0 st.data) H.g222
  have c2 : (SBool.cmp .eq .W64 (.bin .and .W64 (.var 224) (.var 224)) (.lit 0)).eval
      ((aw.withRet 1150).envAt X.c.k X.g0 st.data) = false := by
    refine (cT_eval _ (.var 224)).trans (decide_eq_false fun e ↦ ?_)
    have e : X.g0 224 = 0#64 := e
    rw [hr.g224] at e
    have := (ofNat_eq_zero (by omega)).1 e
    omega
  refine At2.walkRetB hX.placed hA free_Aw wAw 1150 ⟨fun _ ↦ trivial, fun _ ↦ trivial, fun _ ↦ trivial, fun _ ↦ rfl, trivial⟩
    ⟨fun st' ⟨_, hc, _⟩ ↦ absurd (hc.1.symm.trans c0) (by decide), fun st' ⟨_, hc, _⟩ ↦ absurd (hc.1.symm.trans c1)
        (by decide),
      fun st' ⟨_, hc, _⟩ ↦ absurd (hc.1.symm.trans c2) (by decide), fun st1 ⟨hm, _, hpc⟩ ↦ ?_, trivial⟩
  have hrdi : (reg st1.data .rdi).toNat = 8 * w.2.1.streams.size := by
    rw [show reg st1.data .rdi = _ from hm.regs _ _ aw_leaf.1]
    show (BinOp.apply .mul .W64 (X.g0 224) (BitVec.ofNat 64 8)).toNat = _
    rw [mul8_of hr.g224, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  obtain ⟨pc, hpc32, h225⟩ := hr.g225
  obtain ⟨y, hy32, h226⟩ := hr.g226
  have hsv : runS.eval ((aw.withRet 1150).envAt X.c.k X.g0 st.data) = pair32 w.2.1.fp w.2.1.nextFree :=
    runS_eval (E := (aw.withRet 1150).envAt X.c.k X.g0 st.data) h225 h226 hpc32 hr.fp32 hr.nf32 hy32
  refine (Px.alloc (B := am) hX hA' (ws0 := []) rfl (fun q hq ↦ absurd hq List.not_mem_nil) rfl rfl (bd := []) rfl
    (fun q hq ↦ absurd hq List.not_mem_nil) hm ok_Aw_1150.2.2.2.2.2.2.2.2 hpc aw_leaf.2.1 aw_leaf.2.2.1
        ok_Aw_1150.2.2.2.2.2.2.1
    ok_Aw_1150.2.2.2.2.2.2.2.1 aw_leaf.2.2.2 (n := 8 * w.2.1.streams.size) (al := MallocAligned (8 * w.2.1.streams.size))
    (Z := fun _ ↦ True) (fun σ hrt hdf ↦ ?_)
    (Q' := fun nb g _ ↦ Got (g 227) (8 * w.2.1.streams.size) nb ∧ g 317 = pair32 w.2.1.fp w.2.1.nextFree)
    fun σ' m2 nb hg _ _ _ _ ej ↦ ⟨ej ▸ hg, (aw_start _ m2 (by decide)).trans hsv⟩).bind fun st2 ⟨nb, hB⟩ ↦ ?_
  · refine (G.malloc σ st1.data ⟨hrt, by omega, hdf⟩).mono fun s h ↦ ?_
    dsimp only at h
    rw [hrdi] at h
    exact ⟨h.1, h.2.1, h.2.2.1, trivial, h.2.2.2⟩
  rw [List.append_nil] at hB
  obtain ⟨-, -, -, hgot, h317⟩ := hB.p
  have hnb : ∀ {q : BitVec 64}, Got q (8 * w.2.1.streams.size) nb → q ≠ 0#64 → nb = [(q, 8 * w.2.1.streams.size)] :=
    fun hg h ↦ hg.elim (fun h' ↦ absurd h'.1 h) fun h' ↦ h'.2
  refine copy_walk (w := pair32 w.2.1.fp w.2.1.nextFree) hX hstop (fun h0' ↦ hgot.elim (·.2.2) fun h ↦ absurd h0' h.1) hr.str (fun hz ↦ hr.cp h0 (by
    rw [hnb hgot hz]
    exact List.mem_cons_self)) (hB.imp fun _ h ↦ h.2) fun hz g' st' hC ↦ ?_
  rw [hnb hgot hz] at hC
  exact kB _ g' st' hC

/-- **Iteration `k`'s start and arguments** (1134 to 1451), or the drop of the prediction (1545) when one is not as predicted. -/
theorem iter_walk (G : Lib X.c) (L : A2Lib X.c) (H : AwI X X.c p n hc hd ha fb k w es g st) (F : Fits p n s) (hn : n <
    2 ^ 32)
    (k2 : 2 ≤ k) (hkn : k + 1 ≤ n) (h0 : 0 < w.2.1.streams.size) (hcu : min p.at2.cursors.length p.dcur.length < 2 ^ 60)
    (hnd : (p.args.map (·.1)).Nodup) (hfit : ∀ a ∈ p.args, (p.start k).fp + a.1 < 2 ^ 32)
    (hstop : ∀ st', AllocAbort st' → R st')
    (kD : ¬ ((execDriver X.c.plan).startOf w = p.start k ∧ argsHold w p k = true) → ∀ g' st', X.At dp [] (fun _ _ ↦ True) g' st' →
      Eventually (step1 Host.exe) R st')
    (kE : (execDriver X.c.plan).startOf w = p.start k → argsHold w p k = true → ∀ g' st', X.At fe [] (fun _ _ ↦ True) g' st' →
      Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  have hX := H.ok
  have P := H.pred
  obtain ⟨hs0, hr⟩ := H.run
  obtain ⟨⟨h208, h209, h210⟩, ⟨h212, h213⟩, h218⟩ := P.words2
  obtain ⟨hm, hB, hM⟩ := memFull_of H.core
  refine aw_walk G H hr h0 hstop fun b g1 st1 h1 ↦ ?_
  refine pred_walk (m := min p.at2.cursors.length p.dcur.length) hX hstop G.malloc h209 h213 P.lts.1 P.lts.2.1 rfl hcu
    (fun b xb hm hb ↦ P.pd H.g220 k2 rfl hcu b xb hm hb) h1 fun b2 nb g2 st2 hsnd h2 ↦ ?_
  refine cmp_walk hX G.free L.bcmp (P.cmpW hX hr F h0 H.g220 k2 hkn hn) hcu hsnd h2 (fun heq g3 st3 h3 ↦ ?_)
    fun hne ↦ kD fun h ↦ hne (stEq_of h.1)
  exact args_walk hX G.free L.args P (memL_of hM hB) H.core.going.go.counts.2 H.g220 k2 (by omega) hnd hfit h3 hcu hstop
    (fun e ↦ kD fun h ↦ absurd (h.2.symm.trans e) (by decide)) (kE (of_stEq heq))

/-- **The next iteration's check** (1451 to 1123). -/
theorem next_check (G : Lib X.c) (H : AwI X X.c p n hc hd ha fb k w es g st) (hk : k < 5) {g1 : Nat → BitVec 64}
    {st1 : MachineState} (hA : X.At fe [] (fun _ _ ↦ True) g1 st1)
    (kN : ∀ g' st', At2 X.c.k X.c.m0 frameSize (Out X.c) NoH chk (ChkI X.c p n hc hd ha fb (k + 1) w es) g' st' X.c.rel →
      Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st1 := by
  have hX := H.ok
  have hgs := hA.p.1
  have h220 : g1 220 = BitVec.ofNat 64 k := (hgs 220 rfl).trans H.g220
  have hk6 : ∀ r, (SBool.not (.cmp .eq .W64 (.bin .add .W64 (.var 220) (.lit 1)) (.lit 6))).eval
      ((fe.withRet r).envAt X.c.k g1 st1.data) = true := fun r ↦ by
    show (!CmpOp.apply .eq .W64 (BinOp.apply .add .W64 (g1 220) (BitVec.ofNat 64 1)) (BitVec.ofNat 64 6)) = true
    rw [h220, ProverX64V3Clmul.Trace.add_apply, ← BitVec.ofNat_add, eq64 (by omega) (by decide), decide_eq_false (by omega)]
    rfl
  -- the ghosts that the next check keeps
  let Y : Px chkFx := ⟨X.c, X.it, g1, X.tb, X.bl, X.own, X.σ0, X.d0⟩
  have hY : Y.Ok := ⟨fun j hj ↦ decide_eq_true (.inl (by omega)), hX.placed, hX.layout, hX.table0, hgs.base hX,
      hX.sofar, hX.env,
    hX.argsEnv⟩
  have hAY : Y.At (fe.withRet 1471) [] (fun _ _ ↦ True) g1 st1 := At2.withRet hA.re free_Fe 1471
  refine At2.walkRetB hX.placed hA free_Fe wFe 1471 ⟨fun _ ↦ trivial, fun hc ↦ absurd ((hk6 1471).symm.trans hc.2.1)
      (by decide),
    fun _ ↦ rfl, trivial⟩ ⟨fun st2 ⟨hm, _, hpc⟩ ↦ ?_,
      fun st' ⟨_, hc, _⟩ ↦ absurd ((hk6 1471).symm.trans hc.2.1) (by decide),
      fun st' ⟨_, hc, _⟩ ↦ absurd ((hk6 1471).symm.trans hc.2.1) (by decide), trivial⟩
  have hB : Y.At chk [] (fun _ _ ↦ True) (gOf σFe0 ((fe.withRet 1471).envAt X.c.k g1 st1.data)) st2 :=
    Px.next0 (X := Y) (B := chk) (ws0 := []) (bd := []) hY hAY rfl rfl rfl rfl rfl (fun q hq ↦ absurd hq
        List.not_mem_nil) hm hpc
      fe_leaf.1 fe_leaf.2.1 fe_leaf.2.2 (fun q hq ↦ absurd hq List.not_mem_nil) (fun q hq ↦ absurd hq List.not_mem_nil)
      fun _ _ _ _ ↦ trivial
  obtain ⟨g2, hg2⟩ : ∃ g2, g2 = gOf σFe0 ((fe.withRet 1471).envAt X.c.k g1 st1.data) := ⟨_, rfl⟩
  rw [← hg2] at hB
  obtain ⟨hgs2, hdf, ⟨σ, hS⟩, -⟩ := hB.p
  have hgk : ∀ j < 220, g2 j = X.g0 j := fun j hj ↦
    (hgs2 j (decide_eq_true (.inl hj))).trans (hgs j (decide_eq_true (.inl (by omega))))
  have hG := H.gs.congr hgk
  have hg3 : g2 220 = BitVec.ofNat 64 (k + 1) := by
    rw [hg2]
    show BinOp.apply .add .W64 (g1 220) (BitVec.ofNat 64 1) = _
    rw [h220, ProverX64V3Clmul.Trace.add_apply, ← BitVec.ofNat_add]
  have hit := (sc_headSlots hB (C := chk) rfl hG.base).inTask
  have hC : PCore X.c w es X.bl (chkOwn hc hd ha fb) X.tb σ st2.data.dmem := H.own ▸ H.core.since G hS hit
  have b2 := predW_bytes hB (i' := 1123) (ret' := 0) rfl (fun _ h ↦ List.mem_append_right _ (List.mem_append_left _
    (List.mem_append_right _ h)))
  obtain ⟨p1, p2⟩ := pred_move H.pred.pred H.pred.args (predW_agree H.pred.words b2 fun i hi ↦ hgk _ (by omega))
    fun q ⟨b, hb, hin⟩ ↦ hS.eq (lv_safe hX.sofar ⟨b, List.mem_append_right _ (H.own.symm ▸ hb), hin⟩)
  exact kN g2 st2 { hB with p := ⟨hG, hg3, hdf, X.bl, σ, X.tb, hC, p1, p2⟩ }

end

end ProverX64V3Clmul.Execute.SegRun.Top.Serial.A2
