module

public import ProverX64V3Clmul.Execute.SegRun.Top.LaunchFence
public import ProverX64V3Clmul.Execute.SegRun.Top.Serial.Pred.Kit
public import ProverX64V3Clmul.Execute.SegRun.Top.Serial.Pred.NoneCuts
public import ProverX64V3Clmul.Execute.SegRun.Top.Serial.HeadCut
import all ProverX64V3Clmul.Execute.SegRun.Top.Serial.Pred.NoneCuts

/-!
# `segments::run`'s serial part (x86-64): `predict`'s `None`, the drops

`none_1015`, `none_1019`, `none_1021`: from the drop of the cursors' steps (their `Vec` whole, or its pointer in RDI)
or of iteration 2's cursors, with any own blocks that the ghosts' headers and `frame1`'s flag give, to the loop's head
(44), or to the drop of `frame1`'s block (1591, `At1591`), which goes on to the head.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Serial.Pred

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverAsm.Model.Execute (WalkState)
open ProverAsm.Model.Hints (GPow)
open ProverX64V3Clmul.Hints (GPowHdr)
open ProverX64V3Clmul.Execute.ExecOnce (SegRunPre)
open ProverX64V3Clmul.Execute.WalkMem (walkFrame)
open ProverX64V3Clmul.Execute.SegRun.Top.Leave (EntryPre)
open ProverX64V3Clmul.Execute.SegmentsRun

@[expose] public section

/-- **Back at the loop's head.** -/
def ToHead [Host] (c : Ctx) (s : WalkState GPow) (es' : List ProverAsm.Model.Trace.Emit) (bl : List Region)
    (tb : Option GPowHdr) (st : MachineState) : Prop :=
  ∃ σ, Head c s es' bl σ tb st

/-- **The tests end the pass from `y` at `u`** with `continue 'loops`, and the loop's head is next. -/
def Quit [Host] (c : Ctx) (y u : WalkState GPow) (es' : List ProverAsm.Model.Trace.Emit) (bl : List Region) (tb : Option GPowHdr)
    (st : MachineState) : Prop :=
  ProverAsm.Model.Segments.prep (ProverAsm.Model.Segments.execDriver (T := GPow) c.plan) c.threads y (.exit (.cont u)) ∧
    ToHead c u es' bl tb st

/-- `frame1`'s block, by its flag (101) and pointer (90). -/
def FlagG (fb : List Region) (g : Nat → BitVec 64) : Prop :=
  ((g 101).toNat % 256 = 0 ∧ ∃ b : Region, fb = [b] ∧ g 90 = b.1) ∨ ((g 101).toNat % 256 ≠ 0 ∧ fb = [])

/-- The headers in the ghosts: iteration 2's cursors, their steps, iteration 1's cursors. -/
def hdC (g : Nat → BitVec 64) : VecHdr := ⟨g 108, g 109⟩
def hdD (g : Nat → BitVec 64) : VecHdr := ⟨g 141, g 140⟩
def hdA (g : Nat → BitVec 64) : VecHdr := ⟨g 64, g 65⟩

end

set_option Elab.async false

public section

theorem pn_free : stFree none pn.S = true ∧ stFree none pn2.S = true ∧ stFree none pn3.S = true ∧
    stFree none pn4.S = true := by decide +kernel

theorem n0_ok : edgeOk2 [] pnR pn1 13 wNPn.S0 limA = true ∧ callOk2 [] [] [] pnR pn1 13 wNPn.S1 limA [] [] = true ∧
    (pnR.dirty ++ limA).all (covered [] [] pnR pn1) = true := by decide +kernel

theorem n1_ok : edgeOk2 [] pn1 pn2 13 wNPn1.S0 limA = true ∧
    (pn1.dirty ++ limA).all (covered [] [] pn1 pn2) = true := by decide +kernel

theorem n2_ok : edgeOk2 [] pn2R pn3 13 wNPn2.S0 limA = true ∧
    callOk2 [] [] [] pn2R pn3 13 wNPn2.S1 limA [] [] = true ∧
    (pn2R.dirty ++ limA).all (covered [] [] pn2R pn3) = true := by decide +kernel

theorem nj_ok : callOk2 [] [] [] pj pn3 13 wNPj.S0 limA [] [] = true ∧
    (pj.dirty ++ limA).all (covered [] [] pj pn3) = true := by decide +kernel

theorem n3_ok : edgeOk2 [] pn3R pn4 13 wNPn3.S0 limA = true ∧
    callOk2 [] [] [] pn3R pn4 13 wNPn3.S1 limA [] [] = true ∧
    (pn3R.dirty ++ limA).all (covered [] [] pn3R pn4) = true := by decide +kernel

theorem n4_ok : edgeOk2 [] pn4R hdN 13 wNPn4.S0 limA = true ∧ edgeOk2 [] pn4R frN 13 wNPn4.S0 limA = true ∧
    callOk2 [] [] [] pn4R nf 13 wNPn4.S1 limA [] [] = true ∧
    (pn4R.dirty ++ limA).all (covered [] [] pn4R hdN) = true ∧
    (pn4R.dirty ++ limA).all (covered [] [] pn4R frN) = true ∧
    (pn4R.dirty ++ limA).all (covered [] [] pn4R nf) = true := by decide +kernel

theorem nf_ok : edgeOk2 [] nf nq 13 wNNf.S0 limA = true ∧
    (nf.dirty ++ limA).all (covered [] [] nf nq) = true := by decide +kernel

theorem nq_ok : edgeOk2 [] nq hdN 13 wNNq.S0 limA = true ∧ edgeOk2 [] nq frN 13 wNNq.S0 limA = true ∧
    (nq.dirty ++ limA).all (covered [] [] nq hdN) = true ∧
    (nq.dirty ++ limA).all (covered [] [] nq frN) = true := by decide +kernel

theorem n_regs : (wNPn.S1.reg .rsp = some (.ptr 0 0) ∧ wNPn.S1.reg .rdi = some (.var 151)) ∧
    (wNPn2.S1.reg .rsp = some (.ptr 0 0) ∧ wNPn2.S1.reg .rdi = some (.var 140)) ∧
    (wNPj.S0.reg .rsp = some (.ptr 0 0) ∧ wNPj.S0.reg .rdi = some (.var 140)) ∧
    (wNPn3.S1.reg .rsp = some (.ptr 0 0) ∧ wNPn3.S1.reg .rdi = some (.var 109)) ∧
    (wNPn4.S1.reg .rsp = some (.ptr 0 0) ∧ wNPn4.S1.reg .rdi = some (.var 65)) := by decide +kernel

theorem fr_ok : wNFr.S0.reg .rsp = some (.ptr 0 0) ∧ wNFr.S0.reg .rdi = some (.var 90) ∧
    callOk2 [] [] [] frN frN1 13 wNFr.S0 limA [] [] = true ∧ (frN.dirty ++ limA).all (covered [] [] frN frN1) = true ∧
    edgeOk2 [] frN1 hdN 13 wNFr1.S0 limA = true ∧ (frN1.dirty ++ limA).all (covered [] [] frN1 hdN) = true := by
  decide +kernel

variable [Host] {c : Ctx} {it : BitVec 64} {s : WalkState GPow} {es' : List ProverAsm.Model.Trace.Emit}
  {bl fb : List Region} {tb : Option GPowHdr} {σ : RtState} {g : Nat → BitVec 64} {st : MachineState}

/-- The flag's test. -/
theorem flag_ev {E : Env} {b : Bool}
    (h : (SBool.not (.cmp .eq .W8 (.un (.bytes 0 1) .W64 (.var 101)) (.lit 0))).eval E = b) :
    ((E.vars 101).toNat % 256 ≠ 0) ↔ b = true := by
  rw [← h]
  show _ ↔ (!(BitVec.setWidth 8 (BitVec.ofNat 64 ((E.vars 101).toNat / 2 ^ (8 * 0) % 2 ^ (8 * 1))) ==
    BitVec.setWidth 8 (BitVec.ofNat 64 0))) = true
  rw [Bool.not_eq_true', beq_eq_false_iff_ne]
  refine not_congr ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [show 2 ^ (8 * 0) = 1 from rfl, Nat.div_one, show 2 ^ (8 * 1) = 256 from rfl, h]
  · have := congrArg BitVec.toNat h
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat] at this
    omega

/-- At the loop's head, no block of the function's own left. -/
theorem to_head0 (hpre : EntryPre c) (hL : Layout c) (h : PHeld c it s (c.es0 ++ es') bl [] tb σ hdN g st)
    (hc : Cont c s) (hE : ContE c s es') : ToHead c s es' bl tb st := by
  refine ⟨σ, ?_, h.core.pre hpre hL, ⟨it, sc_headSlots h.at2 (rs := []) (al := []) (ro := []) (born := [])
    (vregs := []) (ret := 0) (labs := []) (bnds := []) (dty := []) rfl h.baseG⟩, ?_, hc, hE⟩
  · have := base_of_at2 h.at2 (rs := []) (al := []) (ro := []) (born := []) (vregs := []) (ret := 0) (labs := [])
      (bnds := []) (dty := []) rfl hL h.df h.core.sofar
    rwa [List.append_nil] at this
  · have := h.core.site
    rwa [List.append_nil] at this

/-- At the loop's head, by the flag. -/
theorem to_head (hpre : EntryPre c) (hL : Layout c) (hF : FlagG fb g)
    (h : PHeld c it s (c.es0 ++ es') bl fb tb σ hdN g st) (h0 : (g 101).toNat % 256 ≠ 0) (hc : Cont c s)
    (hE : ContE c s es') : ToHead c s es' bl tb st := by
  rcases hF with ⟨h1, -⟩ | ⟨-, rfl⟩
  · exact absurd h1 h0
  · exact to_head0 hpre hL h hc hE

/-- **`frame1`'s block's drop** (1591), then the loop's head. -/
theorem to_1591 (hp : PlacedBut 2006 code c.k) (hfree : FreeSpec c.rt (c.S + walkFrame)) (hpre : EntryPre c) (hL : Layout c)
    (hF : FlagG fb g) (h : PHeld c it s (c.es0 ++ es') bl fb tb σ frN g st) (h0 : ¬ (g 101).toNat % 256 ≠ 0)
    (hc : Cont c s) (hE : ContE c s es') : Eventually (step1 Host.exe) (ToHead c s es' bl tb) st := by
  rcases hF with ⟨-, b, rfl, h2⟩ | ⟨h1, -⟩
  · refine At2.walkB hp h.at2 wNFr ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, _, hpc⟩ ↦ ?_, trivial⟩
    refine (PHeld.free (L1 := []) (L2 := []) (x := b.1) (n := b.2) (B := frN1) hpre hL hfree h rfl hm fr_ok.1 limA_fr
      (by decide) hpc ((hm.regs .rdi _ fr_ok.2.1).trans h2) rfl rfl rfl rfl rfl fr_ok.2.2.1 fr_ok.2.2.2.1).bind
      fun st2 ⟨σ', h3, _⟩ ↦ ?_
    refine At2.walkB hp h3.at2 wNFr1 ⟨trivial, trivial⟩ ⟨fun st' ⟨hm, _, hpc⟩ ↦ ?_, trivial⟩
    exact .done _ (to_head0 hpre hL (h3.plain (B := hdN) hpre hL rfl hm rfl rfl rfl hpc limA_fr (by decide)
      fr_ok.2.2.2.2.1 fr_ok.2.2.2.2.2).1 hc hE)
  · exact absurd h1 h0

section
variable (hp : PlacedBut 2006 code c.k) (hpre : EntryPre c) (hL : Layout c) (hfree : FreeSpec c.rt (c.S + walkFrame))
  (hF : FlagG fb g) (hc : Cont c s) (hE : ContE c s es')
include hp hpre hL hfree hF hc hE

/-- From the test at 1051. -/
theorem none_1051 (h : PHeld c it s (c.es0 ++ es') bl fb tb σ nq g st) :
    Eventually (step1 Host.exe) (ToHead c s es' bl tb) st := by
  refine At2.walkB hp h.at2 wNNq ⟨trivial, trivial, trivial⟩
    ⟨fun st' ⟨hm, hc', hpc⟩ ↦ ?_, fun st' ⟨hm, hc', hpc⟩ ↦ ?_, trivial⟩
  · exact .done _ (to_head hpre hL hF (h.plain (B := hdN) hpre hL rfl hm rfl rfl rfl hpc limA_fr (by decide)
      nq_ok.1 nq_ok.2.2.1).1 ((flag_ev hc'.1).2 rfl) hc hE)
  · exact (to_1591 hp hfree hpre hL hF (h.plain (B := frN) hpre hL rfl hm rfl rfl rfl hpc limA_fr (by decide)
      nq_ok.2.1 nq_ok.2.2.2).1 (fun h' ↦ by cases (flag_ev hc'.1).1 h') hc hE)

/-- From iteration 1's cursors' `free`'s return (1049). -/
theorem none_1049 (h : PHeld c it s (c.es0 ++ es') bl fb tb σ nf g st) :
    Eventually (step1 Host.exe) (ToHead c s es' bl tb) st := by
  refine At2.walkB hp h.at2 wNNf ⟨trivial, trivial⟩ ⟨fun st' ⟨hm, _, hpc⟩ ↦ ?_, trivial⟩
  exact none_1051 hp hpre hL hfree hF hc hE (h.plain (B := nq) hpre hL rfl hm rfl rfl rfl hpc limA_fr (by decide)
    nf_ok.1 nf_ok.2).1

/-- From iteration 1's cursors' drop (1026). -/
theorem none_1026 (h : PHeld c it s (c.es0 ++ es') bl ((hdA g).block 8 ++ fb) tb σ pn4 g st) :
    Eventually (step1 Host.exe) (ToHead c s es' bl tb) st := by
  have h := h.ret 1049 pn_free.2.2.2
  refine At2.walkB hp h.at2 wNPn4 ⟨trivial, trivial, rfl, trivial⟩
    ⟨fun st' ⟨hm, hc', hpc⟩ ↦ ?_, fun st' ⟨hm, hc', hpc⟩ ↦ ?_, fun st1 ⟨hm, hc', hpc⟩ ↦ ?_, trivial⟩
  · have h0 := cap_zero (v := hdA g) rfl hc'.2.1
    rw [block_nil h0, List.nil_append] at h
    exact .done _ (to_head hpre hL hF (h.plain (B := hdN) hpre hL rfl hm rfl rfl rfl hpc limA_fr (by decide)
      n4_ok.1 n4_ok.2.2.2.1).1 ((flag_ev hc'.1).2 rfl) hc hE)
  · have h0 := cap_zero (v := hdA g) rfl hc'.2.1
    rw [block_nil h0, List.nil_append] at h
    exact (to_1591 hp hfree hpre hL hF (h.plain (B := frN) hpre hL rfl hm rfl rfl rfl hpc limA_fr (by decide)
      n4_ok.2.1 n4_ok.2.2.2.2.1).1 (fun h' ↦ by cases (flag_ev hc'.1).1 h') hc hE)
  · have h0 := cap_pos (v := hdA g) rfl hc'.1
    exact (PHeld.freeVec (L1 := []) (B := nf) hpre hL hfree h h0 rfl hm n_regs.2.2.2.2.1 n_regs.2.2.2.2.2 rfl limA_fr
      (by decide) hpc rfl rfl rfl n4_ok.2.2.1 n4_ok.2.2.2.2.2).bind fun _ ⟨_, h2, _⟩ ↦
        none_1049 hp hpre hL hfree hF hc hE h2

/-- **From iteration 2's cursors' drop** (1021). -/
theorem none_1021 (h : PHeld c it s (c.es0 ++ es') bl ((hdC g).block 8 ++ ((hdA g).block 8 ++ fb)) tb σ pn3 g st) :
    Eventually (step1 Host.exe) (ToHead c s es' bl tb) st := by
  have h := h.ret 1026 pn_free.2.2.1
  refine At2.walkB hp h.at2 wNPn3 ⟨trivial, rfl, trivial⟩
    ⟨fun st' ⟨hm, hc', hpc⟩ ↦ ?_, fun st1 ⟨hm, hc', hpc⟩ ↦ ?_, trivial⟩
  · have h0 := cap_zero (v := hdC g) rfl hc'.1
    rw [block_nil h0, List.nil_append] at h
    exact none_1026 hp hpre hL hfree hF hc hE (h.plain (B := pn4) hpre hL rfl hm rfl rfl rfl hpc limA_fr (by decide)
      n3_ok.1 n3_ok.2.2).1
  · have h0 := cap_pos (v := hdC g) rfl hc'.1
    exact (PHeld.freeVec (L1 := []) (B := pn4) hpre hL hfree h h0 rfl hm n_regs.2.2.2.1.1 n_regs.2.2.2.1.2 rfl limA_fr
      (by decide) hpc rfl rfl rfl n3_ok.2.1 n3_ok.2.2).bind fun _ ⟨_, h2, _⟩ ↦
        none_1026 hp hpre hL hfree hF hc hE h2

/-- **From the steps' `Vec` taken** (1019): its block `(g 140, n)`, the pointer in RDI. -/
theorem none_1019 {n : Nat}
    (h : PHeld c it s (c.es0 ++ es') bl ([(g 140, n)] ++ ((hdC g).block 8 ++ ((hdA g).block 8 ++ fb))) tb σ pj g st) :
    Eventually (step1 Host.exe) (ToHead c s es' bl tb) st := by
  refine At2.walkB hp h.at2 wNPj ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, _, hpc⟩ ↦ ?_, trivial⟩
  exact (PHeld.free (L1 := []) (B := pn3) hpre hL hfree h rfl hm n_regs.2.2.1.1 limA_fr (by decide) hpc
    (hm.regs .rdi _ n_regs.2.2.1.2) rfl rfl rfl rfl rfl nj_ok.1 nj_ok.2).bind fun _ ⟨_, h2, _⟩ ↦
      none_1021 hp hpre hL hfree hF hc hE h2

/-- **From the steps' `Vec`'s drop** (1015). -/
theorem none_1015 (h : PHeld c it s (c.es0 ++ es') bl
      ((hdD g).block 8 ++ ((hdC g).block 8 ++ ((hdA g).block 8 ++ fb))) tb σ pn2 g st) :
    Eventually (step1 Host.exe) (ToHead c s es' bl tb) st := by
  have h := h.ret 1021 pn_free.2.1
  refine At2.walkB hp h.at2 wNPn2 ⟨trivial, rfl, trivial⟩
    ⟨fun st' ⟨hm, hc', hpc⟩ ↦ ?_, fun st1 ⟨hm, hc', hpc⟩ ↦ ?_, trivial⟩
  · have h0 := cap_zero (v := hdD g) rfl hc'.1
    rw [block_nil h0, List.nil_append] at h
    exact none_1021 hp hpre hL hfree hF hc hE (h.plain (B := pn3) hpre hL rfl hm rfl rfl rfl hpc limA_fr (by decide)
      n2_ok.1 n2_ok.2.2).1
  · have h0 := cap_pos (v := hdD g) rfl hc'.1
    exact (PHeld.freeVec (L1 := []) (B := pn3) hpre hL hfree h h0 rfl hm n_regs.2.1.1 n_regs.2.1.2 rfl limA_fr
      (by decide) hpc rfl rfl rfl n2_ok.2.1 n2_ok.2.2).bind fun _ ⟨_, h2, _⟩ ↦
        none_1021 hp hpre hL hfree hF hc hE h2

/-- From the arguments' drop's return (1011). -/
theorem none_1011 (h : PHeld c it s (c.es0 ++ es') bl
      ((hdD g).block 8 ++ ((hdC g).block 8 ++ ((hdA g).block 8 ++ fb))) tb σ pn1 g st) :
    Eventually (step1 Host.exe) (ToHead c s es' bl tb) st := by
  refine At2.walkB hp h.at2 wNPn1 ⟨trivial, trivial⟩ ⟨fun st' ⟨hm, _, hpc⟩ ↦ ?_, trivial⟩
  exact none_1015 hp hpre hL hfree hF hc hE (h.plain (B := pn2) hpre hL rfl hm rfl rfl rfl hpc limA_fr (by decide)
    n1_ok.1 n1_ok.2).1

/-- **From the arguments' drop** (1007). -/
theorem none_1007 (h : PHeld c it s (c.es0 ++ es') bl ((⟨g 150, g 151⟩ : VecHdr).block 48 ++
      ((hdD g).block 8 ++ ((hdC g).block 8 ++ ((hdA g).block 8 ++ fb)))) tb σ pn g st) :
    Eventually (step1 Host.exe) (ToHead c s es' bl tb) st := by
  have h := h.ret 1011 pn_free.1
  refine At2.walkB hp h.at2 wNPn ⟨trivial, rfl, trivial⟩
    ⟨fun st' ⟨hm, hc', hpc⟩ ↦ ?_, fun st1 ⟨hm, hc', hpc⟩ ↦ ?_, trivial⟩
  · have h0 := cap_zero (v := ⟨g 150, g 151⟩) rfl hc'.1
    rw [block_nil h0, List.nil_append] at h
    exact none_1011 hp hpre hL hfree hF hc hE (h.plain (B := pn1) hpre hL rfl hm rfl rfl rfl hpc limA_fr (by decide)
      n0_ok.1 n0_ok.2.2).1
  · have h0 := cap_pos (v := ⟨g 150, g 151⟩) rfl hc'.1
    exact (PHeld.freeVec (L1 := []) (B := pn1) hpre hL hfree h h0 rfl hm n_regs.1.1 n_regs.1.2 rfl limA_fr
      (by decide) hpc rfl rfl rfl n0_ok.2.1 n0_ok.2.2).bind fun _ ⟨_, h2, _⟩ ↦
        none_1011 hp hpre hL hfree hF hc hE h2

end

end

end ProverX64V3Clmul.Execute.SegRun.Top.Serial.Pred
