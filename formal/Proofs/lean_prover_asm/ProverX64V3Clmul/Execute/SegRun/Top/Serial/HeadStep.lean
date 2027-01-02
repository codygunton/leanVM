module

public import ProverX64V3Clmul.Execute.SegRun.Top.LaunchFence
public import ProverX64V3Clmul.Execute.SegRun.Top.Serial.HeadCut
public import ProverX64V3Clmul.Execute.SegRun.Top.Serial.WalkStep
public import ProverX64V3Clmul.Execute.SegRun.Top.Serial.Walks1a
import all ProverX64V3Clmul.Execute.SegRun.Top.Serial.Walks1a
public import ProverX64V3Clmul.Execute.SegRun.Top.Ghosts
public import ProverX64V3Clmul.Execute.Ends.Basic

/-!
# `segments::run`'s serial part (x86-64): from the loop's head to the first walk's return

`head_next`: from `Head` (directive 44) the code puts `Stop::First` in the frame at `1744` and calls
`walk::<Mem>`; it returns at `w1` (56) with `AfterWalk`, or the run stops.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Serial

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier (Region)
open ProverAsm.Model.Execute (WalkState)
open ProverAsm.Model.Hints (GPow)
open ProverX64V3Clmul.Hints (GPowHdr DlogTableAt)
open ProverX64V3Clmul.Execute.WalkMem
open ProverX64V3Clmul.Execute.SegmentsRun (code)
open ProverX64V3Clmul.Execute.SegRun.Top.Prep (FrLim)
open ProverX64V3Clmul.Execute.SegRun.Top.Leave (EntryPre)

@[expose] public section

/-- What the head's leaf writes: the return address, the stop's tag. -/
def limHead : List (Nat × Nat × Nat) := [(0, 0, 8), (0, 1752, 1756)]

/-- The ghosts at `w1` that the walk's memory gives: the result's words, the `Run`'s. -/
def resHead : List (Nat × Nat × Nat) :=
  [(0, 1032, 45), (0, 1040, 46), (4, 272, 47), (4, 8, 52), (4, 16, 53), (4, 280, 58)]

/-- **The head's call leaf**: the call's registers, its writes, the edge to `w1`. -/
theorem head_leaf : WalkRegs wHead.S0 ∧ writesWithin wHead.S0 limHead = true ∧
    Ends.writesWords wHead.S0.mem [(0, 1752, 4, .lit 1)] = true ∧
    callOk2 [] [] resHead head w1 13 wHead.S0 [(0, 0, 2400)]
      [(0, 1032, 1136), (3, 0, 768), (4, 0, 288), (5, 0, 24)] [] = true ∧
    (head.dirty ++ [(0, 0, 2400)] ++ [(0, 1032, 1136), (3, 0, 768), (4, 0, 288), (5, 0, 24)]).all
      (covered [] (exOf [] resHead) head w1) = true := by
  decide +kernel

/-- What the head's leaf writes is in the frame below the pushes. -/
theorem limHead_fr : FrLim limHead := by decide

end

public section

variable [Host] {c : Ctx} {σ : RtState} {bl : List Region} {tb : Option GPowHdr}
  {s : WalkState GPow} {es' : List ProverAsm.Model.Trace.Emit} {st : MachineState}

/-- **`head_cut` with the return** of the pass's first walk. -/
theorem head_cut_back [LanesPin] (hp : PlacedBut 2006 code c.k) (hpre : EntryPre c) (hL : Layout c) {Stp : MachineState → Prop} (hwalk : WalkFromPin c s .first Stp)
    (htb0 : DlogTableAt c.σ0 c.m0.dmem c.tb0) (hH : Head c s es' bl σ tb st) :
    Eventually (step1 Host.exe) (fun w ↦ AtWalk c 56 s .first w ∧ Eventually (step1 Host.exe) (fun st' ↦ Stp st' ∨ WalkBack c s .first w st' ∧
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
  refine At2.walkB hp hA wHead ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, _, hpc⟩ ↦ ?_, trivial⟩
  have h0 : (head.regions g)[0]? = some (c.R - 8#64, 2456) := by rw [hR]; rfl
  have hl := Prep.leaf_of hA h0 hH.base.sofar hm hw limHead_fr
  have hstop : StopAtE st1.data.dmem (Ctx.R c + 1744#64) .first := by
    refine ⟨?_, Nums.mapped_R (Nums.of_stackOk hl.sofar.rtPre.1) hl.sofar.rtPre.1 (o := 1744)
      (n := 24) (by decide) (by decide)⟩
    have hx := Ends.Match.word_written hm hws (List.mem_singleton_self _)
      (show (head.envAt c.k g st.data).regions[0]? = _ from h0) (show 1752 + 4 ≤ 2456 by decide)
    rwa [Merge.frame_add c 1744, show ((Sym.lit 1).eval (head.envAt c.k g st.data)).toNat %
      256 ^ 4 = 1 from rfl] at hx
  refine .done _ ⟨at_walk hpre hL (own := []) hA (fun r _ ↦ by rw [hR]) hH.pre (by rw [List.append_nil]; exact hH.base.sofar) hH.base.df hm hregs hw limHead_fr hpc hstop, (walk_call_back hpre hL hwalk htb0 (own := []) (i' := 56) (ret' := 98) (B := w1) rfl hg hA
    (fun r _ ↦ by rw [hR]) hH.pre (by rw [List.append_nil]; exact hH.base.sofar)
    (fun _ h ↦ absurd h List.not_mem_nil) hH.base.df hm hregs hw limHead_fr (by decide)
    (by rw [List.append_nil]; exact hH.site) hpc hstop
    (fun r b n hr h ↦ by
      rw [hR, List.getElem?_eq_none (by rw [baseRegions_length]; exact hr)] at h
      cases h)
    (σs := []) (res := []) (resM := resHead) (lim := [(0, 0, 2400)]) (by decide) (by decide)
    hok hcv).mono fun st' h ↦ h.symm.imp id fun h ↦ ⟨h.2, it, _, hH.site.it_eq hs, h.1⟩⟩

/-- **From the loop's head (44) to the first call of `walk::<Mem>`**, to the first mark, and from there to its return (`w1`), or the run stops. -/
theorem head_cut [LanesPin] (hp : PlacedBut 2006 code c.k) (hpre : EntryPre c) (hL : Layout c) {Stp : MachineState → Prop} (hwalk : WalkFromPin c s .first Stp)
    (htb0 : DlogTableAt c.σ0 c.m0.dmem c.tb0) (hH : Head c s es' bl σ tb st) :
    Eventually (step1 Host.exe) (fun w ↦ AtWalk c 56 s .first w ∧ Eventually (step1 Host.exe) (fun st' ↦ Stp st' ∨
      ∃ it g, it = c.σ0.tls 0 + addrOf ProverAsm.Runtime.inTaskDtpoffLabel ∧
        At2 c.k c.m0 frameSize (Out c) NoH w1 (AfterWalk c it s (c.es0 ++ es') .first σ bl [] tb limHead st.data.dmem) g st' c.rel) w) st :=
  (head_cut_back hp hpre hL hwalk htb0 hH).mono fun _ ⟨a, h⟩ ↦ ⟨a, h.mono fun _ h ↦ h.imp_right And.right⟩

/-- **From the loop's head to the first walk's return** (`w1`), or the run stops. -/
theorem head_next [LanesPin] (hp : PlacedBut 2006 code c.k) (hpre : EntryPre c) (hL : Layout c) {Stp : MachineState → Prop} (hwalk : WalkFromPin c s .first Stp)
    (htb0 : DlogTableAt c.σ0 c.m0.dmem c.tb0) (hH : Head c s es' bl σ tb st) :
    Eventually (step1 Host.exe) (fun st' ↦ Stp st' ∨
      ∃ it g, it = c.σ0.tls 0 + addrOf ProverAsm.Runtime.inTaskDtpoffLabel ∧
        At2 c.k c.m0 frameSize (Out c) NoH w1
        (AfterWalk c it s (c.es0 ++ es') .first σ bl [] tb limHead st.data.dmem) g st' c.rel) st :=
  (head_cut hp hpre hL hwalk htb0 hH).bind fun _ h ↦ h.2

end

end ProverX64V3Clmul.Execute.SegRun.Top.Serial
