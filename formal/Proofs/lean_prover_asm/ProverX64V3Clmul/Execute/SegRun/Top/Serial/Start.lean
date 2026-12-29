module

public import ProverX64V3Clmul.Runtime.AllocAbort
public import ProverX64V3Clmul.Execute.SegRun.Top.Serial.Env
public import ProverX64V3Clmul.Execute.SegRun.Top.Serial.KitCall
public import ProverX64V3Clmul.Execute.SegRun.Top.Serial.PreBack
public import ProverX64V3Clmul.Execute.SegRun.Top.Serial.WalkStep
public import ProverX64V3Clmul.Execute.WalkMem.WalkIn
public import ProverX64V3Clmul.Execute.SegRun.Top.Serial.Pred.Going
public import ProverX64V3Clmul.Execute.SegRun.Top.Serial.Pred.Kit

/-!
# `segments::run`'s serial part (x86-64): the frame of a step, started at a cut

- `Lib`: what the serial part takes of the call and of the library;
- `px`: the frame `Px` that starts at given ghosts, blocks, runtime and memory; `PCore.ok`: `PCore` there makes it `Px.Ok`;
- `Px.At.re`: a cut's ghosts as the start's; `PCore.since`: `PCore` at a cut after the start.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Serial

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier (Region Disjoint)
open ProverAsm.Model.Execute (WalkState)
open ProverAsm.Model.Hints (GPow)
open ProverX64V3Clmul.Hints (GPowHdr DlogTableAt)
open ProverX64V3Clmul.Execute.WalkMem
open ProverX64V3Clmul.Execute.ExecOnce (SegRunPre)
open ProverX64V3Clmul.Execute.SegmentsRun (code)
open ProverX64V3Clmul.Execute.SegRun.Top.Leave (EntryPre)
open ProverX64V3Clmul.Execute.SegRun.Top.Serial.Pred (PCore PHeld)

@[expose] public section

/-- **What the serial part takes**: the code placed, the entry's precondition, the layout, the workers' kit's reads, the
constant pools' alignment in the image, `walk::<Mem>`'s contract where the stop's stream is one of the run's and the run's lists are within its steps (`WalkIn`) and the model's walk has no
error (its run stops at a failed allocation only), and the library's contracts with the stack below the frame. -/
structure Lib [Host] (c : Ctx) : Prop where
  placed : Placed code c.k
  pre : EntryPre c
  layout : Layout c
  kit : Merge.KitImage c
  align : ∀ q ∈ ExecOnce.runRoData, (addrOf q.1).toNat % 16 = 0
  walk : ∀ x stop, WalkIn stop x → (∃ r, ProverAsm.Model.Execute.walk c.plan stop x.2.2 x.1 x.2.1 = .ok r) →
    WalkFrom c x stop ProverX64V3Clmul.Runtime.AllocAbort
  malloc : MallocSpec c.rt (c.S + walkFrame)
  free : FreeSpec c.rt (c.S + walkFrame)

/-- The frame that starts at the ghosts `g`, the objects' blocks `bl`, the function's `own`, the runtime `σ`, memory `d`. -/
abbrev px [Host] (fx : Nat → Bool) (c : Ctx) (it : BitVec 64) (g : Nat → BitVec 64) (tb : Option GPowHdr)
    (bl own : List Region) (σ : RtState) (d : DataMem) : Px fx := ⟨c, it, g, tb, bl, own, σ, d⟩

end

public section

variable [Host] {fx fx' : Nat → Bool} {c : Ctx} {it : BitVec 64} {g g0 : Nat → BitVec 64} {tb : Option GPowHdr}
  {bl own xb : List Region} {σ σ0 : RtState} {d d0 : DataMem} {x : WalkState GPow} {es : List ProverAsm.Model.Trace.Emit}
  {A : Cut2} {Q : (Nat → BitVec 64) → DataMem → Prop} {st : MachineState}

/-- **The frame may start here.** -/
theorem _root_.ProverX64V3Clmul.Execute.SegRun.Top.Serial.Pred.PCore.ok (h : PCore c x es bl own tb σ d) (G : Lib c) (hg : BaseG c it g) (hfx : ∀ j < 45, fx j = true) :
    (px fx c it g tb bl own σ d).Ok where
  low := hfx
  placed := G.placed
  layout := G.layout
  table0 := G.pre.table.1
  g := hg
  sofar := h.sofar
  env := ((h.pre G.pre G.layout).env G.kit G.align h.sofar).1
  argsEnv := ((h.pre G.pre G.layout).env G.kit G.align h.sofar).2

/-- **The first cut**, nothing taken. -/
theorem _root_.ProverX64V3Clmul.Execute.SegRun.Top.Serial.Pred.PCore.at0 (h : PCore c x es bl own tb σ st.data.dmem) {P : (Nat → BitVec 64) → MachineData → Prop}
    (hA : At2 c.k c.m0 frameSize (Out c) NoH A P g st c.rel) (hdf : st.data.df = false)
    (hQ : Q g st.data.dmem) : (px fx c it g tb bl own σ st.data.dmem).At A [] Q g st :=
  { hA with p := ⟨fun _ _ ↦ rfl, hdf, ⟨σ, Since.refl h.sofar⟩, hQ⟩ }

/-- **A cut's ghosts as the start's**, more of them fixed or fewer. -/
theorem Px.At.re (h : (px fx c it g0 tb bl own σ0 d0).At A xb Q g st) :
    (px fx' c it g tb bl own σ0 d0).At A xb Q g st :=
  { h with p := ⟨fun _ _ ↦ rfl, h.p.2⟩ }

/-- **`PCore` at a cut after the start**, the blocks `xb` taken. `hw`: the frame's word `64` still has `IN_TASK`'s
address. -/
theorem _root_.ProverX64V3Clmul.Execute.SegRun.Top.Serial.Pred.PCore.since (h : PCore c x es bl own tb σ0 d0) (G : Lib c) (S : Since c tb (bl ++ own) σ0 d0 xb σ d)
    (hw : WordAt d (c.R + BitVec.ofNat 64 64) 8 (itOf c).toNat) : PCore c x es bl (xb ++ own) tb σ d := by
  have hmem : ∀ b, b ∈ bl ++ (xb ++ own) ↔ b ∈ xb ++ (bl ++ own) := fun b ↦ by
    simp only [List.mem_append]
    tauto
  have hpre := S.pre G.pre G.layout (fun _ ↦ Iff.rfl) h.sofar (h.pre G.pre G.layout)
  refine ⟨Merge.Sofar.congr S.sofar hmem, ⟨fun b hb ↦ (S.sofar.apart.2.2 b (S.sofar.live_of_lv ((hmem b).1 hb))).2.1, ?_⟩,
    (S.pool G.layout h.sofar h.site hw).sub fun b hb ↦ (hmem b).1 hb, going_of_pre hpre⟩
  have hp : (bl ++ (xb ++ own)).Perm (xb ++ (bl ++ own)) := by
    rw [← List.append_assoc, ← List.append_assoc]
    exact List.Perm.append_right _ List.perm_append_comm
  refine (List.Perm.pairwise_iff (fun h ↦ ProverX64V3Clmul.KeccakGkr.apart_symm h) hp).2
    (List.pairwise_append.mpr ⟨?_, h.apart.2, fun a ha b hb ↦ S.apart ha (h.sofar.live_of_lv hb)⟩)
  exact List.Pairwise.imp_of_mem (fun ha hb hne ↦ ProverX64V3Clmul.KeccakGkr.apart_of_pairwise S.sofar.apart.2.1
    (S.live ha) (S.live hb) hne) S.nodup

/-- `IN_TASK`'s word at a template. -/
theorem Px.At.inTask {X : Px fx} (h : X.At A xb Q g st) (hX : X.Ok) (hit : X.it = itOf X.c) {i' ret' : Nat}
    {regs' : List (Reg64 × Sym)} {words' : List Write} (hAe : A = sc i' regs' words' (ret := ret')) :
    WordAt st.data.dmem (X.c.R + BitVec.ofNat 64 64) 8 (itOf X.c).toNat := by
  have := (sc_headSlots h hAe (h.p.1.base hX)).inTask
  rwa [hit] at this

/-- **A cut without the frame's start**: `PHeld` there. -/
theorem Px.At.held (h : (px fx c (itOf c) g0 tb bl own σ0 d0).At A xb Q g st) (hC : PCore c x es bl own tb σ0 d0)
    (G : Lib c) (hX : (px fx c (itOf c) g0 tb bl own σ0 d0).Ok) {i' ret' : Nat} {regs' : List (Reg64 × Sym)}
    {words' : List Write} (hAe : A = sc i' regs' words' (ret := ret')) :
    ∃ σ, PHeld c (itOf c) x es bl (xb ++ own) tb σ A g st := by
  obtain ⟨σ, hS⟩ := h.p.2.2.1
  exact ⟨σ, { h with p := trivial }, h.p.1.base hX, h.p.2.1, hC.since G hS (h.inTask hX rfl hAe)⟩

end

end ProverX64V3Clmul.Execute.SegRun.Top.Serial
