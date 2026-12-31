module

public import ProverX64V3Clmul.Execute.ExecOnce.SegRunPost
public import ProverX64V3Clmul.Execute.ExecOnce.RowsHeld
public import ProverX64V3Clmul.Execute.ExecOnce.WalkKit
public import ProverX64V3Clmul.Execute.SegWalk.ShortNames
public import ProverX64V3Clmul.Execute.WalkMem.BareKit
import ProverAsm.Heavy

/-!
# A call of `segments::run` with few shared reads (x86-64)

`execute_once` gives `segments::run` its shared reads `R`, all the bytes of the caller's blocks. The names of a program and of its streams are short, but `R` does not say so.
`TightAt R plan prog r d`: at the call `d` the plan and the streams `r` need only some bytes `R'` of `R`. No `2 ^ 59` consecutive bytes are all in `R'`, and the program has no
functions and no lines.

- `tightKit R'`: the kit for these reads, for programs whose functions and lines have few bytes;
- `SegRunPre.tight`: the callee's precondition holds for it;
- `SegRunPostShared.wide`: its postcondition for `tightKit R'` gives the one for `R`.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open NativeRustcX64 ProverAsm.Runtime
open ProverAsm.Model.Execute
open ProverAsm.Statement.TranscriptTier (Region)
open ProverAsm.Contract.Prove.EntryImage (ExecVocab)
open ProverX64V3Clmul.Execute.WalkMem
open ProverX64V3Clmul.Hints (GPowHdr)
open LeanVM.Semantics (LeanIsaProgram)

@[expose] public section

/-- **The kit with the shared reads `R`**, for the plans of programs whose functions and lines have few bytes. -/
def tightKit [WalkMem.SitesLaw] (R : BitVec 64 → Prop) : MemWalkKit := (fixedKit R rowsHeld).bared

/-- **The bytes `R'` are enough for the plan and the streams `r` at the call `d`**, and few. -/
structure TightFor [WalkMem.SitesLaw] (R R' : BitVec 64 → Prop) (plan : Plan) (prog : LeanIsaProgram) (r : Array ProverAsm.Model.Execute.Stream) (d : MachineData) : Prop where
  few : SegWalk.NoLong R'
  sub : ∀ q, R' q → R q
  shared : ∃ ph, (tightKit R').Shared d.dmem (reg d .rsi) plan prog ph ∧ WordAt d.dmem (reg d .rdx + 728#64) 8 ph.program.toNat
  objs : ∀ {x es bl}, x.2.1.streams = r → ObjsAt (fixedKit R rowsHeld) d.dmem (reg d .rdx) (reg d .rcx) (reg d .r8) x es bl →
    ObjsAt (tightKit R') d.dmem (reg d .rdx) (reg d .rcx) (reg d .r8) x es bl

/-- **At the call `d`, few of the shared reads `R` are enough.** -/
def TightAt [WalkMem.SitesLaw] (R : BitVec 64 → Prop) (plan : Plan) (prog : LeanIsaProgram) (r : Array ProverAsm.Model.Execute.Stream) (d : MachineData) : Prop :=
  ∃ R', TightFor R R' plan prog r d

end

public section

theorem tightKit_reads [WalkMem.SitesLaw] (R : BitVec 64 → Prop) : (tightKit R).reads = R := rfl

theorem tightKit_bare [WalkMem.SitesLaw] (R : BitVec 64 → Prop) : BareKit (tightKit R) := (fixedKit R rowsHeld).bared_bare

variable {R R' : BitVec 64 → Prop}

/-- **`segments::run`'s precondition for the few reads.** -/
theorem SegRunPre.tight [WalkMem.SitesLaw] [Host] {E : DispatchEnv} {rt : Runtime} {S threads : Nat} {σ : RtState} {plan : Plan} {prog : LeanIsaProgram}
    {x : Mem ProverAsm.Model.Hints.GPow × Run × Array LeanVM.Semantics.KeccakState} {es : List ProverAsm.Model.Trace.Emit} {bl : List Region} {tb : Option GPowHdr} {m : MachineData}
    (h : SegRunPre (fixedKit R rowsHeld) E rt S σ plan prog threads x es bl tb m) (hT : TightFor R R' plan prog x.2.1.streams m) :
    SegRunPre (tightKit R') E rt S σ plan prog threads x es bl tb m :=
  { h with
    shared := hT.shared
    readsOk := fun p hp ↦ h.readsOk p (hT.sub p hp)
    readsGot := fun p hp ↦ h.readsGot p (hT.sub p hp)
    objs := hT.objs rfl h.objs
    wOk := fun p hp ↦
      have ⟨a, b, c, e⟩ := h.wOk p hp
      ⟨a, b, fun hx ↦ c (hT.sub p hx), e⟩
    errConsts := ⟨h.errConsts.1, h.errConsts.2.1, fun p hp ↦ ⟨(h.errConsts.2.2 p hp).1, fun hx ↦ (h.errConsts.2.2 p hp).2 (hT.sub p hx)⟩⟩
    roReads := fun p hp hx ↦ h.roReads p hp (hT.sub p hx) }

/-- **`walk::<Mem>`'s precondition for the few reads.** -/
theorem _root_.ProverX64V3Clmul.Execute.WalkMem.WalkMemPre.tight [WalkMem.SitesLaw] [Host] {rt : Runtime} {S : Nat} {σ : RtState} {plan : Plan} {prog : LeanIsaProgram}
    {x : Mem ProverAsm.Model.Hints.GPow × Run × Array LeanVM.Semantics.KeccakState} {es : List ProverAsm.Model.Trace.Emit} {stop : Stop} {bl : List Region} {tb : Option GPowHdr} {m : MachineData}
    (h : WalkMemPre (fixedKit R rowsHeld) rt S σ plan prog x es stop bl tb m) (hT : TightFor R R' plan prog x.2.1.streams m) : WalkMemPre (tightKit R') rt S σ plan prog x es stop bl tb m :=
  { h with
    shared := hT.shared
    readsOk := fun p hp ↦ h.readsOk p (hT.sub p hp)
    objs := hT.objs rfl h.objs
    wOk := fun p hp ↦
      have ⟨a, b, c, e⟩ := h.wOk p hp
      ⟨a, b, fun hx ↦ c (hT.sub p hx), e⟩
    errConsts := ⟨h.errConsts.1, h.errConsts.2.1, fun p hp ↦ ⟨(h.errConsts.2.2 p hp).1, fun hx ↦ (h.errConsts.2.2 p hp).2 (hT.sub p hx)⟩⟩ }

/-- A witness entry is there for more reads. -/
theorem entryVecAt_mono {d : DataMem} {a : BitVec 64} {vs : List LeanVM.Parameters.E} (hs : ∀ q, R' q → R q) (h : SegWalk.EntryVecAt R' d a vs) : SegWalk.EntryVecAt R d a vs := by
  obtain ⟨v, h1, h2, h3, h4, h5⟩ := h
  exact ⟨v, h1, h2, fun q hq ↦ hs _ (h3 q hq), h4, fun i hi ↦ ⟨(h5 i hi).1, fun q hq ↦ hs _ ((h5 i hi).2 q hq)⟩⟩

/-- **The objects for more reads.** -/
theorem objsAt_wide [WalkMem.SitesLaw] {d : DataMem} {ma ra la : BitVec 64} {x : Mem ProverAsm.Model.Hints.GPow × Run × Array LeanVM.Semantics.KeccakState} {es : List ProverAsm.Model.Trace.Emit}
    {bl : List Region} (hs : ∀ q, R' q → R q) (h : ObjsAt (tightKit R') d ma ra la x es bl) : ObjsAt (fixedKit R rowsHeld) d ma ra la x es bl := by
  obtain ⟨hm, hv, ent, hc, pcs, rh, hk, h1, h2, h3, h4⟩ := h
  refine ⟨hm, hv, ent, hc, pcs, rh, hk, h1, h2, fun i hi ↦ ⟨fun d' hag xs hxs j hj ↦ ?_, ?_⟩, h4⟩
  · exact entryVecAt_mono hs ((h3 i hi).1 d' (fun p hp ↦ hag p (hs p hp)) xs hxs j hj)
  · obtain ⟨q, sl, n1, n2, n3, n4, n5⟩ := (h3 i hi).2
    exact ⟨q, sl, n1, n2, n3, n4, fun j hj ↦ hs _ (n5 j hj)⟩

/-- **`walk::<Mem>`'s postcondition for more reads.** -/
theorem _root_.ProverX64V3Clmul.Execute.WalkMem.WalkMemPost.wide [WalkMem.SitesLaw] [Kraken.Labels] {rt : Runtime} {S : Nat} {σ : RtState} {plan : Plan} {prog : LeanIsaProgram}
    {x : Mem ProverAsm.Model.Hints.GPow × Run × Array LeanVM.Semantics.KeccakState} {es : List ProverAsm.Model.Trace.Emit} {stop : Stop} {bl : List Region} {m m' : MachineData} (hs : ∀ q, R' q → R q)
    (h : WalkMemPost (tightKit R') rt S σ plan prog x es stop bl m m') : WalkMemPost (fixedKit R rowsHeld) rt S σ plan prog x es stop bl m m' := by
  obtain ⟨⟨σ', bl', eb, tn, tb', h1, h2, h3, h4, h5, h6, h7, h8⟩, hh⟩ := h
  refine ⟨⟨σ', bl', eb, tn, tb', h1, h2, h3, h4, h5, h6, h7, ?_⟩, hh⟩
  rcases hw : (walk plan stop x.2.2 x.1 x.2.1 : Except ExecError (Bool × Mem ProverAsm.Model.Hints.GPow × Run × Array LeanVM.Semantics.KeccakState)) with e | ⟨b, m1, r1, ks1⟩
  · rw [hw] at h8
    exact h8
  · rw [hw] at h8
    exact ⟨h8.1, objsAt_wide hs h8.2.1, h8.2.2⟩

/-- **`segments::run`'s postcondition for more reads.** -/
theorem SegRunPostShared.wide [WalkMem.SitesLaw] [Kraken.Labels] {V : ExecVocab} {rt : Runtime} {S threads : Nat} {σ : RtState} {H : BitVec 64 → Prop} {plan : Plan} {prog : LeanIsaProgram}
    {x : Mem ProverAsm.Model.Hints.GPow × Run × Array LeanVM.Semantics.KeccakState} {es : List ProverAsm.Model.Trace.Emit} {bl : List Region} {m m' : MachineData}
    (hs : ∀ q, R' q → R q) (h : SegRunPostShared (tightKit R') V rt S σ H plan prog threads x es bl m m') :
    SegRunPostShared (fixedKit R rowsHeld) V rt S σ H plan prog threads x es bl m m' := by
  obtain ⟨σ', H', bl', eb, h1, r, h2, h3⟩ := h
  refine ⟨σ', H', bl', eb, h1, r, h2, ?_⟩
  rcases r with e | ⟨_ | y⟩
  · exact h3
  · obtain ⟨a1, ⟨z, es', a2⟩, a3⟩ := h3
    exact ⟨a1, ⟨z, es', objsAt_wide hs a2⟩, a3⟩
  · obtain ⟨a1, ⟨rows, a2, a3⟩, a4⟩ := h3
    exact ⟨a1, ⟨rows, a2, objsAt_wide hs a3⟩, a4⟩

end

end ProverX64V3Clmul.Execute.ExecOnce

#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.SegRunPre.tight
#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.SegRunPostShared.wide
#guard_axioms ProverX64V3Clmul.Execute.WalkMem.WalkMemPre.tight
#guard_axioms ProverX64V3Clmul.Execute.WalkMem.WalkMemPost.wide
