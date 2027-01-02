module

public import ProverX64V3Clmul.Execute.SegRun.Top.Fences
public import ProverX64V3Clmul.Runtime.FailStop
public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.EvKinds

/-!
# The merge's events in `segments::run` (x86-64): the stage

`events_stage`: from the links moved (`EvAt` at `3022`, every event left) to every event replayed (`EvAt` at `3480`, no
event left), to a failed event (`FailA`, `4339`), or to a stop of a callee.

The loop's invariant at its head (`3064`), the events `l` left on memory `m`:

- `EvS F (evJ 3064) l m g st`: `EvAt` at `3064`: the objects hold `m`, output `j` its segment with the links taken, `l`
  is a suffix of the segment's events, and the model's merge of output `j` is the replay of `l` on `m`, then its end;
- `EvCur F l.length st.data`: R13 is 8 bytes into the event before the next one, R14 the end of the events' `Vec`, of
  which `l.length` are left.

An event leaves the invariant at the memory its replay gives; one whose replay fails goes to `FailA`: the merge of
output `j` is `none`, the objects hold some memory (a part of the store may be done), output `j` its segment.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Merge

open ProverX64V3Clmul.Runtime (FailStop)
open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverAsm.Model.Execute (WalkState Mem)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Segments (Prediction Arg Event)
open ProverX64V3Clmul.Hints (GPowHdr)
open ProverX64V3Clmul.Trace (ofNat_toNat')
open ProverX64V3Clmul.Execute.SegmentsRun
open ProverX64V3Clmul.Execute.SegRun (slot)

@[expose] public section

/-- **The events' end**: every event replayed (`EvAt` at `3480`, the counts' cut), the merge failed (`FailA` at `4339`),
or a stop. -/
def EventsEnd [ObPin] [Host] (c : Ctx) (it : BitVec 64) (s t yp : WalkState GPow) (p : Prediction Arg) (n j : Nat)
    (es' : List ProverAsm.Model.Trace.Emit) (own ab : List Region) (st : MachineState) : Prop :=
  FailStop (Failed c p n yp ∧ ¬ BareMerge c) st ∨
    (∃ (bl : List Region) (σ : RtState) (tb : Option GPowHdr) (m : Mem GPow) (g : Nat → BitVec 64), BaseG c it g ∧
      EvAt c 3480 s t yp p n j es' bl own ab σ tb [] m st ∧
      At2 c.k c.m0 Serial.frameSize (Out c) NoH cCounts0 (fun _ _ ↦ True) g st c.rel) ∨
    ∃ (bl : List Region) (σ : RtState) (tb : Option GPowHdr), FailA c s t yp p n j es' bl own ab σ tb st

end

public section

variable [Host] {c : Ctx} {i : Nat} {s t yp : WalkState GPow} {p : Prediction Arg} {n j : Nat}
  {es' : List ProverAsm.Model.Trace.Emit} {bl own ab : List Region} {σ : RtState} {tb : Option GPowHdr}
  {l : List Event} {m : Mem GPow} {st : MachineState} {it : BitVec 64} {g : Nat → BitVec 64}

/-- **Output `j`'s address** at a cut with its window: the frame's word `176` (the cut's alias). -/
theorem EvAt.outWord [ObPin] (h : EvAt c i s t yp p n j es' bl own ab σ tb l m st) (hg : BaseG c it g) {A : Cut2}
    {P : (Nat → BitVec 64) → MachineData → Prop} (hA : At2 c.k c.m0 Serial.frameSize (Out c) NoH A P g st c.rel)
    {rest : List (Nat × Nat)} (hrs : A.rs = Serial.baseRs ++ outR :: rest)
    (hal : A.S.aliases.lookup (fl 176 8) = some (13, 0)) : WordAt st.data.dmem (c.R + 176#64) 8 (g 45).toNat := by
  have hRg := regions_of hg hrs
  set E := A.envAt c.k g st.data
  have hb0 : E.base 0 = c.R - 8#64 := Env.base_eq (n := 2456) (show (A.regions g)[0]? = _ by rw [hRg]; rfl)
  have hb13 : E.base 13 = g 45 := Env.base_eq (n := 584) (show (A.regions g)[13]? = _ by rw [hRg]; rfl)
  obtain ⟨_, _, _, _, ob, _, hO, -⟩ := h.model
  have hw := hO.words.2.2.2.2
  have e1 : (fl 176 8).eval E = slot ob j := (frame_load hb0 (o := 176) hw).trans (ofNat_toNat' _)
  have e2 : (fl 176 8).eval E = g 45 := by
    rw [show (fl 176 8).eval E = E.base 13 + BitVec.ofInt 64 0 from hA.m.aliases (fl 176 8) 13 0 hal, hb13]
    exact BitVec.add_zero _
  rw [← e2, e1]
  exact hw

/-- **The loop** from its head (`3064`), by induction on the events left. -/
theorem events_loop [ObPin] {F : EvFix} (C : EvCallees F.c) (D : EvDrops F.c) (hp : PlacedBut 3626 code F.c.k) (hL : Layout F.c)
    (hK : KitImage F.c) (l : List Event) : ∀ {m : Mem GPow} {g : Nat → BitVec 64} {st : MachineState},
    EvS F (evJ 3064) l m g st → EvCur F l.length st.data →
    Eventually (step1 Host.exe) (EventsEnd F.c F.it F.s F.t F.yp F.p F.n F.j F.es' F.own F.ab) st := by
  induction l with
  | nil =>
    intro m g st h hcur
    obtain ⟨hg, ⟨bl, σ, tb, hE⟩, hA, h176⟩ := h
    exact evHead_step hp hL hK (evMid_iff.mp hE) hg hA h176 hcur
      (fun g' st' _ h1 h2 h3 ↦ .done _ (.inr (.inl ⟨bl, σ, tb, m, g', h1, h2, h3⟩)))
      fun v l' _ _ e ↦ by cases e
  | cons v l ih =>
    intro m g st h hcur
    obtain ⟨hg, ⟨bl, σ, tb, hE⟩, hA, h176⟩ := h
    refine evHead_step hp hL hK (evMid_iff.mp hE) hg hA h176 hcur (fun _ _ e ↦ by cases e) ?_
    rintro v' l' g' st' e h1 h2 h3 - h5 h6 h7
    obtain ⟨rfl, rfl⟩ := List.cons.inj e
    exact ev_step C D hp hL hK ⟨h1, ⟨bl, σ, tb, evMid_iff.mpr h2⟩, h3, h2.outWord h1 h3 (rest := [(46, 32)]) rfl rfl⟩
      h7 h5 h6 (fun _ ↦ .inl) (fun _ _ _ ↦ ih) fun _ st1 hF ↦ .done _ (.inr (.inr hF.2.1))

/-- **The events of output `j`'s segment** (`3022` to `3480`), all of them left (`hall`, by the `Vec`'s length at output
`j`'s byte `304`): replayed on memory in order, or the merge of output `j` fails, or a callee stops. -/
theorem events_stage [ObPin] (C : EvCallees c) (D : EvDrops c) (hp : PlacedBut 3626 code c.k) (hL : Layout c) (hK : KitImage c)
    (hg : BaseG c it g) (h : EvAt c 3022 s t yp p n j es' bl own ab σ tb l m st)
    (hA : At2 c.k c.m0 Serial.frameSize (Out c) NoH cEvents0 (fun _ _ ↦ True) g st c.rel)
    (hall : ∀ (o : BitVec 64) (N : Nat), WordAt st.data.dmem (c.R + 176#64) 8 o.toNat →
      WordAt st.data.dmem (o + BitVec.ofNat 64 304) 8 N → l.length = N) :
    Eventually (step1 Host.exe) (EventsEnd c it s t yp p n j es' own ab) st := by
  let F : EvFix := ⟨c, it, s, t, yp, p, n, j, es', own, ab⟩
  have h176 := h.outWord hg hA (rest := []) rfl rfl
  refine evStart_step hp hL hK h hg hA h176 (fun N ↦ hall _ N h176)
    (fun g' st' _ h1 h2 h3 ↦ .done _ (.inr (.inl ⟨bl, σ, tb, m, g', h1, h2, h3⟩))) ?_
  rintro v l' g' st' rfl h1 h2 h3 - h5 h6 h7
  exact ev_step (F := F) C D hp hL hK
    ⟨h1, ⟨bl, σ, tb, evMid_iff.mpr h2⟩, h3, h2.outWord h1 h3 (rest := [(46, 32)]) rfl rfl⟩ h7 h5 h6 (fun _ ↦ .inl)
    (fun _ _ _ ↦ events_loop (F := F) C D hp hL hK l') fun _ st1 hF ↦ .done _ (.inr (.inr hF.2.1))

end

#guard_axioms events_stage

end ProverX64V3Clmul.Execute.SegRun.Top.Merge
