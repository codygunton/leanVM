module

public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.EvStep
public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.EventModelDef
public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.InWalk
public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.DeltaBucket

/-!
# The merge's events in `segments::run` (x86-64): an event's values and its step in the model

- `EvSkip F a b`: whether the merge skips cell `a` (the next segment's first frame), for every run of the pass;
  `EvM.skips`: from the frame's words `160` and `36`;
- `EvM.step`: the event done, the model at the memory its replay gives;
- `EvCur`: the loop's registers while an event is replayed;
- `EvRead`, `EvS.read`: at the event's read (`3070`), the values its walk loads.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Merge

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverAsm.Model.Execute (WalkState Mem)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Segments (SegOut Event inRange replay)
open ProverX64V3Clmul.Execute.SegRun (EventAt)

@[expose] public section

/-- **A fact about output `j` in every run of the pass**: its segment as the merge replays its events, and whether it is
the last. -/
def EvAll [Host] (F : EvFix) (Q : (Nat → Bool) → Prop) : Prop :=
  ∀ (s' : WalkState GPow) (gs : List SegOut) (w : WalkState GPow) (g : SegOut),
    ProverAsm.Model.Segments.RunSegs (ProverAsm.Model.Segments.segMachine F.c.plan) F.p (Pass.bs F.n F.c.threads) 0 F.yp
      (some (s', gs)) → gs[F.j]? = some g →
    Q (skipOf (midSeg w.1 g (lastOf F.j gs.length)) (lastOf F.j gs.length))

/-- **Whether the merge skips cell `a`** is `b`. -/
def EvSkip [Host] (F : EvFix) (a : Nat) (b : Bool) : Prop := EvAll F fun sk ↦ sk a = b

/-- **The event `v`'s replay on `m` is a store** of `w` to cell `x` of `mo` (`m`, or `m` grown for `x`). -/
def EvPutOf [Host] (F : EvFix) (v : Event) (m mo : Mem GPow) (x : Nat) (w : LeanVM.Parameters.E) : Prop :=
  EvAll F fun sk ↦ replay sk m v = (mo.put x w).toOption

/-- **The loop's registers while an event is replayed**: `K` events left after it, R13 at its byte `8`. -/
def EvCur [Host] (F : EvFix) (K : Nat) (m : MachineData) : Prop := EvReg F.c K (reg m .r13 + 24#64) m

end

public section

variable [Host] {F : EvFix} {A : Cut2} {xb : List Region} {l : List Event} {m m' mo : Mem GPow}
  {g : Nat → BitVec 64} {st : MachineState} {v : Event}

/-- **The event done**: the model's equation at the memory `m'` its replay gives. -/
theorem EvM.step [ObPin] (h : EvM F A xb (v :: l) m mo g st) (hr : EvAll F fun sk ↦ replay sk m v = some m') :
    EvM F A xb l m' mo g st := by
  obtain ⟨hg, ⟨bl, σ, tb, hE⟩, hA, h176⟩ := h
  refine ⟨hg, ⟨bl, σ, tb, { hE with room := fun k ↦ ?_, model := ?_ }⟩, hA, h176⟩
  · obtain ⟨s', gs, w, gj, ob, obl, hO, -⟩ := hE.model
    have h1 := ProverAsm.Model.Segments.replay_links (hr s' gs w gj hO.segs hO.gj') k
    have h2 := hE.room k
    unfold ProverAsm.Model.Segments.linkEvents at h2 ⊢
    rw [List.countP_cons] at h2
    omega
  · obtain ⟨s', gs, w, gj, ob, obl, hO, hl, hmg, hobj⟩ := hE.model
    exact ⟨s', gs, w, gj, ob, obl, hO, (List.suffix_cons v l).trans hl,
      hmg.trans (mergeEvs_some (hr s' gs w gj hO.segs hO.gj')), hobj⟩

/-- **The next segment's first frame** in the frame's words: from `lo` (`160`) to `hi` (`36`), the cells skipped. -/
theorem EvM.skips [ObPin] (h : EvM F A xb l m mo g st) : ∃ lo hi : Nat, lo < 2 ^ 32 ∧ hi < 2 ^ 32 ∧
    WordAt st.data.dmem (F.c.R + 160#64) 4 lo ∧ WordAt st.data.dmem (F.c.R + 36#64) 4 hi ∧
      ∀ a, EvSkip F a (inRange (lo, hi) a) := by
  obtain ⟨bl, σ, tb, hE⟩ := h.ev
  obtain ⟨s', gs, w, gj, ob, obl, hO, -, -, -⟩ := hE.model
  obtain ⟨w1, w2⟩ := hE.held.2 s' gs gj hO.segs hO.gj'
  have lt : ∀ {a : BitVec 64} {x : Nat}, WordAt st.data.dmem a 4 x → x < 2 ^ 32 := fun hx ↦ by
    rw [← hx.2]
    exact (wordOf_lt_pow _ _ 4).trans_eq (by norm_num)
  refine ⟨_, _, lt w1, lt w2, w1, w2, fun a s2 gs2 w2' g2 h1 h2 ↦ ?_⟩
  obtain ⟨u1, u2⟩ := hE.held.2 s2 gs2 g2 h1 h2
  show inRange (heldOf g2 (lastOf F.j gs2.length)) a = _
  rw [show heldOf g2 (lastOf F.j gs2.length) = ((heldOf g2 (lastOf F.j gs2.length)).1, (heldOf g2 _).2) from rfl,
    ← u1.2, ← u2.2, w1.2, w2.2]

/-- **At the event's read** (`3070`): the frame's two words and the event's three, as the walk loads them. -/
theorem EvS.read [ObPin] (h : EvS F cEv l m g st) {lo hi : Nat} (h160 : WordAt st.data.dmem (F.c.R + 160#64) 4 lo)
    (h36 : WordAt st.data.dmem (F.c.R + 36#64) 4 hi) :
    (Sym.load 0 168 4).eval (cEv.envAt F.c.k g st.data) = BitVec.ofNat 64 lo ∧
      (Sym.load 0 44 4).eval (cEv.envAt F.c.k g st.data) = BitVec.ofNat 64 hi ∧
      ∀ {o n x : Nat}, WordAt st.data.dmem (g 46 + BitVec.ofNat 64 o) n x →
        (Sym.load 14 o n).eval (cEv.envAt F.c.k g st.data) = BitVec.ofNat 64 x := by
  have hR := regions_of h.base (C := cEv) (rest := [outR, (46, 32)]) rfl
  have h0 : (cEv.envAt F.c.k g st.data).base 0 = F.c.R - 8#64 :=
    Env.base_eq (n := 2456) (show (cEv.regions g)[0]? = _ by rw [hR]; rfl)
  have h14 : (cEv.envAt F.c.k g st.data).base 14 = g 46 :=
    Env.base_eq (n := 32) (show (cEv.regions g)[14]? = _ by rw [hR]; rfl)
  exact ⟨frame_loadK h0 h160, frame_loadK h0 h36, fun hx ↦ SegWalk.Arith.Back.Get.load_of h14 hx⟩

end

end ProverX64V3Clmul.Execute.SegRun.Top.Merge
