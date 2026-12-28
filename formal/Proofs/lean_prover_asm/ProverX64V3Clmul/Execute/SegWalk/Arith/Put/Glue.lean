module

public import ProverX64V3Clmul.Execute.SegWalk.RunCallees
public import ProverX64V3Clmul.Execute.SegWalk.Arith.Put.Setup
public import ProverX64V3Clmul.Execute.SegWalk.Put.Held
public import ProverX64V3Clmul.Execute.SegWalk.FrameAddress.Call
public import ProverX64V3Clmul.Execute.SegWalk.SpreadArgs

/-!
# `walk::<Segment>`'s `Xor`/`Mul` handler (x86-64), `put`: the steps' glue

- `SegStep.then_writes`: a step, then the machine's own writes at the same RSP, is a step;
- `frame_not_own`, `frame_got`: the frame's bytes are not the runtime's after a step from the
  piece's entry, nor its GOT slots;
- `stepped_write`: `Stepped` carried over the machine's own writes;
- `cut_word`: a known word of a cut's region as a word in memory.
-/

namespace ProverX64V3Clmul.Execute.SegWalk

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverAsm.Model.Segments (SegMem)
open ProverAsm.Model.Hints (GPow)

public section

variable [Kraken.Labels] {rt : Runtime} {S : Nat} {σ σ' : RtState} {sa : BitVec 64}
  {h h' : SegHdrs} {s s' s'' : SegMem GPow} {pg : Nat → BitVec 64} {pgt ga : BitVec 64} {n : Nat}
  {gh : GPowHdr} {tb tb' : Option GPowHdr} {W : BitVec 64 → Prop} {m m1 m2 : MachineData}

/-- **A step, then the machine's own writes**, at the step's RSP, outside the runtime's memory and
its GOT slots, to a machine `s''` held in the same tables: one step. -/
theorem SegStep.then_writes {Y : BitVec 64 → Prop}
    (hs : SegStep rt S σ sa h s pg pgt ga n gh tb W σ' h' s' tb' m m1)
    (hl : LiveApart σ m.dmem) (hb : BlocksLive σ m.dmem h.blocks) (hr : rspOf m1 = rspOf m)
    (hk : Kept m1.dmem m2.dmem) (hw : SameOutside m1.dmem m2.dmem Y)
    (hY : ∀ p, Y p → SegW sa h' s'.seg pg n p ∨ W p) (hown : ∀ p, Y p → ¬ σ'.own p)
    (hgot : ∀ l ∈ runtimeSyms, ∀ i < 8, ¬ Y (gotAddr l + BitVec.ofNat 64 i))
    (hh : SegHeld σ' m2.dmem sa h' s'' pg pgt ga n gh tb') (hg : s''.mem.g = s'.mem.g)
    (ho : s'.seg.own = s.seg.own) (hYm : ∀ p, Y p → (m1.dmem.get? p).isSome) :
    SegStep rt S σ sa h s pg pgt ga n gh tb W σ' h' s'' tb' m m2 := by
  have h2 : SegStep rt S σ' sa h' s' pg pgt ga n gh tb' W σ' h' s'' tb' m1 m2 :=
    SegStep.of_writes hs.frame.2.1 hs.frame.2.2.1 hs.frame.2.2.2.2.2.1 hs.held.live hk hw hY hown
      hgot hh hg hYm
  refine (SegStep.trans hl hb hs h2 ho fun p h1 h2 ↦ absurd ?_ h2).mono fun p hp ↦ hp.elim id id
  unfold scratchRet at h1 ⊢
  rwa [hr]

end

end ProverX64V3Clmul.Execute.SegWalk

namespace ProverX64V3Clmul.Execute.SegWalk.Arith.Put

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegWalk.FrameAddress (Out NoH)
open ProverAsm.Model.Segments (SegMem)
open ProverAsm.Model.Hints (GPow)

public section

variable [Host] {k : Nat} {X : PCtx}

/-- **A frame byte is not the runtime's** after a step from the piece's entry. -/
theorem frame_not_own (H : PPre X) {σ2 : RtState} {h2 : SegHdrs} {s' : SegMem GPow}
    {tb2 : Option GPowHdr} {W : BitVec 64 → Prop} {d : MachineData}
    (hs : SegStep X.c.rt (X.c.S + 8) X.σ1 X.c.sa X.h1 X.s X.c.pg X.c.pgt X.c.ga X.c.n X.c.gh X.tb1
      W σ2 h2 s' tb2 X.m d) {p : BitVec 64} (hp : InRange (frameReg X.c.R).1 (frameReg X.c.R).2 p) :
    ¬ σ2.own p := fun ho ↦ by
  have hF := H.frame
  rcases hs.own ho with h | h | ⟨b, hb, hpb⟩
  · exact hF.notOwned p ⟨_, List.mem_singleton_self _, hp⟩ h
  · exact ProverX64V3Clmul.KeccakGkr.not_isNone_of_isSome (mapped_byte hF.mapped hp) h
  · exact ProverX64V3Clmul.KeccakGkr.not_inRange_of_apart' hF.noWrap
      (H.on.held.disj.1 b (mem_segRegions hb)) (hF.seg b (mem_segRegions hb)) hp hpb

/-- **`Stepped` over the machine's own writes**: memory changed only in `Y`, the segment's bytes
(`SegW` of the step's tables) or the piece's frame bytes, to a machine `s''` held in the same
tables with `Q'`. -/
theorem stepped_write (H : PPre X) {fr : List (Nat × Nat)} {s' s'' : SegMem GPow}
    {Q Q' : SegHdrs → Prop} {d1 d2 : MachineData} (hst : Stepped X fr s' Q d1) (hr : rspOf d1 = X.c.R)
    (hk : Kept d1.dmem d2.dmem) {Y : BitVec 64 → Prop} (hw : SameOutside d1.dmem d2.dmem Y)
    (hY : ∀ p, Y p → (InRange X.c.sa segBytes p ∨ InRange (frameReg X.c.R).1 (frameReg X.c.R).2 p)
      ∧ (InRange (frameReg X.c.R).1 (frameReg X.c.R).2 p → WP X fr p))
    (hh : ∀ σ2 h2 tb2, SegStep X.c.rt (X.c.S + 8) X.σ1 X.c.sa X.h1 X.s X.c.pg X.c.pgt X.c.ga X.c.n
      X.c.gh X.tb1 (WP X fr) σ2 h2 s' tb2 X.m d1 → Q h2 →
      SegHeld σ2 d2.dmem X.c.sa h2 s'' X.c.pg X.c.pgt X.c.ga X.c.n X.c.gh tb2 ∧ Q' h2)
    (hg : s''.mem.g = s'.mem.g) (ho : s'.seg.own = X.s.seg.own) : Stepped X fr s'' Q' d2 := by
  obtain ⟨σ2, h2, tb2, hs, hq⟩ := hst
  obtain ⟨hh2, hq'⟩ := hh σ2 h2 tb2 hs hq
  refine ⟨σ2, h2, tb2, hs.then_writes H.on.rt.2.2.1 H.on.held.live (by rw [hr, H.mid.rsp]) hk hw
    (fun p hp ↦ ?_) (fun p hp ↦ ?_) (fun l hl i hi hp ↦ ?_) hh2 hg ho (fun p hp ↦ ?_), hq'⟩
  · rcases (hY p hp).1 with h | h
    · exact .inl (.inl h)
    · exact .inr ((hY p hp).2 h)
  · rcases (hY p hp).1 with h | h
    · exact hs.held.notOwned p ⟨_, List.mem_cons_self, h⟩
    · exact frame_not_own H hs h
  · rcases (hY _ hp).1 with h | h
    · exact H.on.held.got _ List.mem_cons_self l hl i hi h
    · exact H.frame.got l hl i hi h
  · rcases (hY p hp).1 with h | h
    · exact mapped_byte (hs.held.mapped _ List.mem_cons_self) h
    · exact H.frame.mapped_step H.on.held.disj hs h

/-- **A known word of a cut's region** at `off`, `n` bytes, its value `x`: the word at the region's
base plus `off`. -/
theorem cut_word {B : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
    {st : MachineState} {m0 : MachineData} {Out : BitVec 64 → Prop}
    {Hh : (Nat → BitVec 64) → BitVec 64 → Prop} (hA : At2 k m0 8 Out Hh B P g st)
    {r off n : Nat} {v : Sym} (hw : ⟨r, off, n, v⟩ ∈ B.words) {x : Nat}
    (hx : (v.eval (B.envAt k g st.data)).toNat = x) (hxn : x < 256 ^ n) :
    WordAt st.data.dmem ((B.envAt k g st.data).base r + BitVec.ofNat 64 off) n x := by
  refine wordAt_of_digits hxn fun i hi ↦ ?_
  have := hA.m.known ⟨r, off, n, v⟩ hw i hi
  rw [BitVec.ofNat_add, ← BitVec.add_assoc] at this
  refine this.trans ?_
  rw [Sym.byteOf, hx, Nat.pow_mul]

/-- **A byte of the frame's region** (region 0, based at `R - 8`) at offsets `[lo, hi)`: the
range from `R + (lo - 8)`, a frame byte. -/
theorem lim0_in (H : PPre X) {a : BitVec 64} {lo hi : Nat} (hlo : 8 ≤ lo) (hhi : hi ≤ 2808)
    (h1 : (X.c.R - 8#64).toNat + lo ≤ a.toNat) (h2 : a.toNat < (X.c.R - 8#64).toNat + hi) :
    InRange (X.c.R + BitVec.ofNat 64 (lo - 8)) (hi - lo) a ∧
      InRange (frameReg X.c.R).1 (frameReg X.c.R).2 a := by
  have hnwF : NoWrap (X.c.R - 8#64) 2808 := H.frame.noWrap
  unfold NoWrap at hnwF
  have e := ProverX64V3Clmul.KeccakGkr.toNat_add_of_lt (a := X.c.R - 8#64) (i := lo) (by omega)
  rw [FrameAddress.sub8_add _ _ hlo] at e
  refine ⟨?_, ?_⟩
  · rw [ProverX64V3Clmul.Runtime.inRange_iff (by rw [e]; omega), e]
    omega
  · show InRange (X.c.R - 8#64) 2808 a
    rw [ProverX64V3Clmul.Runtime.inRange_iff (by omega)]
    omega

/-- **A byte of the segment's region** (region 1, based at `sa`) at offsets `[lo, hi)`: the range
from `sa + lo`, a byte of the segment. -/
theorem lim1_in (H : PPre X) {a : BitVec 64} {lo hi : Nat} (hhi : hi ≤ 272)
    (h1 : X.c.sa.toNat + lo ≤ a.toNat) (h2 : a.toNat < X.c.sa.toNat + hi) :
    InRange (X.c.sa + BitVec.ofNat 64 lo) (hi - lo) a ∧ InRange X.c.sa segBytes a := by
  have hnwS : NoWrap X.c.sa segBytes := H.on.held.disj.1 _ List.mem_cons_self
  unfold NoWrap segBytes at hnwS
  have e := ProverX64V3Clmul.KeccakGkr.toNat_add_of_lt (a := X.c.sa) (i := lo) (by omega)
  refine ⟨?_, ?_⟩
  · rw [ProverX64V3Clmul.Runtime.inRange_iff (by rw [e]; omega), e]
    omega
  · rw [ProverX64V3Clmul.Runtime.inRange_iff (by unfold segBytes; omega)]
    unfold segBytes
    omega

/-- **A frame byte is off the machine's footprint** after a step from the piece's entry. -/
theorem frame_not_foot (H : PPre X) {σ2 : RtState} {h2 : SegHdrs} {s' : SegMem GPow}
    {tb2 : Option GPowHdr} {W : BitVec 64 → Prop} {d : MachineData}
    (hs : SegStep X.c.rt (X.c.S + 8) X.σ1 X.c.sa X.h1 X.s X.c.pg X.c.pgt X.c.ga X.c.n X.c.gh X.tb1
      W σ2 h2 s' tb2 X.m d) {p : BitVec 64} (hp : InRange (frameReg X.c.R).1 (frameReg X.c.R).2 p) :
    ¬ Foot X.c.sa h2 s' X.c.pg X.c.pgt X.c.ga X.c.n X.c.gh tb2 p := by
  obtain ⟨hF, -⟩ := FrameOk.of_step H.on H.frame H.lk hs
  have hH := hs.held
  rintro (⟨r, hr, hpr⟩ | (h | ⟨x, hx, r, hr, hin⟩) | ⟨e, he, hpe⟩)
  · exact ProverX64V3Clmul.KeccakGkr.not_inRange_of_apart' hF.noWrap (hH.disj.1 r hr)
      (hF.seg r hr) hp hpr
  · exact ProverX64V3Clmul.KeccakGkr.not_inRange_of_apart' hF.noWrap hH.table.2.1
      (hF.table _ List.mem_cons_self).1 hp h
  · have ht := hH.table
    rw [hx] at ht
    exact ProverX64V3Clmul.KeccakGkr.not_inRange_of_apart' hF.noWrap
      (ht.2.2.2.2.2.2.2.2.1.1 r (List.mem_cons_of_mem _ hr))
      ((hF.table _ List.mem_cons_self).2 x hx r hr) hp hin
  · exact ProverX64V3Clmul.KeccakGkr.not_inRange_of_apart' hF.noWrap (hH.empty e he).1
      (hF.empty e he) hp hpe

/-- **RSP at a cut over the frame**, RSP `ptr 0 8`: `R`. -/
theorem cut_rsp {B : Cut2} {rest : List (Nat × Nat)} (hrs : B.rs = rs ++ rest)
    (hrsp : B.S.reg .rsp = some (.ptr 0 8)) {P : (Nat → BitVec 64) → MachineData → Prop}
    {Hh : (Nat → BitVec 64) → BitVec 64 → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k X.m 8 (Out (pctx X)) Hh B P g st)
    (hg : Gh X g) : rspOf st.data = X.c.R := by
  show st.data.regs.get64 .rsp = _
  rw [hA.m.regs .rsp _ hrsp]
  show (B.envAt k g st.data).base 0 + BitVec.ofInt 64 8 = X.c.R
  rw [(base_rs (k := k) hrs).1, hg.base]
  exact BitVec.sub_add_cancel _ _

/-- **The kept ghosts across an edge** whose new ghosts `σ` are none of them. -/
theorem Gh.over {g : Nat → BitVec 64} (hg : Gh X g) {σ : List (Nat × Sym)}
    (hσ : ∀ j ∈ keptGh, σ.lookup j = none) {B : Cut2} {d : MachineData} :
    Gh X (gOf σ (B.envAt k g d)) := by
  have e : ∀ j ∈ keptGh, gOf σ (B.envAt k g d) j = g j := fun j hj ↦ by
    simp only [gOf, sv, hσ j hj, Option.getD_none]
    rfl
  exact ⟨(e 17 (by decide)).trans hg.base, (e 20 (by decide)).trans hg.sa,
    (e 30 (by decide)).trans hg.v0, (e 31 (by decide)).trans hg.v1,
    (e 32 (by decide)).trans hg.v2, (e 33 (by decide)).trans hg.t,
    (e 40 (by decide)).trans hg.own0, (e 41 (by decide)).trans hg.own1,
    (e 42 (by decide)).trans hg.own2, (e 43 (by decide)).trans hg.own3,
    (e 44 (by decide)).trans hg.used, (e 45 (by decide)).trans hg.pgt,
    (e 46 (by decide)).trans hg.n⟩

omit [Host] in
/-- New ghosts with keys `ks`, none kept. -/
theorem lookup_none {σ : List (Nat × Sym)} {ks : List Nat} (hk : σ.map Prod.fst = ks)
    (hd : ∀ j ∈ ks, j ∉ keptGh) : ∀ j ∈ keptGh, σ.lookup j = none := by
  intro j hj
  induction σ generalizing ks with
  | nil => rfl
  | cons q σ ih =>
    subst hk
    have hne : ¬ (j == q.1) = true := fun h ↦ by
      rw [beq_iff_eq] at h
      subst h
      exact hd _ List.mem_cons_self hj
    simp only [List.lookup, hne]
    exact ih rfl fun j' hj' ↦ hd j' (List.mem_cons_of_mem _ hj')

/-- **A piece's frame ranges** lie in the frame. -/
@[expose] def FrIn (X : PCtx) (fr : List (Nat × Nat)) : Prop :=
  ∀ q ∈ fr, ∀ p, InRange (X.c.R + BitVec.ofNat 64 q.1) q.2 p →
    InRange (frameReg X.c.R).1 (frameReg X.c.R).2 p

/-- The return slot at `R - 8` is a frame byte. -/
theorem slot_frame (H : PPre X) {p : BitVec 64} (hp : InRange (X.c.R - 8#64) 8 p) :
    InRange (frameReg X.c.R).1 (frameReg X.c.R).2 p :=
  inRange_of_off (o := 0) (k := 8) (a := X.c.R - 8#64) (n := 2808) H.frame.noWrap (by decide)
    (by rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]; exact hp)

/-- **A piece's writes are no read-only data.** -/
theorem WP_ro (H : PPre X) {fr : List (Nat × Nat)} (hfr : FrIn X fr) {p : BitVec 64}
    (hW : WP X fr p) : ¬ RoByte p := by
  intro hro
  have hnwF : NoWrap (frameReg X.c.R).1 (frameReg X.c.R).2 := H.frame.noWrap
  have hf : scratchRet X.m (X.c.S + 8) p ∨ InRange (frameReg X.c.R).1 (frameReg X.c.R).2 p := by
    rcases hW with hs | hs | ⟨q, hq, hin⟩
    · exact .inl hs
    · exact .inr (slot_frame H hs)
    · exact .inr (hfr q hq p hin)
  have O := H.on
  rcases hf with hs | hf
  · obtain ⟨x, hx, -, hca, -⟩ := O.ro hro
    exact ProverX64V3Clmul.KeccakGkr.not_inRange_of_apart' hca.1 (stack_noWrap O.rt.1) hca.2.1 hx hs
  · have F := H.frame
    rcases hro with ((⟨l, hl, hin⟩ | hin) | hin | ⟨x, hx, hin⟩ | ⟨x, hx, hin⟩ | ⟨x, hx, hin⟩)
    · exact ProverX64V3Clmul.KeccakGkr.not_inRange_of_apart' (O.consts.1 l hl).2.2.1 hnwF
        (F.lookups l hl _ List.mem_cons_self) hin hf
    · rcases hin with hin | hin
      · exact ProverX64V3Clmul.KeccakGkr.not_inRange_of_apart' O.consts.2.2.1 hnwF F.frob hin hf
      · exact ProverX64V3Clmul.KeccakGkr.not_inRange_of_apart' O.consts.2.1.2.1.2.1 hnwF F.errno hin hf
    · exact ProverX64V3Clmul.KeccakGkr.not_inRange_of_apart' O.vtable.1.2 hnwF F.vtable hin hf
    · exact ProverX64V3Clmul.KeccakGkr.not_inRange_of_apart' (O.pool_solid (List.mem_append_left _
        (List.mem_append_left _ hx))).1 hnwF (F.pools x (List.mem_append_left _ hx)) hin hf
    · exact ProverX64V3Clmul.KeccakGkr.not_inRange_of_apart' (O.pool_solid (List.mem_append_left _
        (List.mem_append_right _ hx))).1 hnwF (F.pools x (List.mem_append_right _ hx)) hin hf
    · exact ProverX64V3Clmul.KeccakGkr.not_inRange_of_apart' (O.pool_solid (List.mem_append_right _ hx)).1
        hnwF (F.segConsts x hx) hin hf

/-- **The machine at a cut is on its segment**, RSP `R`. -/
theorem Stepped.on (H : PPre X) {fr : List (Nat × Nat)} (hfr : FrIn X fr) {σ2 : RtState}
    {h2 : SegHdrs} {s' : SegMem GPow} {tb2 : Option GPowHdr} {d : MachineData}
    (hs : SegStep X.c.rt (X.c.S + 8) X.σ1 X.c.sa X.h1 X.s X.c.pg X.c.pgt X.c.ga X.c.n X.c.gh X.tb1
      (WP X fr) σ2 h2 s' tb2 X.m d) (hr : rspOf d = X.c.R) (hdf : d.df = false) :
    SegOn X.c.rt (X.c.S + 8) σ2 X.c.sa h2 s' X.c.pg X.c.pgt X.c.ga X.c.n X.c.gh tb2 d :=
  H.on.of_step hs (by rw [hr, H.mid.rsp]) hdf fun _ h ↦ WP_ro H hfr h

/-- A callee's stack at `R - 8` is in the piece's callees' window. -/
theorem scratch_win (H : PPre X) {d1 : MachineData} (hr1 : rspOf d1 = X.c.R - 8#64)
    {p : BitVec 64} (h : scratch d1 X.c.S p) : scratchRet X.m (X.c.S + 8) p := by
  have hT1 := H.on.rt.1.1
  have hT2 := H.on.rt.1.2.1
  rw [H.mid.rsp] at hT1 hT2
  unfold scratch at h
  rw [hr1] at h
  obtain ⟨w1, w2, -⟩ := FrameAddress.window_iff (p := p) hT1 hT2
  rw [w2] at h
  unfold scratchRet
  rw [H.mid.rsp, w1]
  omega

/-- **A call on the segment from a cut**: the machine at the cut `d` stepped to `s'` (RSP `R`),
the walk to the call leaf `d1` writing only frame bytes the piece writes (`Y`, the return slot
among them): the callee's `SegCallPre`, and its
`SegCallPost` to `s''` is a step from the piece's entry. -/
theorem stepped_call {E : RunCfg} (hF : E.Full) (hI : HIn E (pctx X)) (H : PPre X) {fr : List (Nat × Nat)} (hfr : FrIn X fr) {s' : SegMem GPow}
    {Q : SegHdrs → Prop} {d d1 : MachineData} (hst : Stepped X fr s' Q d) (hr : rspOf d = X.c.R) (hk0 : Kept X.m.dmem d.dmem)
    (hdf : d.df = false) (ho : s'.seg.own = X.s.seg.own) (hr1 : rspOf d1 = X.c.R - 8#64)
    (hdf1 : d1.df = false) (hk1 : Kept d.dmem d1.dmem) {Y : BitVec 64 → Prop}
    (hw1 : SameOutside d.dmem d1.dmem Y)
    (hY : ∀ p, Y p → InRange (frameReg X.c.R).1 (frameReg X.c.R).2 p ∧ WP X fr p) :
    ∃ σ2 h2 tb2, Q h2 ∧
      FrameOk σ2 d.dmem X.c.R X.c.sa h2 s' X.c.pg X.c.pgt X.c.ga X.c.n X.c.gh tb2 ∧
      SegCallPre X.c.rt X.c.S σ2 X.c.sa h2 s' X.c.pg X.c.pgt X.c.ga X.c.n X.c.gh tb2 d1 ∧
      ∀ {s'' : SegMem GPow} {ret : SegHdrs → MachineData → Prop} {d2 : MachineData},
        SegCallPost X.c.rt X.c.S σ2 X.c.sa h2 s' X.c.pg X.c.pgt X.c.ga X.c.n X.c.gh tb2 s''
          (fun _ ↦ False) ret d1 d2 →
        Saved d1 d2 ∧ d2.df = false ∧ (∃ σ3 h3 tb3, SegStep X.c.rt (X.c.S + 8) X.σ1 X.c.sa X.h1 X.s
          X.c.pg X.c.pgt X.c.ga X.c.n X.c.gh X.tb1 (WP X fr) σ3 h3 s'' tb3 X.m d2 ∧ ret h3 d2) ∧
        ∀ p, d2.dmem.get? p ≠ d1.dmem.get? p →
          InRange X.c.sa segBytes p ∨ Out (pctx X) p ∨ Unm X.m p := by
  obtain ⟨σ2, h2, tb2, hs, hq⟩ := hst
  have O := Stepped.on H hfr hs hr hdf
  have F := (FrameOk.of_step H.on H.frame H.lk hs).1
  have hwF : SameOutside d.dmem d1.dmem (InRange (frameReg X.c.R).1 (frameReg X.c.R).2) :=
    fun p hp ↦ hw1 p fun h ↦ hp (hY p h).1
  refine ⟨σ2, h2, tb2, hq, F, SegOn.call O F hr H.mid.align hr1 hdf1 hk1 hwF, ?_⟩
  intro s'' ret d2 hp
  -- The walk's return slot, a step of the machine to itself.
  have hs1 : SegStep X.c.rt (X.c.S + 8) X.σ1 X.c.sa X.h1 X.s X.c.pg X.c.pgt X.c.ga X.c.n X.c.gh
      X.tb1 (WP X fr) σ2 h2 s' tb2 X.m d1 :=
    hs.then_writes H.on.rt.2.2.1 H.on.held.live (by rw [hr, H.mid.rsp]) hk1 hw1
      (fun p hp ↦ .inr (hY p hp).2) (fun p hp ↦ frame_not_own H hs (hY p hp).1)
      (fun l hl i hi hp ↦ H.frame.got l hl i hi (hY _ hp).1)
      (hs.held.agree hk1 fun p hf ↦ hw1 p fun h ↦ frame_not_foot H hs (hY p h).1 hf) rfl ho
      fun p hp ↦ H.frame.mapped_step H.on.held.disj hs (hY p hp).1
  obtain ⟨σ3, h3, tb3, hsv, hdf2, hs2, hret⟩ := SegStep.of_post hp
  have hkc : Kept d1.dmem d2.dmem := by
    obtain ⟨-, -, σ', h', tb', hrt, -⟩ := hp
    exact hF.kept (hI.rt ▸ hs1.frame.2.1) (hI.rt ▸ hrt.2.1) hrt.2.2.1 (G := InRegions h2.blocks)
      (fun _ ⟨b, hb, hin⟩ ↦ ⟨b, (hs1.held.live b hb).1, hin⟩) hrt.1.2
  refine ⟨⟨hsv, hkc⟩, hdf2, ⟨σ3, h3, tb3, ?_, hret⟩, fun p hne ↦ ?_⟩
  rotate_left
  · -- What the call changed: the segment, the callees' outer memory, or unmapped bytes.
    have hk01 : Kept X.m.dmem d1.dmem := hk0.trans hk1
    have hunm : (d1.dmem.get? p).isNone → Unm X.m p := fun h ↦
      ProverX64V3Clmul.KeccakGkr.isNone_of_kept hk01 h
    -- A byte the runtime owns at `d1`, or of the tables `h2`'s blocks.
    have ownO : σ2.own p → Out (pctx X) p ∨ Unm X.m p := fun h ↦ by
      rcases hs1.own h with h | h | h
      · exact .inl (.inl h)
      · exact .inr h
      · exact .inl (.inr (.inr (.inl h)))
    have blkO : InRegions h2.blocks p → Out (pctx X) p ∨ Unm X.m p := fun ⟨b, hb, hpb⟩ ↦ by
      rcases hs1.handed b hb with h | hd
      · exact .inl (.inr (.inr (.inl ⟨b, h, hpb⟩)))
      · rcases (handed_byte hd hpb).1 with h | h | h
        · exact .inl (.inl h)
        · exact .inr h
        · exact .inl (.inr (.inr (.inl h)))
    obtain ⟨-, -, σ', h', tb', hrt, -, -, -, hts, -, -, hth, -, -⟩ := hp
    have hc : σ2.own p ∨ scratch d1 X.c.S p ∨
        (SegW X.c.sa h2 s'.seg X.c.pg X.c.n p ∨ False ∨ TableMem tb' p) ∨
        (d1.dmem.get? p).isNone := by
      by_contra hn
      exact hne (hrt.2.2.2.1 p hn)
    rcases hc with h | h | ((h | ⟨b, hb, hpb⟩ | ⟨kc, hkc, hko, hin⟩) | h | h | ⟨x, hx, hin⟩) | h
    · exact (ownO h).elim (.inr ∘ .inl) (.inr ∘ .inr)
    · unfold scratch at h
      rw [hr1] at h
      exact .inr (.inl (.inr (.inl h)))
    · exact .inl h
    · exact (blkO ⟨b, hb, hpb⟩).elim (.inr ∘ .inl) (.inr ∘ .inr)
    · have hown : segOwn s'.seg kc = segOwn X.s.seg kc := by unfold segOwn; rw [ho]
      exact .inr (.inl (.inr (.inr (.inr (.inl ⟨kc, hkc, hown ▸ hko, hin⟩)))))
    · exact h.elim
    · exact .inr (.inl (.inr (.inr (.inr (.inr (.inl h))))))
    · -- `TABLE`'s blocks: the entry's, or handed out by the step or the call.
      cases htb1 : X.tb1 with
      | some y =>
        have e2 : tb2 = X.tb1 := hs1.table (by rw [htb1]; rfl)
        have e3 : tb' = tb2 := hts (by rw [e2, htb1]; rfl)
        exact .inr (.inl (.inr (.inr (.inr (.inr (.inr ⟨x, by
          show X.tb1 = some x; rw [← e2, ← e3]; exact hx, hin⟩))))))
      | none =>
        obtain ⟨b, hb, hinb⟩ := hin
        cases htb2 : tb2 with
        | some y =>
          have e3 : tb' = tb2 := hts (by rw [htb2]; rfl)
          have hbn : b ∈ tableNew X.tb1 tb2 := by
            rw [htb1, htb2]; rw [e3, htb2] at hx; cases hx; exact hb
          rcases (handed_byte (hs1.tableHanded b hbn) hinb).1 with h | h | h
          · exact .inr (.inl (.inl h))
          · exact .inr (.inr h)
          · exact .inr (.inl (.inr (.inr (.inl h))))
        | none =>
          have hbn : b ∈ tableNew tb2 tb' := by rw [htb2, hx]; exact hb
          rcases (handed_byte (hth b hbn) hinb).1 with h | h | h
          · exact (ownO h).elim (.inr ∘ .inl) (.inr ∘ .inr)
          · exact .inr (.inr (hunm h))
          · exact (blkO h).elim (.inr ∘ .inl) (.inr ∘ .inr)
    · exact .inr (.inr (hunm h))
  refine (SegStep.trans H.on.rt.2.2.1 H.on.held.live hs1 hs2 ho
    fun p h1 h2 ↦ FrameAddress.out_window (hframe H) hr1 h1 h2).mono fun p hp ↦ ?_
  rcases hp with hp | hp | hp
  · exact hp
  · exact .inl (scratch_win H hr1 hp)
  · exact hp.elim

/-- **A cut's facts swapped**: `At2` under `P` is `At2` under any `P'` that holds. -/
theorem at2_withP {B : Cut2} {P P' : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
    {st : MachineState} {m0 : MachineData} {Out : BitVec 64 → Prop}
    {Hh : (Nat → BitVec 64) → BitVec 64 → Prop} (hA : At2 k m0 8 Out Hh B P g st)
    (hP : P' g st.data) : At2 k m0 8 Out Hh B P' g st :=
  { hA with p := hP }

end

end ProverX64V3Clmul.Execute.SegWalk.Arith.Put
