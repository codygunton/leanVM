module

public import ProverX64V3Clmul.Execute.SegWalk.Arith.Put.Setup
public import ProverX64V3Clmul.Execute.SegWalk.Put.Held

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
    (ho : s'.seg.own = s.seg.own) :
    SegStep rt S σ sa h s pg pgt ga n gh tb W σ' h' s'' tb' m m2 := by
  have h2 : SegStep rt S σ' sa h' s' pg pgt ga n gh tb' W σ' h' s'' tb' m1 m2 :=
    SegStep.of_writes hs.frame.2.1 hs.frame.2.2.1 hs.frame.2.2.2.2.2 hs.held.live hk hw hY hown
      hgot hh hg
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
    (fun p hp ↦ ?_) (fun p hp ↦ ?_) (fun l hl i hi hp ↦ ?_) hh2 hg ho, hq'⟩
  · rcases (hY p hp).1 with h | h
    · exact .inl (.inl h)
    · exact .inr ((hY p hp).2 h)
  · rcases (hY p hp).1 with h | h
    · exact hs.held.notOwned p ⟨_, List.mem_cons_self, h⟩
    · exact frame_not_own H hs h
  · rcases (hY _ hp).1 with h | h
    · exact H.on.held.got _ List.mem_cons_self l hl i hi h
    · exact H.frame.got l hl i hi h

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
    {g : Nat → BitVec 64} {st : MachineState} (hA : At2 k X.m 8 (Out (pctx X)) NoH B P g st)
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

/-- **A cut's facts swapped**: `At2` under `P` is `At2` under any `P'` that holds. -/
theorem at2_withP {B : Cut2} {P P' : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
    {st : MachineState} {m0 : MachineData} {Out : BitVec 64 → Prop}
    {Hh : (Nat → BitVec 64) → BitVec 64 → Prop} (hA : At2 k m0 8 Out Hh B P g st)
    (hP : P' g st.data) : At2 k m0 8 Out Hh B P' g st :=
  { hA with p := hP }

end

end ProverX64V3Clmul.Execute.SegWalk.Arith.Put
