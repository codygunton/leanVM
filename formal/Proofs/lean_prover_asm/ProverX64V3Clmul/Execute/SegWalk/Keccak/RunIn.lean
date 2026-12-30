module

public import ProverX64V3Clmul.Execute.SegWalk.Keccak.Contract
public import ProverX64V3Clmul.Execute.SegWalk.RunStep
public import ProverX64V3Clmul.Execute.SegWalk.RunCallees
public import ProverX64V3Clmul.Execute.SegWalk.Ranges
public import ProverX64V3Clmul.Execute.SegWalk.RowKit.Frame

/-!
# `walk::<Segment>`'s `KECCAK` handler (x86-64): the bytes that it takes of its run

`Under ρ k z`: the walk's code is placed at `k`, and the bytes of the context `z` are the run `ρ`'s (`HIn`). `KOn ρ k c la`: so for the handler's context `c`, and the op's
48 bytes, `keccak_steps`' header at `la` and the handler's read-only data are the run's. They take the place of `Placed code k` in the pieces' proofs.

- `Under.walk`: a walk from a cut, given the cut's certificate; `Under.frame`, `Under.owns`: the frame's bytes
- `KOn.later`: `HIn` at a later machine of the handler, from the run on the machine, the rows and `keccak_steps` (`OpStep`) that leads there;
- `HBytes.not_frozen_off`, `HBytes.thaw_off`: bytes off the segment's machine are not frozen, and a call that writes only such bytes and the segment's freezes nothing;
- `HBytes.has_off`: a live block off the segment's machine is the run's.
-/

namespace ProverX64V3Clmul.Execute.SegWalk

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverAsm.Model.Segments (SegMem)
open ProverAsm.Model.Hints (GPow)
open ProverX64V3Clmul.Execute.WalkMem (lanesBytes)

@[expose] public section

/-- **A piece on the segment's machine at `z` runs under `ρ`**: the walk's code is placed at `k`, and the bytes of `z` are the run's. -/
structure Under [Host] (ρ : RunCfg) (k : Nat) (z : HCtx) : Prop where
  code : Placed SegmentsSegment.code k
  ok : ρ.Ok
  full : ρ.Full
  hin : HIn ρ z

/-- **The `KECCAK` handler `c` runs under `ρ`** (see the module's docstring). -/
structure Keccak.KOn [Host] (ρ : RunCfg) (k : Nat) (c : OpCtx) (la : BitVec 64) : Prop extends Under ρ k c.toHCtx where
  op : Reads ρ (InRange c.q 48)
  steps : Owns ρ (InRange la 24)
  ro : ∀ o ∈ WalkMem.keccakRoLabels, Reads ρ (InRange (addrOf o.1) o.2)

end

public section

/-! ## Walks -/

section
variable [Host] {ρ : RunCfg} {k : Nat} {z : HCtx}

/-- **A walk from a cut.** -/
theorem Under.walk (h : Under ρ k z) {jt : List (Nat × Nat)} {cuts : List Nat} {m0 : MachineData} {fsz : Nat} {O : BitVec 64 → Prop}
    {H : (Nat → BitVec 64) → BitVec 64 → Prop} {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    {rel : Option (BitVec 64 → Prop)} (hA : At2 k m0 fsz O H A P g st rel) (hin : A.In (ρ.Rd st.data.dmem) (ρ.Wr st.data.dmem) g) {lv : List Leaf}
    (hw : run SegmentsSegment.code jt cuts A.i A.S = some lv) (hret : AllOf (fun lf ↦ lf.stop.RetOk (A.envAt k g st.data) k) lv) {R : MachineState → Prop}
    (cont : AllOf (fun lf ↦ ∀ st', lf.Holds (A.envAt k g st.data) k st' → Eventually ρ.tr R st') lv) : Eventually ρ.tr R st :=
  At2.walkE h.ok h.code hA hin hw hret cont

/-- **A walk from a state that `S` describes in `env`**, whose regions are the run's. -/
theorem Under.walk_then (h : Under ρ k z) {jt : List (Nat × Nat)} {cuts : List Nat} {env : Env} {i : Nat} {S : SState} {lv : List Leaf}
    (hw : run SegmentsSegment.code jt cuts i S = some lv) (hwf : env.WFRo) {st : MachineState}
    (hin : ∀ (r : Nat) (b : BitVec 64) (n : Nat), env.regions[r]? = some (b, n) → ∀ i < n,
      ρ.Rd st.data.dmem (b + BitVec.ofNat 64 i) ∧ (r ∉ env.roRegions → ρ.Wr st.data.dmem (b + BitVec.ofNat 64 i)))
    (hret : AllOf (fun lf ↦ lf.stop.RetOk env k) lv) (hpc : st.pc = Host.addrOf (k + i)) (hm : Match env S st.data) {R : MachineState → Prop}
    (cont : AllOf (fun lf ↦ ∀ st', lf.Holds env k st' → Eventually ρ.tr R st') lv) : Eventually ρ.tr R st :=
  walkE h.ok h.code hw hwf hret (fun r b n hb i hi ↦ (hin r b n hb i hi).1) (fun r b n hb hr i hi ↦ (hin r b n hb i hi).2 hr) hpc hm cont

omit [Host] in
/-- **Regions that the run may read and write**, as `Under.walk_then` takes them. -/
theorem env_in {env : Env} {d : DataMem} (h : ∀ b ∈ env.regions, Has ρ d b.1 b.2) (r : Nat) (b : BitVec 64) (n : Nat) (hb : env.regions[r]? = some (b, n)) :
    ∀ i < n, ρ.Rd d (b + BitVec.ofNat 64 i) ∧ (r ∉ env.roRegions → ρ.Wr d (b + BitVec.ofNat 64 i)) := fun i hi ↦
  (h (b, n) (List.mem_of_getElem? hb) i hi).imp_right fun h _ ↦ h

/-- **The frame's bytes are the run's.** -/
theorem Under.frame (h : Under ρ k z) (d : DataMem) {n : Nat} (hn : n ≤ frameRegBytes) : ∀ i < n, ρ.Rd d (z.R - 8#64 + BitVec.ofNat 64 i) ∧ ρ.Wr d (z.R - 8#64 + BitVec.ofNat 64 i) :=
  fun _ hi ↦ h.ok.stk d _ (h.hin.frame _ (ProverAsm.Runtime.inRange_at _ (Nat.lt_of_lt_of_le hi hn)))

/-- **A part of the frame is the run's.** -/
theorem Under.owns (h : Under ρ k z) {b : BitVec 64} {n : Nat} (hs : ∀ q, InRange b n q → InRange (frameReg z.R).1 (frameReg z.R).2 q) : Owns ρ (InRange b n) :=
  fun d q hq ↦ h.ok.stk d q (h.hin.frame q (hs q hq))

end

/-! ## Bytes off the segment's machine -/

section
variable [Kraken.Labels] {ρ : RunCfg} {z : HCtx} {σ : RtState} {hd : SegHdrs} {s : SegMem GPow} {tb : Option GPowHdr}

/-- **A byte off the segment's machine is not frozen.** -/
theorem HBytes.not_frozen_off (h : HBytes ρ z) {d : DataMem} (H : SegHeld σ d z.sa hd s z.pg z.pgt z.ga z.n z.gh tb) (hg : s.mem.g = z.s.mem.g) {q : BitVec 64}
    (hq : ¬ Foot z.sa hd s z.pg z.pgt z.ga z.n z.gh tb q) : ¬ ρ.Frozen d q := fun hf ↦
  (h.frozen σ d d tb H.table (fun _ _ ↦ rfl) q hf).elim (fun h ↦ hq (.inr (.inl h)))
    fun ⟨y, hy, h⟩ ↦ hq (.inl ⟨y, List.mem_append_right _ (by rw [hg]; exact hy), h⟩)

/-- **A call at the handler's stack that writes, beside the segment's bytes, only bytes `X` off its machine** freezes nothing that it may write. -/
theorem HBytes.thaw_off (h : HBytes ρ z) {rt : Runtime} {S : Nat} {m : MachineData} (O : SegOn rt S σ z.sa hd s z.pg z.pgt z.ga z.n z.gh tb m) (hg : s.mem.g = z.s.mem.g)
    {X : BitVec 64 → Prop} (hX : ∀ q, X q → ¬ Foot z.sa hd s z.pg z.pgt z.ga z.n z.gh tb q) : Thaw ρ σ S m X :=
  thaw_of h.frozen O.held.table fun q hq hw ↦ by
    have hf : Foot z.sa hd s z.pg z.pgt z.ga z.n z.gh tb q :=
      hq.elim (fun h ↦ .inr (.inl h)) fun ⟨y, hy, h⟩ ↦ .inl ⟨y, List.mem_append_right _ (by rw [hg]; exact hy), h⟩
    obtain ⟨h1, h2, h3⟩ := O.foot hf
    rcases hw with h | h | h | h
    · exact h1 h
    · exact h2 (Nat.lt_of_lt_of_le h (Nat.le_add_right _ _))
    · exact hX q h hf
    · exact ProverX64V3Clmul.KeccakGkr.not_isNone_of_isSome h3 h

/-- A region apart from the segment's machine has none of its bytes. -/
theorem SegHeld.not_foot {d : DataMem} (H : SegHeld σ d z.sa hd s z.pg z.pgt z.ga z.n z.gh tb) {b : Region} (hnw : NoWrap b.1 b.2)
    (hs : ∀ r ∈ segRegions z.sa z.ga z.pgt z.n z.pg hd z.gh s.mem.g, Apart b.1 b.2 r.1 r.2) (he : ∀ e ∈ emptyCtrls hd, Apart b.1 b.2 e 16) (ht : OffTable tb [b])
    {q : BitVec 64} (hq : InRange b.1 b.2 q) : ¬ Foot z.sa hd s z.pg z.pgt z.ga z.n z.gh tb q := by
  rintro (⟨r, hr, hin⟩ | (hin | ⟨x, hx, y, hy, hin⟩) | ⟨e, hm, hin⟩)
  · exact ProverX64V3Clmul.KeccakGkr.not_inRange_of_apart' hnw (H.disj.1 r hr) (hs r hr) hq hin
  · exact ProverX64V3Clmul.KeccakGkr.not_inRange_of_apart' hnw H.table.2.1 (ht _ List.mem_cons_self).1 hq hin
  · have h := H.table
    rw [hx] at h
    exact ProverX64V3Clmul.KeccakGkr.not_inRange_of_apart' hnw (h.2.2.2.2.2.2.2.2.1.1 y (List.mem_cons_of_mem _ hy)) ((ht _ List.mem_cons_self).2 x hx y hy) hq hin
  · exact ProverX64V3Clmul.KeccakGkr.not_inRange_of_apart' hnw (H.empty e hm).1 (he e hm) hq hin

end

/-- **A live block off the segment's machine is the run's.** -/
theorem HBytes.has_off [Host] {ρ : RunCfg} {z : HCtx} (h : HBytes ρ z) (hE : ρ.Ok) {σ : RtState} {hd : SegHdrs} {s : SegMem GPow} {tb : Option GPowHdr} {d : DataMem}
    (hinv : z.rt.Inv σ d) (hla : LiveApart σ d) (H : SegHeld σ d z.sa hd s z.pg z.pgt z.ga z.n z.gh tb) (hg : s.mem.g = z.s.mem.g) {b : Region} (hb : b ∈ σ.live)
    (hoff : ∀ q, InRange b.1 b.2 q → ¬ Foot z.sa hd s z.pg z.pgt z.ga z.n z.gh tb q) : Has ρ d b.1 b.2 :=
  has_live hE (h.rt ▸ hinv) hla hb fun q hq ↦ h.not_frozen_off H hg (hoff q hq)

namespace Keccak

variable [Host] {ρ : RunCfg} {k : Nat} {c : OpCtx} {la : BitVec 64} {hk : VecHdr}

/-- **The bytes of a later machine of the handler are the run's**: the run on the machine, the rows and `keccak_steps` from the entry to `m`, the segment's ranges kept. -/
theorem KOn.later (h : KOn ρ k c la) (hR : ReadsOff c.toHCtx ((la, 24) :: rowBlocks c.rs ++ hk.block lanesBytes)) {S : Nat} {σ1 : RtState} {h1 : SegHdrs}
    {s : SegMem GPow} {tb1 : Option GPowHdr} {rb' : List Region} {m : MachineData}
    (hs : OpStep c.rt S c.σ c.sa c.h c.s c.pg c.pgt c.ga c.n c.gh c.tb (fun p ↦ c.W p ∨ InRange la 24 p) (rowBlocks c.rs ++ hk.block lanesBytes) σ1 h1 s tb1 rb' c.m0 m)
    (hr : SegMem.SameRanges c.s s) (hrm : Room ρ s 1 1) : Under ρ k (RowKit.pctx c σ1 h1 s tb1 m) := by
  obtain ⟨P, hP, hPr⟩ := hR.sites
  refine ⟨h.code, h.ok, h.full, h.hin.next rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hs.g hr.1 hr.reads hs.empty (fun d hd q hq ↦ ?_) hrm⟩
  have hoff : ∀ p, ¬ InRegions ((la, 24) :: rowBlocks c.rs ++ hk.block lanesBytes) p →
      ¬ InRange la 24 p ∧ ¬ InRegions (rowBlocks c.rs ++ hk.block lanesBytes) p :=
    fun p hp ↦ ⟨fun h ↦ hp ⟨(la, 24), by simp, h⟩, fun ⟨b, hb, hin⟩ ↦ hp ⟨b, by
      rcases List.mem_append.1 hb with hb | hb <;> simp [hb], hin⟩⟩
  refine sitesFoot_of_agree (fun q hq ↦ ?_) hq
  have hp := hP.foot _ (fun _ _ ↦ rfl) q hq
  exact (hd q fun hin ↦ hP.w q hp (.inr hin)).trans (hs.keeps (hP.mapped q hp) (hP.notOwned q hp) (hP.seg q hp) (hP.table q hp)
    (fun h ↦ h.elim (hP.w q hp) (hoff q (hPr q hp)).1) (hoff q (hPr q hp)).2)

/-- **The bytes of the segment's machine at a later state** (`KOn.later` for a step of the machine alone). -/
theorem KOn.at_step (h : KOn ρ k c la) (H : OpPre c) {S : Nat} {W : BitVec 64 → Prop} {σ1 : RtState} {h1 : SegHdrs} {s : SegMem GPow} {tb1 : Option GPowHdr}
    {m : MachineData} (hs : SegStep c.rt S c.σ c.sa c.h c.s c.pg c.pgt c.ga c.n c.gh c.tb W σ1 h1 s tb1 c.m0 m)
    (hW : ∀ p, W p → c.W p) (hr : SegMem.SameRanges c.s s) (hrm : Room ρ s 1 1) : Under ρ k (RowKit.pctx c σ1 h1 s tb1 m) :=
  ⟨h.code, h.ok, h.full, h.hin.of_segStep H.toPieceCore (hs.mono hW) hr hrm⟩

/-- **A frame range of the handler is the run's.** -/
theorem KOn.frame_range (h : KOn ρ k c la) (H : OpPre c) {o n : Nat} (hon : o + n ≤ 2800) (hn : 0 < n) : Owns ρ (InRange (c.R + BitVec.ofNat 64 o) n) :=
  h.owns (Arith.frame_range H.toHFrame hn hon).2.2

omit [Host] in
/-- `keccak_steps`' 24 bytes, data memory at the entry (its header). -/
theorem la_mapped [Kraken.Labels] {ks : Array LeanVM.Semantics.KeccakState} (L : LanesPre c la hk ks) : Mapped c.m0.dmem la 24 := by
  obtain ⟨h0, h8, h16, -⟩ := L.hdr
  intro i hi
  by_cases i0 : i < 8
  · exact h0.1 i i0
  by_cases i1 : i < 16
  · have := h8.1 (i - 8) (by omega)
    rwa [BitVec.add_assoc, ← BitVec.ofNat_add, show 8 + (i - 8) = i by omega] at this
  · have := h16.1 (i - 16) (by omega)
    rwa [BitVec.add_assoc, ← BitVec.ofNat_add, show 16 + (i - 16) = i by omega] at this

/-- `keccak_steps`' 24 bytes stay data memory: they are none of the runtime's and none of the blocks that the run may swap. -/
theorem la_later {ks : Array LeanVM.Semantics.KeccakState} (H : OpPre c) (L : LanesPre c la hk ks) {S : Nat} {W : BitVec 64 → Prop} {σ1 : RtState} {h1 : SegHdrs}
    {s : SegMem GPow} {tb1 : Option GPowHdr} {rb' : List Region} {m : MachineData}
    (hs : OpStep c.rt S c.σ c.sa c.h c.s c.pg c.pgt c.ga c.n c.gh c.tb W (rowBlocks c.rs ++ hk.block lanesBytes) σ1 h1 s tb1 rb' c.m0 m) : Mapped m.dmem la 24 := by
  have off : ∀ {b : Region}, NoWrap b.1 b.2 → Apart la 24 b.1 b.2 → ∀ i < 24, ¬ InRange b.1 b.2 (la + BitVec.ofNat 64 i) := fun hnw hap i hi h ↦
    ProverX64V3Clmul.KeccakGkr.not_inRange_of_apart' L.noWrap hnw hap (inRange_off0 hi) h
  intro i hi
  refine hs.frame.kept_at (la_mapped L i hi) (L.notOwned _ ⟨_, List.mem_singleton_self _, inRange_off0 hi⟩) ?_
  rintro (⟨b, hb, h⟩ | ⟨b, hb, h⟩)
  · exact off (H.on.held.disj.1 _ (mem_segRegions hb)) (L.seg _ List.mem_cons_self b (mem_segRegions hb)) i hi h
  rcases List.mem_append.1 hb with hb | hb
  · exact off (H.rows.live b hb).2.2 (L.rows _ List.mem_cons_self b hb) i hi h
  · exact off (L.live b hb).2.2 ((List.pairwise_cons.1 L.disj.2).1 b hb) i hi h

end Keccak

end

end ProverX64V3Clmul.Execute.SegWalk
