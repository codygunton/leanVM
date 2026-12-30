module

public import ProverX64V3Clmul.Execute.SegWalk.Keccak.Cuts
public import ProverX64V3Clmul.Execute.SegWalk.RowKit.Frame

/-!
# `walk::<Segment>`'s `KECCAK` handler (x86-64), the unplaced write: `MidL` across its steps

- `MidW`: `MidL`'s step at given witnesses (the runtime `σ1`, the tables `h1`, `TABLE` `tb1`,
  `keccak_steps`' header `hk'`); `MidL.witness`: `MidL` has some;
- `MidW.hframe`: the machine at `m` is a handler's frame over `RowKit.pctx`;
- `OfFrame`: `MidL` across the handler's own writes to its frame (`fw`, off the rows' area);
- `lim_fw`: a walk's frame writes, ranges of region 0 (the frame from `R - 8`) each inside one of
  `fwOffs` and off the rows' area (`LimFw`, decided), are such writes.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Keccak.Unplaced

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open LeanVM LeanVM.Parameters LeanVM.Semantics
open ProverAsm.Model.Segments (SegMem)
open ProverAsm.Model.Hints (GPow)
open ProverX64V3Clmul.Execute.WalkMem (lanesBytes)
open ProverX64V3Clmul.Execute.SegWalk.Loop (LanesStep)
open ProverX64V3Clmul.Execute.SegWalk.Arith (RowsOff)

@[expose] public section

/-- **`MidL`'s step at the witnesses** `σ1`, `h1`, `tb1`, `hk'`. -/
def MidW [Kraken.Labels] (c : OpCtx) (la : BitVec 64) (hk : VecHdr) (ks : Array KeccakState)
    (lanes : KeccakState) (s : SegMem GPow) (σ1 : RtState) (h1 : SegHdrs) (tb1 : Option GPowHdr)
    (hk' : VecHdr) (m : MachineData) : Prop :=
  OpStep c.rt (c.S + 8) c.σ c.sa c.h c.s c.pg c.pgt c.ga c.n c.gh c.tb
      (fun p ↦ c.W p ∨ InRange la 24 p) (rowBlocks c.rs ++ hk.block lanesBytes) σ1 h1 s tb1
      (rowBlocks c.rs ++ hk'.block lanesBytes) c.m0 m ∧ RowsAt σ1 m.dmem c.R s.seg c.rs ∧
    SegOn c.rt (c.S + 8) σ1 c.sa h1 s c.pg c.pgt c.ga c.n c.gh tb1 m ∧
    FrameOk σ1 m.dmem c.R c.sa h1 s c.pg c.pgt c.ga c.n c.gh tb1 ∧
    (∀ l ∈ lookupLabels, OffTable tb1 [(addrOf l, 16)]) ∧ RowsOff c h1 s tb1 ∧
    LanesStep c.m0.dmem m.dmem la hk hk' ks (ks.push lanes) ∧
    BlocksLive σ1 m.dmem (hk'.block lanesBytes) ∧
    (∀ b ∈ hk'.block lanesBytes, ∀ r ∈ rowBlocks c.rs, Apart b.1 b.2 r.1 r.2) ∧
    (∀ b ∈ (la, 24) :: hk'.block lanesBytes,
      Apart b.1 b.2 (frameReg c.R).1 (frameReg c.R).2 ∧
      Apart b.1 b.2 (c.R - 8#64 - BitVec.ofNat 64 c.S) (c.S + 16) ∧
      (∀ r ∈ segRegions c.sa c.ga c.pgt c.n c.pg h1 c.gh s.mem.g, Apart b.1 b.2 r.1 r.2) ∧
      ∀ e ∈ emptyCtrls h1, Apart b.1 b.2 e 16) ∧
    OffTable tb1 ((la, 24) :: hk'.block lanesBytes) ∧ NotOwned σ1 [(la, 24)]

/-- **A frame range of a walk's writes the handler may make**: region 0's bytes `[lo, hi)` (the
frame's `[lo - 8, hi - 8)`) inside one of `fwOffs`, off the rows' area (`1152` to `1312`, `1424`
to `1456`). -/
def LimFw (lim : List (Nat × Nat × Nat)) : Bool :=
  lim.all fun q ↦ q.1 == 0 && decide (8 ≤ q.2.1) && decide (q.2.1 < q.2.2) &&
    fwOffs.any (fun f ↦ decide (f.1 + 8 ≤ q.2.1 ∧ q.2.2 ≤ f.1 + 8 + f.2)) &&
    decide (q.2.2 ≤ 1160 ∨ (1320 ≤ q.2.1 ∧ q.2.2 ≤ 1432) ∨ 1464 ≤ q.2.1)

end

public section

/-- **A walk's frame writes are the handler's**: in the frame, in `fw`, off the rows' area. -/
theorem lim_fw [Kraken.Labels] {c : OpCtx} {E : Env} (hb : E.regions[0]? = some (c.R - 8#64, 2808))
    (hR : 8 ≤ c.R.toNat ∧ c.R.toNat + 2800 ≤ 2 ^ 64) {lim : List (Nat × Nat × Nat)}
    (hok : LimFw lim = true) {p : BitVec 64} (hp : InLim E lim p) :
    InRange (frameReg c.R).1 (frameReg c.R).2 p ∧ fw c p ∧ ¬ rowsArea c.R p := by
  obtain ⟨q, hq, b, sz, hbq, h1, h2⟩ := hp
  have hq' := List.all_eq_true.1 hok q hq
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.any_eq_true] at hq'
  obtain ⟨⟨⟨⟨h0, hlo⟩, hlt⟩, ⟨f, hf, hf1, hf2⟩⟩, hrows⟩ := hq'
  rw [h0, hb] at hbq
  obtain ⟨rfl, rfl⟩ := Option.some.inj hbq |> Prod.mk.inj
  have e8 : (c.R - 8#64).toNat = c.R.toNat - 8 :=
    ProverX64V3Clmul.KeccakGkr.toNat_sub_of_le (S := 8) hR.1
  rw [e8] at h1 h2
  have hfb : f.1 + f.2 ≤ 2800 ∧ 0 < f.2 := by
    have : ∀ g ∈ fwOffs, g.1 + g.2 ≤ 2800 ∧ 0 < g.2 := by decide
    exact this f hf
  have eA : ∀ a, a < 2800 → (c.R + BitVec.ofNat 64 a).toNat = c.R.toNat + a := fun a ha ↦
    ProverX64V3Clmul.KeccakGkr.toNat_add_of_lt (by omega)
  refine ⟨?_, .inr ⟨f, hf, ?_⟩, ?_⟩
  · show InRange (c.R - 8#64) 2808 p
    rw [ProverX64V3Clmul.Runtime.inRange_iff (by rw [e8]; omega), e8]
    omega
  · rw [ProverX64V3Clmul.Runtime.inRange_iff (by rw [eA f.1 (by omega)]; omega),
      eA f.1 (by omega)]
    omega
  · rintro (h | h)
    · rw [ProverX64V3Clmul.Runtime.inRange_iff (by rw [eA 1152 (by decide)]; omega),
        eA 1152 (by decide)] at h
      omega
    · rw [ProverX64V3Clmul.Runtime.inRange_iff (by rw [eA 1424 (by decide)]; omega),
        eA 1424 (by decide)] at h
      omega

variable [Kraken.Labels] {c : OpCtx} {la : BitVec 64} {hk : VecHdr} {ks : Array KeccakState}
  {lanes : KeccakState} {s : SegMem GPow} {m m' : MachineData}

/-- **`MidL`'s witnesses.** -/
theorem MidL.witness (M : MidL c la hk ks lanes s m) :
    ∃ σ1 h1 tb1 hk', MidW c la hk ks lanes s σ1 h1 tb1 hk' m := M.step

/-- **The machine at `m` is a handler's frame** over the witnesses' context. -/
theorem MidW.hframe (M : MidL c la hk ks lanes s m) {σ1 : RtState} {h1 : SegHdrs}
    {tb1 : Option GPowHdr} {hk' : VecHdr} (W : MidW c la hk ks lanes s σ1 h1 tb1 hk' m) :
    HFrame (RowKit.pctx c σ1 h1 s tb1 m) where
  rsp := M.rsp
  on := W.2.2.1
  align := M.align
  frame := W.2.2.2.1
  lookupsOff := W.2.2.2.2.1
  ownPaged := ownPaged_of_own M.ownPaged M.own

/-- **`MidL` across the handler's own writes to its frame**: memory changed only in frame bytes
the handler writes (`fw`) off the rows' area; RSP, the direction flag and R15 kept. -/
@[expose] def OfFrame (c : OpCtx) (la : BitVec 64) (hk : VecHdr) (ks : Array KeccakState) :
    Prop :=
  ∀ (lanes : KeccakState) (s : SegMem GPow) (m m' : MachineData), MidL c la hk ks lanes s m →
    Kept m.dmem m'.dmem →
    SameOutside m.dmem m'.dmem
      (fun p ↦ InRange (frameReg c.R).1 (frameReg c.R).2 p ∧ fw c p ∧ ¬ rowsArea c.R p) →
    rspOf m' = c.R → m'.df = false → reg m' .r15 = reg m .r15 → MidL c la hk ks lanes s m'

end

end ProverX64V3Clmul.Execute.SegWalk.Keccak.Unplaced
