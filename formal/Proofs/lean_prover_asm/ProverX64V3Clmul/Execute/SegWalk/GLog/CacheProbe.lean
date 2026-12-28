module

public import ProverX64V3Clmul.Execute.SegWalk.GLog.CacheEnv
public import ProverX64V3Clmul.Execute.SegWalk.GLog.Probe
import ProverAsm.Heavy

/-!
# The probe of a segment's cache, inlined (x86-64), for every copy

rustc inlines the probe of a segment's cache (`HashMap<u64, u32>`, `CacheAt`) with the same code
wherever a `Segment`'s `g_log_below` is inlined, up to registers and the copy's environment:
`CacheWalksG` is that code's walks, `CacheEnvs` the copy's environments at them, and
`table_probe` follows them under any invariant `I` of the machine the leaves keep (`KeepsE`).
`walk::<Segment>`'s copies and `heap_base::<Segment>` are its instances.

Each copy of `walk::<Segment>` probes the segment's cache with the same code, up to the register
`cR` of its control bytes and the term `kS` of its key: from a group (`iG`, `sGrp cR`, RCX the position, RDI the
stride, RSI the mask, XMM0 the key's `h2`), its matching bytes (`iB`, R8 the mask of them) and
their buckets (`iK`, `sBkt .r9`). `CacheWalks` is that code's walks, their leaves and what the
leaves keep; `cache_probe` follows it under any invariant `I` that the leaves keep (`Keeps`), `I`
holding the machine's memory as at the copy's entry, RSP `R` and RAX the `GPow`: to the copy's
`GPow::find` (`iF`) when the cache has no exponent for the key, or to a leaf of the bucket's walk
holding the key (`Some e`), the copy's own code from there.

The proof follows `Pool.Fixups.Probe`'s, on `CacheModel`'s model of the scan: `bit_loop` over a
group's matching bytes (on the bytes left, `BitInv`), `group_step` for a group, `group_loop` over
the groups up to one holding an `EMPTY` byte (`hasEmpty_of_rep`).
-/

namespace ProverX64V3Clmul.Execute.SegWalk.GLog

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegmentsSegment (code)
open ProverX64V3Clmul.Execute.SegWalk.Callee (OIn walk_in)
open ProverAsm.Runtime.HashTable (RawTable h2)
open ProverX64V3Clmul.Execute.WalkMem.Spread (grpL xL onesL zeroOf grpMask emptyMask emptyMask1 zX
  eval_zX eval_zeroOf grpMask_lt emptyMask_lt byteV_xL)
open ProverX64V3Clmul.Pool.Fixups (byteV vbyte bucketIdxOf zBOf clrLowOf ctz_spec eval_zBOf
  eval_clrLowOf toNat_ofNat_toNat and_mask_mod movmsk_cmpeq_lt)
open LeanVM.Parameters (K)

@[expose] public section

/-- **`S` keeps `I`**: a leaf `S` of a walk from a machine of `I` ends at one. -/
def Keeps [Kraken.Labels] (z : HCtx) (I : MachineData → Prop) (S : SState) : Prop :=
  ∀ ⦃m m' : MachineData⦄ ⦃ex : List Region⦄ ⦃ret : BitVec 64⦄, I m →
    (genv z m ex ret).WFRo → Match (genv z m ex ret) S m' → I m'

/-- The next group's position after a group without a matching byte, `16 + d + (p & m)`: `p` the
position, `d` the stride, `m` the mask. -/
def nextCOf (p d m : Reg64) : Sym :=
  .bin .add .W64 (.lit 16) (.bin .add .W64 (.reg d) (.bin .and .W64 (.reg p) (.reg m)))

/-- The next group's position after the scan, `16 + d + p` (`p` already masked). -/
def nextKOf (p d : Reg64) : Sym := .bin .add .W64 (.lit 16) (.bin .add .W64 (.reg d) (.reg p))

/-- The next stride, `16 + d`. -/
def nextDOf (d : Reg64) : Sym := .bin .add .W64 (.lit 16) (.reg d)

/-- The lowest matching byte's bucket's end, `c - 16 · ((p + tzcnt R8) & m)`. -/
def bktEndOf (c p m : Reg64) : Sym :=
  .bin .sub .W64 (.reg c) (.bin .shl .W64 (bucketIdxOf p .r8 m) (.lit 4))

/-- The `EMPTY` bytes of the group in the vector register `g`. -/
def emptyOf (g : RegMm) : Sym := movmskB 16 (cmpeqBLanes 2 (xL g) onesL)

/-- `walk::<Segment>`'s copies' next position (RCX, RDI, RSI). -/
def nextC : Sym := nextCOf .rcx .rdi .rsi

/-- `walk::<Segment>`'s copies' next position after the scan. -/
def nextK : Sym := nextKOf .rcx .rdi

/-- `walk::<Segment>`'s copies' next stride. -/
def nextD : Sym := nextDOf .rdi

/-- `walk::<Segment>`'s copies' bucket's end, the control bytes in `c`. -/
def bktEnd (c : Reg64) : Sym := bktEndOf c .rcx .rsi

/-- **A copy's cache probe, for any copy**: `prog`'s walks from a group (`iG`, the state `SG`, the
group in region `3`), a matching byte (`iB`, `SB`) and its bucket (`iK`, `SK`, the bucket in region
`3`), `iF` the call of `GPow::find`, `fs` the bucket's leaves where it holds the key `kS`. The
registers: `pR` the group's position, `dR` the stride, `mR` the table's mask, `cR` the control
bytes, R8 the mask of matching bytes, R9 the bucket's end; XMM0 the key's `h2`, `gX` the group. What
the leaves keep. -/
structure CacheWalksG [Host] (prog : List Directive) (jt : List (Nat × Nat)) (cG cB cK : List Nat)
    (iG iB iK iF : Nat) (pR dR mR cR : Reg64) (gX : RegMm) (kS : Sym) (fs : List Leaf)
    (SG SB SK G0 G1 G2 B0 K2 K3 K4 : SState) : Prop where
  wG : run prog jt cG iG SG = some
    [⟨[((zeroOf emptyMask).not, true), (zX, true)], G0, .at iF⟩,
     ⟨[((zeroOf emptyMask).not, false), (zX, true)], G1, .at iG⟩,
     ⟨[(zX, false)], G2, .at iB⟩]
  wB : run prog jt cB iB SB = some [⟨[], B0, .at iK⟩]
  wK : run prog jt cK iK SK = some (fs ++
    [⟨[(zBOf .r8, true), (keyC kS, false)], K2, .at iB⟩,
     ⟨[((zeroOf (emptyOf gX)).not, true), (zBOf .r8, false), (keyC kS, false)], K3, .at iF⟩,
     ⟨[((zeroOf (emptyOf gX)).not, false), (zBOf .r8, false), (keyC kS, false)], K4, .at iG⟩])
  hits : ∀ lf ∈ fs, (keyC kS, true) ∈ lf.conds ∧ ∀ env k, lf.stop.RetOk env k
  g1 : G1.reg pR = some (nextCOf pR dR mR) ∧ G1.reg dR = some (nextDOf dR) ∧
    G1.reg mR = some (.reg mR) ∧ G1.reg cR = some (.reg cR) ∧ G1.vreg .mm0 = some (xL .mm0)
  g2 : G2.reg pR = some (.bin .and .W64 (.reg pR) (.reg mR)) ∧ G2.reg .r8 = some grpMask ∧
    G2.reg mR = some (.reg mR) ∧ G2.reg dR = some (.reg dR) ∧ G2.reg cR = some (.reg cR) ∧
    G2.vreg .mm0 = some (xL .mm0) ∧ G2.vreg gX = some (grpL 3)
  b0 : B0.reg .r9 = some (bktEndOf cR pR mR) ∧ B0.reg pR = some (.reg pR) ∧
    B0.reg mR = some (.reg mR) ∧ B0.reg dR = some (.reg dR) ∧ B0.reg .r8 = some (.reg .r8) ∧
    B0.reg cR = some (.reg cR) ∧ B0.vreg .mm0 = some (xL .mm0) ∧ B0.vreg gX = some (xL gX)
  k2 : K2.reg .r8 = some (clrLowOf .r8) ∧ K2.reg pR = some (.reg pR) ∧
    K2.reg mR = some (.reg mR) ∧ K2.reg dR = some (.reg dR) ∧ K2.reg cR = some (.reg cR) ∧
    K2.vreg .mm0 = some (xL .mm0) ∧ K2.vreg gX = some (xL gX)
  k4 : K4.reg pR = some (nextKOf pR dR) ∧ K4.reg dR = some (nextDOf dR) ∧
    K4.reg mR = some (.reg mR) ∧ K4.reg cR = some (.reg cR) ∧ K4.vreg .mm0 = some (xL .mm0)

/-- **A copy of `walk::<Segment>`'s cache probe**, its control bytes in `cR`, its key `kS`: the
walks from a group (`iG`), a matching byte (`iB`) and its bucket (`iK`), `iF` the call of
`GPow::find`, `fs` the bucket's leaves where it holds the key; what the leaves keep. -/
structure CacheWalks (jt : List (Nat × Nat)) (cG cB cK : List Nat)
    (iG iB iK iF : Nat) (cR : Reg64) (kS : Sym) (fs : List Leaf)
    (G0 G1 G2 B0 K2 K3 K4 : SState) : Prop where
  wG : run code jt cG iG (sGrp cR) = some
    [⟨[((zeroOf emptyMask).not, true), (zX, true)], G0, .at iF⟩,
     ⟨[((zeroOf emptyMask).not, false), (zX, true)], G1, .at iG⟩,
     ⟨[(zX, false)], G2, .at iB⟩]
  wB : run code jt cB iB sNone = some [⟨[], B0, .at iK⟩]
  wK : run code jt cK iK (sBkt .r9) = some (fs ++
    [⟨[(zBOf .r8, true), (keyC kS, false)], K2, .at iB⟩,
     ⟨[((zeroOf emptyMask1).not, true), (zBOf .r8, false), (keyC kS, false)], K3, .at iF⟩,
     ⟨[((zeroOf emptyMask1).not, false), (zBOf .r8, false), (keyC kS, false)], K4, .at iG⟩])
  hits : ∀ lf ∈ fs, (keyC kS, true) ∈ lf.conds ∧ ∃ i, lf.stop = .at i
  g1 : G1.reg .rcx = some nextC ∧ G1.reg .rdi = some nextD ∧ G1.reg .rsi = some (.reg .rsi) ∧
    G1.reg cR = some (.reg cR) ∧ G1.vreg .mm0 = some (xL .mm0)
  g2 : G2.reg .rcx = some (.bin .and .W64 (.reg .rcx) (.reg .rsi)) ∧ G2.reg .r8 = some grpMask ∧
    G2.reg .rsi = some (.reg .rsi) ∧ G2.reg .rdi = some (.reg .rdi) ∧ G2.reg cR = some (.reg cR) ∧
    G2.vreg .mm0 = some (xL .mm0) ∧ G2.vreg .mm1 = some (grpL 3)
  b0 : B0.reg .r9 = some (bktEnd cR) ∧ B0.reg .rcx = some (.reg .rcx) ∧
    B0.reg .rsi = some (.reg .rsi) ∧ B0.reg .rdi = some (.reg .rdi) ∧ B0.reg .r8 = some (.reg .r8) ∧
    B0.reg cR = some (.reg cR) ∧ B0.vreg .mm0 = some (xL .mm0) ∧ B0.vreg .mm1 = some (xL .mm1)
  k2 : K2.reg .r8 = some (clrLowOf .r8) ∧ K2.reg .rcx = some (.reg .rcx) ∧
    K2.reg .rsi = some (.reg .rsi) ∧ K2.reg .rdi = some (.reg .rdi) ∧ K2.reg cR = some (.reg cR) ∧
    K2.vreg .mm0 = some (xL .mm0) ∧ K2.vreg .mm1 = some (xL .mm1)
  k4 : K4.reg .rcx = some nextK ∧ K4.reg .rdi = some nextD ∧ K4.reg .rsi = some (.reg .rsi) ∧
    K4.reg cR = some (.reg cR) ∧ K4.vreg .mm0 = some (xL .mm0)

/-- `CacheWalks` is `CacheWalksG` at `walk::<Segment>`'s registers (RCX, RDI, RSI, XMM1). -/
theorem CacheWalks.gen [Host] {jt : List (Nat × Nat)} {cG cB cK : List Nat} {iG iB iK iF : Nat}
    {cR : Reg64} {kS : Sym} {fs : List Leaf} {G0 G1 G2 B0 K2 K3 K4 : SState}
    (W : CacheWalks jt cG cB cK iG iB iK iF cR kS fs G0 G1 G2 B0 K2 K3 K4) :
    CacheWalksG code jt cG cB cK iG iB iK iF .rcx .rdi .rsi cR .mm1 kS fs (sGrp cR) sNone
      (sBkt .r9) G0 G1 G2 B0 K2 K3 K4 :=
  ⟨W.wG, W.wB, W.wK, fun lf hlf ↦ ⟨(W.hits lf hlf).1, fun _ _ ↦ by
    obtain ⟨i, hi⟩ := (W.hits lf hlf).2
    rw [hi]; trivial⟩, W.g1, W.g2, W.b0, W.k2, W.k4⟩

end

public section

/-- The cache's mask is a word. -/
theorem _root_.ProverX64V3Clmul.Execute.SegWalk.CacheAt.mask_lt {d : DataMem} {a : BitVec 64}
    {cx : CacheHdr} {c : K → Option Nat} (hca : CacheAt d a cx c) : cx.t.mask < 2 ^ 64 :=
  lt_of_lt_of_eq (LoopEnv.lt_of_wordAt hca.1.mask) (by norm_num)

/-- A vector register kept by a leaf (`xL r`): its bytes. -/
theorem vbyte_keep [Kraken.Labels] {env : Env} {S : SState} {m' : MachineData} (hm : Match env S m')
    {r : RegMm} (h : S.vreg r = some (xL r)) {q : Nat} (hq : q < 16) :
    vbyte (m'.zmms.get512 r) q = vbyte (env.zmms r) q := by
  rw [vbyte_of_vecOk (hm.vregs r _ h) (by omega), byteV_xL r hq]

end

public section

variable [Host] {ρ : RunCfg} {k : Nat} {prog : List Directive} {E : MachineData → List Region → Env}
  {I : MachineData → Prop} {jt : List (Nat × Nat)} {cG cB cK : List Nat} {iG iB iK iF : Nat}
  {pR dR mR cR : Reg64} {gX : RegMm} {kS : Sym} {fs : List Leaf}
  {SG SB SK G0 G1 G2 B0 K2 K3 K4 : SState} {d : DataMem} {a : BitVec 64} {cx : CacheHdr}
  {cache : K → Option Nat}

/-- **The copy's environments at the probe's walks**: at a matching byte (`SB`), at the group at
`pos` (`SG`, its 16 control bytes), at a full bucket `Ib` (`SK`, R9 its end: its key and
exponent), from a machine of `I`; their regions the run `ρ`'s. -/
structure CacheEnvs (ρ : RunCfg) (E : MachineData → List Region → Env) (I : MachineData → Prop)
    (pR mR cR : Reg64) (cx : CacheHdr) (SG SB SK : SState) : Prop where
  none : ∀ m, I m → ∃ ex, OIn ρ (E m ex) ∧ (E m ex).WFRo ∧ Match (E m ex) SB m
  grp : ∀ m pos, I m → pos ≤ cx.t.mask → reg m cR = cx.ctrl →
    reg m pR &&& reg m mR = BitVec.ofNat 64 pos → ∃ ex, OIn ρ (E m ex) ∧ (E m ex).WFRo ∧ Match (E m ex) SG m ∧
      ∀ j < 16, byteV (E m ex) (grpL 3) j = (cx.t.ctrl (pos + j)).toNat
  bkt : ∀ m Ib, I m → Ib ≤ cx.t.mask → cx.t.Full Ib →
    reg m .r9 = cx.ctrl - BitVec.ofNat 64 (16 * Ib) → ∃ ex, OIn ρ (E m ex) ∧ (E m ex).WFRo ∧
      Match (E m ex) SK m ∧ (E m ex).load 3 0 8 = (cx.t.key Ib).toBitVec ∧
      (E m ex).load 3 8 4 = BitVec.ofNat 64 (cx.t.val Ib).toNat

/-- A vector register a leaf keeps, in a copy's environment. -/
theorem RegsE.vbyte {m m' : MachineData} {ex : List Region} {S : SState} (hE : RegsE E)
    (hm : Match (E m ex) S m') {r : RegMm} (h : S.vreg r = some (xL r)) {q : Nat} (hq : q < 16) :
    vbyte (m'.zmms.get512 r) q = vbyte (m.zmms.get512 r) q := by
  rw [vbyte_keep hm h hq, hE.zmms]

/-! ## The scan of a group's matching bytes -/

/-- **A group's matching bytes** (`iB`), the group at `pos` (in `gX`), its stride `stride`: from
the mask `R` (R8) of `BitInv`, the machine reaches a leaf holding the key at `find?`'s byte, or
else `iF` when the group holds an `EMPTY` byte, else the next group (`iG`). -/
theorem bit_loop (hpl : Placed prog k) (hR : ρ.Ok) (hca : CacheAt d a cx cache) (hE : RegsE E)
    (V : CacheEnvs ρ E I pR mR cR cx SG SB SK)
    (W : CacheWalksG prog jt cG cB cK iG iB iK iF pR dR mR cR gX kS fs SG SB SK G0 G1 G2 B0 K2 K3
      K4)
    (kB0 : KeepsE E I B0) (kK2 : KeepsE E I K2) (kK3 : KeepsE E I K3) (kK4 : KeepsE E I K4)
    {y : UInt64} (hkS : ∀ m ex, I m → kS.eval (E m ex) = y.toBitVec)
    {pos stride : Nat} (hpos : pos ≤ cx.t.mask) {R : MachineState → Prop}
    (hit : ∀ j, (List.range 16).find? (cx.t.hit foldHash64 y pos) = some j →
      ∀ lf ∈ fs, ∀ (m : MachineData) (ex : List Region) (st' : MachineState), I m →
        (E m ex).WFRo → lf.Holds (E m ex) k st' →
        (E m ex).load 3 8 4 =
          BitVec.ofNat 64 (cx.t.val ((pos + j) &&& cx.t.mask)).toNat →
        Eventually ρ.tr R st')
    (endE : (List.range 16).find? (cx.t.hit foldHash64 y pos) = none →
      HasEmpty cx.t pos → ∀ st' : MachineState, st'.pc = Host.addrOf (k + iF) → I st'.data →
        Eventually ρ.tr R st')
    (nextG : (List.range 16).find? (cx.t.hit foldHash64 y pos) = none →
      ¬ HasEmpty cx.t pos → ∀ st' : MachineState, st'.pc = Host.addrOf (k + iG) →
        I st'.data →
        (reg st'.data pR).toNat &&& cx.t.mask = (pos + stride + 16) &&& cx.t.mask →
        (reg st'.data dR).toNat = (stride + 16) % 2 ^ 64 →
        reg st'.data mR = BitVec.ofNat 64 cx.t.mask → reg st'.data cR = cx.ctrl →
        (∀ q < 16, vbyte (st'.data.zmms.get512 .mm0) q = (h2 (foldHash64 y)).toNat) →
        Eventually ρ.tr R st') :
    ∀ n Rb j0 (st : MachineState), 16 - j0 < n → st.pc = Host.addrOf (k + iB) → I st.data →
      reg st.data pR = BitVec.ofNat 64 pos → (reg st.data dR).toNat = stride % 2 ^ 64 →
      reg st.data mR = BitVec.ofNat 64 cx.t.mask → reg st.data cR = cx.ctrl →
      reg st.data .r8 = BitVec.ofNat 64 Rb → Rb ≠ 0 → Rb < 2 ^ 16 →
      BitInv foldHash64 cx.t y pos Rb j0 →
      (∀ q < 16, vbyte (st.data.zmms.get512 .mm0) q = (h2 (foldHash64 y)).toNat) →
      (∀ q < 16, vbyte (st.data.zmms.get512 gX) q = (cx.t.ctrl (pos + q)).toNat) →
      Eventually ρ.tr R st
  | 0, _, _, _, h, _, _, _, _, _, _, _, _, _, _, _, _ => absurd h (Nat.not_lt_zero _)
  | n + 1, Rb, j0, st, hn, hpc, P, hcx, hdi, hsi, hcR, hr8, hR0, hRlt, hinv, hx0, hx1 => by
    obtain ⟨mp, hrep, -⟩ := hca.2
    have hmlt := hca.mask_lt
    -- The lowest matching byte `b`, its bucket `Ib`, a full one.
    obtain ⟨hbit, hlow, hb16⟩ := ctz_spec hRlt hR0
    set b := (BitVec.ofNat 32 Rb).ctz.toNat with hb
    obtain ⟨hj0b, -, hcb⟩ := hinv.lowest_ge hbit
    set Ib := (pos + b) &&& cx.t.mask with hIb
    have hIm : Ib ≤ cx.t.mask := Nat.and_le_right
    have hlt : (cx.t.ctrl (pos + b)).toNat < 0x80 := by
      rw [hcb]; exact HashTable.RawTable.h2_lt (foldHash64_lt y)
    have hfull : cx.t.Full Ib := by
      unfold HashTable.RawTable.Full
      rw [← hrep.shape.ctrl_full hpos hb16 hlt]
      exact hlt
    -- The bucket's end.
    obtain ⟨exB, hinB, hwfB, hmB⟩ := V.none st.data P
    obtain ⟨b9, bcx, bsi, bdi, b8, bcR, bx0, bx1⟩ := W.b0
    refine walk_in hR hpl W.wB hwfB hinB ⟨trivial, trivial⟩ hpc hmB
      ⟨fun st1 ⟨hm1, _, hpc1⟩ ↦ ?_, trivial⟩ (hE.mem _ _)
    have P1 := kB0 P hwfB hm1
    have h9 : reg st1.data .r9 = cx.ctrl - BitVec.ofNat 64 (16 * Ib) :=
      (hm1.regs _ _ b9).trans (eval_bucketEnd ((hE.regs _ _ _).trans hcR)
        ((hE.regs _ _ _).trans hcx) ((hE.regs _ _ _).trans hr8) ((hE.regs _ _ _).trans hsi) hmlt)
    have cx1 : reg st1.data pR = BitVec.ofNat 64 pos := (hE.keep hm1 bcx).trans hcx
    have di1 : reg st1.data dR = reg st.data dR := hE.keep hm1 bdi
    have si1 : reg st1.data mR = BitVec.ofNat 64 cx.t.mask := (hE.keep hm1 bsi).trans hsi
    have r81 : reg st1.data .r8 = BitVec.ofNat 64 Rb := (hE.keep hm1 b8).trans hr8
    have cR1 : reg st1.data cR = cx.ctrl := (hE.keep hm1 bcR).trans hcR
    have x01 : ∀ q < 16, vbyte (st1.data.zmms.get512 .mm0) q = (h2 (foldHash64 y)).toNat :=
      fun q hq ↦ (hE.vbyte hm1 bx0 hq).trans (hx0 q hq)
    have x11 : ∀ q < 16, vbyte (st1.data.zmms.get512 gX) q = (cx.t.ctrl (pos + q)).toNat :=
      fun q hq ↦ (hE.vbyte hm1 bx1 hq).trans (hx1 q hq)
    -- The bucket's key against the key.
    obtain ⟨exK, hinK, hwfK, hmK, hkey, hval⟩ := V.bkt st1.data Ib P1 hIm hfull h9
    set envK := E st1.data exK with henvK
    have hkC : (keyC kS).eval envK = decide (cx.t.key Ib = y) :=
      eval_keyC (hkS _ _ P1) hkey
    have hzB : (zBOf .r8).eval envK = !decide (Rb &&& (Rb - 1) = 0) :=
      eval_zBOf (env := envK) ((hE.regs _ _ _).trans r81) (by omega) hRlt
    have hgK : ∀ j < 16, byteV envK (xL gX) j = (cx.t.ctrl (pos + j)).toNat :=
      fun j hj ↦ (byteV_xL gX hj).trans (by rw [hE.zmms]; exact x11 j hj)
    have hE1 : ((emptyOf gX).eval envK).toNat = 0 ↔ ¬ HasEmpty cx.t pos := empty_zero hgK
    have hz1 : (zeroOf (emptyOf gX)).eval envK = decide (((emptyOf gX).eval envK).toNat = 0) :=
      eval_zeroOf (movmsk_cmpeq_lt _ _)
    refine walk_inC hR hpl W.wK hwfK hinK (hE.mem _ _) (fun lf hlf ↦ ?_) hpc1 hmK fun lf hlf st2 hH ↦ ?_
    · rcases List.mem_append.mp hlf with hlf | hlf
      · exact (W.hits lf hlf).2 _ _
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hlf
        rcases hlf with rfl | rfl | rfl <;> trivial
    have hH' := hH
    obtain ⟨hm2, hc, hpc2⟩ := hH'
    rcases List.mem_append.mp hlf with hlf | hlf
    · -- The key: `find?`'s byte.
      have hk : (keyC kS).eval envK = true := mem_of_allOf hc (W.hits lf hlf).1
      rw [hkC] at hk
      exact hit b (bitInv_hit hinv hbit hlow (of_decide_eq_true hk)) lf hlf st1.data _ st2 P1
        hwfK hH hval
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hlf
    obtain ⟨k8, kcx, ksi, kdi, kcR, kx0, kx1⟩ := W.k2
    obtain ⟨n4cx, n4di, n4si, n4cR, n4x0⟩ := W.k4
    rcases hlf with rfl | rfl | rfl
    · -- Another key, more matching bytes: the next.
      have hb' : (zBOf .r8).eval envK = true := hc.1
      have hk' : (keyC kS).eval envK = false := hc.2.1
      rw [hzB, Bool.not_eq_true', decide_eq_false_iff_not] at hb'
      rw [hkC, decide_eq_false_iff_not] at hk'
      exact bit_loop hpl hR hca hE V W kB0 kK2 kK3 kK4 hkS hpos hit endE nextG n (Rb &&& (Rb - 1))
        (b + 1) st2 (by omega) hpc2 (kK2 P1 hwfK hm2) ((hE.keep hm2 kcx).trans cx1)
        (by rw [hE.keep hm2 kdi, di1]; exact hdi) ((hE.keep hm2 ksi).trans si1)
        ((hE.keep hm2 kcR).trans cR1)
        ((hm2.regs _ _ k8).trans
          (eval_clrLowOf (env := envK) ((hE.regs _ _ _).trans r81) (by omega) hRlt)) hb'
        (Nat.lt_of_le_of_lt Nat.and_le_left hRlt) (bitInv_next hinv hbit hlow hk')
        (fun q hq ↦ (hE.vbyte hm2 kx0 hq).trans (x01 q hq))
        (fun q hq ↦ (hE.vbyte hm2 kx1 hq).trans (x11 q hq))
    · -- No byte left, an `EMPTY` byte: the miss.
      have he : ((zeroOf (emptyOf gX)).not).eval envK = true := hc.1
      have hb' : (zBOf .r8).eval envK = false := hc.2.1
      have hk' : (keyC kS).eval envK = false := hc.2.2.1
      rw [hzB, Bool.not_eq_false', decide_eq_true_eq] at hb'
      rw [hkC, decide_eq_false_iff_not] at hk'
      have hinv' := bitInv_next hinv hbit hlow hk'
      rw [hb'] at hinv'
      simp only [SBool.eval, Bool.not_eq_true', hz1, decide_eq_false_iff_not] at he
      have hhe : HasEmpty cx.t pos := Classical.byContradiction fun h ↦ he (hE1.mpr h)
      exact endE (bitInv_none hinv') hhe st2 hpc2 (kK3 P1 hwfK hm2)
    · -- No byte left, no `EMPTY` byte: the next group.
      have he : ((zeroOf (emptyOf gX)).not).eval envK = false := hc.1
      have hb' : (zBOf .r8).eval envK = false := hc.2.1
      have hk' : (keyC kS).eval envK = false := hc.2.2.1
      rw [hzB, Bool.not_eq_false', decide_eq_true_eq] at hb'
      rw [hkC, decide_eq_false_iff_not] at hk'
      have hinv' := bitInv_next hinv hbit hlow hk'
      rw [hb'] at hinv'
      simp only [SBool.eval, Bool.not_eq_false', hz1, decide_eq_true_eq] at he
      have hdi' : (reg st1.data dR).toNat = stride % 2 ^ 64 := by rw [di1]; exact hdi
      refine nextG (bitInv_none hinv') (hE1.mp he) st2 hpc2 (kK4 P1 hwfK hm2) ?_ ?_
        ((hE.keep hm2 n4si).trans si1) ((hE.keep hm2 n4cR).trans cR1)
        (fun q hq ↦ (hE.vbyte hm2 n4x0 hq).trans (x01 q hq))
      · rw [show reg st2.data pR = _ from hm2.regs _ _ n4cx]
        change (BinOp.apply .add .W64 (BitVec.ofNat 64 16)
          (BinOp.apply .add .W64 (envK.regs dR) (envK.regs pR))).toNat &&& _ = _
        simp only [BinOp.apply, low_W64, ext_W64, henvK, hE.regs]
        rw [cx1, BitVec.toNat_add, BitVec.toNat_add, hdi', BitVec.toNat_ofNat, BitVec.toNat_ofNat,
          ← and_mask_mod (x := pos + stride + 16) hmlt]
        refine congrArg (· &&& cx.t.mask) ?_
        omega
      · rw [show reg st2.data dR = _ from hm2.regs _ _ n4di]
        change (BinOp.apply .add .W64 (BitVec.ofNat 64 16) (envK.regs dR)).toNat = _
        simp only [BinOp.apply, low_W64, ext_W64, henvK, hE.regs]
        rw [BitVec.toNat_add, hdi', BitVec.toNat_ofNat]
        omega

/-! ## The groups -/

/-- **A group** (`iG`) at `pos`, stride `stride`, the probe's `find` its probe from there: the
machine reaches a leaf holding the key at `find`'s bucket, `iF` when `find` misses, or (`next`)
the next group, `find` its probe from there. -/
theorem group_step (hpl : Placed prog k) (hR : ρ.Ok) (hca : CacheAt d a cx cache) (hE : RegsE E)
    (V : CacheEnvs ρ E I pR mR cR cx SG SB SK)
    (W : CacheWalksG prog jt cG cB cK iG iB iK iF pR dR mR cR gX kS fs SG SB SK G0 G1 G2 B0 K2 K3
      K4)
    (kG0 : KeepsE E I G0) (kG1 : KeepsE E I G1) (kG2 : KeepsE E I G2) (kB0 : KeepsE E I B0)
    (kK2 : KeepsE E I K2) (kK3 : KeepsE E I K3) (kK4 : KeepsE E I K4)
    {y : UInt64} (hkS : ∀ m ex, I m → kS.eval (E m ex) = y.toBitVec)
    {R : MachineState → Prop}
    (hitK : ∀ i, cx.t.find foldHash64 y = some i → ∀ lf ∈ fs, ∀ (m : MachineData)
      (ex : List Region) (st' : MachineState), I m → (E m ex).WFRo →
      lf.Holds (E m ex) k st' →
      (E m ex).load 3 8 4 = BitVec.ofNat 64 (cx.t.val i).toNat →
      Eventually ρ.tr R st')
    (missK : cx.t.find foldHash64 y = none → ∀ st' : MachineState,
      st'.pc = Host.addrOf (k + iF) → I st'.data → Eventually ρ.tr R st')
    {F pos stride : Nat}
    (hF : cx.t.find foldHash64 y = cx.t.probe foldHash64 y (F + 1) pos stride)
    (next : ¬ HasEmpty cx.t pos →
      cx.t.find foldHash64 y =
        cx.t.probe foldHash64 y F ((pos + stride + 16) &&& cx.t.mask) (stride + 16) →
      ∀ st' : MachineState, st'.pc = Host.addrOf (k + iG) → I st'.data →
        (reg st'.data pR).toNat &&& cx.t.mask = (pos + stride + 16) &&& cx.t.mask →
        (reg st'.data dR).toNat = (stride + 16) % 2 ^ 64 →
        reg st'.data mR = BitVec.ofNat 64 cx.t.mask → reg st'.data cR = cx.ctrl →
        (∀ q < 16, vbyte (st'.data.zmms.get512 .mm0) q = (h2 (foldHash64 y)).toNat) →
        Eventually ρ.tr R st')
    {st : MachineState} (hpc : st.pc = Host.addrOf (k + iG)) (P : I st.data)
    (hcx : (reg st.data pR).toNat &&& cx.t.mask = pos)
    (hdi : (reg st.data dR).toNat = stride % 2 ^ 64)
    (hsi : reg st.data mR = BitVec.ofNat 64 cx.t.mask) (hcR : reg st.data cR = cx.ctrl)
    (hx0 : ∀ q < 16, vbyte (st.data.zmms.get512 .mm0) q = (h2 (foldHash64 y)).toNat) :
    Eventually ρ.tr R st := by
  have hmlt := hca.mask_lt
  have hposm : pos ≤ cx.t.mask := hcx ▸ Nat.and_le_right
  have hand : reg st.data pR &&& reg st.data mR = BitVec.ofNat 64 pos := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, hsi, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hmlt, hcx,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hposm hmlt)]
  obtain ⟨ex, hin, hwf, hm, hbytes⟩ := V.grp st.data pos P hposm hcR hand
  set env := E st.data ex with henv
  have hx : ∀ q < 16, vbyte (env.zmms .mm0) q = (h2 (foldHash64 y)).toNat := fun q hq ↦ by
    rw [henv, hE.zmms]; exact hx0 q hq
  set Rb := (grpMask.eval env).toNat with hRb
  have hinv : BitInv foldHash64 cx.t y pos Rb 0 := bitInv_start (grp_bits hbytes hx)
  have hEm : (emptyMask.eval env).toNat = 0 ↔ ¬ HasEmpty cx.t pos := empty_zero hbytes
  have hz : (zeroOf emptyMask).eval env = decide ((emptyMask.eval env).toNat = 0) :=
    eval_zeroOf emptyMask_lt
  have hzX : zX.eval env = decide (Rb = 0) := eval_zX
  obtain ⟨g1cx, g1di, g1si, g1cR, g1x0⟩ := W.g1
  obtain ⟨g2cx, g28, g2si, g2di, g2cR, g2x0, g2x1⟩ := W.g2
  refine walk_in hR hpl W.wG hwf hin ⟨trivial, trivial, trivial, trivial⟩ hpc hm
    ⟨fun st1 ⟨hm1, hc, hpc1⟩ ↦ ?_, fun st1 ⟨hm1, hc, hpc1⟩ ↦ ?_,
      fun st1 ⟨hm1, hc, hpc1⟩ ↦ ?_, trivial⟩ (hE.mem _ _)
  · -- No matching byte, an `EMPTY` byte: the miss.
    have he : ((zeroOf emptyMask).not).eval env = true := hc.1
    have h0 : zX.eval env = true := hc.2.1
    simp only [SBool.eval, Bool.not_eq_true', hz, decide_eq_false_iff_not] at he
    rw [hzX, decide_eq_true_eq] at h0
    rw [h0] at hinv
    have hhe : HasEmpty cx.t pos := Classical.byContradiction fun h ↦ he (hEm.mpr h)
    have hfn : cx.t.find foldHash64 y = none := by
      rw [hF]; exact probe_miss (bitInv_none hinv) hhe
    exact missK hfn st1 hpc1 (kG0 P hwf hm1)
  · -- No matching byte, no `EMPTY` byte: the next group.
    have he : ((zeroOf emptyMask).not).eval env = false := hc.1
    have h0 : zX.eval env = true := hc.2.1
    simp only [SBool.eval, Bool.not_eq_false', hz, decide_eq_true_eq] at he
    rw [hzX, decide_eq_true_eq] at h0
    rw [h0] at hinv
    have hne := hEm.mp he
    refine next hne (by rw [hF]; exact probe_step (bitInv_none hinv) hne) st1 hpc1
      (kG1 P hwf hm1) ?_ ?_ ((hE.keep hm1 g1si).trans hsi) ((hE.keep hm1 g1cR).trans hcR)
      (fun q hq ↦ (vbyte_keep hm1 g1x0 hq).trans (hx q hq))
    · rw [show reg st1.data pR = _ from hm1.regs _ _ g1cx]
      change (BinOp.apply .add .W64 (BitVec.ofNat 64 16) (BinOp.apply .add .W64 (env.regs dR)
        (BinOp.apply .and .W64 (env.regs pR) (env.regs mR)))).toNat &&& _ = _
      simp only [BinOp.apply, low_W64, ext_W64, henv, hE.regs]
      rw [hand, BitVec.toNat_add, BitVec.toNat_add, hdi, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        ← and_mask_mod (x := pos + stride + 16) hmlt]
      congr 1
      omega
    · rw [show reg st1.data dR = _ from hm1.regs _ _ g1di]
      change (BinOp.apply .add .W64 (BitVec.ofNat 64 16) (env.regs dR)).toNat = _
      simp only [BinOp.apply, low_W64, ext_W64, henv, hE.regs]
      rw [BitVec.toNat_add, hdi, BitVec.toNat_ofNat]
      omega
  · -- Matching bytes: the scan.
    have h0 : zX.eval env = false := hc.1
    rw [hzX, decide_eq_false_iff_not] at h0
    have hgx : ∀ q < 16, vbyte (st1.data.zmms.get512 gX) q = (cx.t.ctrl (pos + q)).toNat :=
      fun q hq ↦ (vbyte_of_vecOk (hm1.vregs _ _ g2x1) (by omega)).trans (hbytes q hq)
    exact bit_loop hpl hR hca hE V W kB0 kK2 kK3 kK4 hkS hposm
      (fun j hf ↦ hitK _ (by rw [hF]; exact probe_hit hf))
      (fun hf he ↦ missK (by rw [hF]; exact probe_miss hf he))
      (fun hf hne ↦ next hne (by rw [hF]; exact probe_step hf hne))
      17 Rb 0 st1 (by omega) hpc1 (kG2 P hwf hm1)
      ((hm1.regs _ _ g2cx).trans (by
        change BinOp.apply .and .W64 (env.regs pR) (env.regs mR) = _
        simp only [BinOp.apply, low_W64, ext_W64, henv, hE.regs]
        exact hand))
      (by rw [hE.keep hm1 g2di]; exact hdi) ((hE.keep hm1 g2si).trans hsi)
      ((hE.keep hm1 g2cR).trans hcR) ((hm1.regs _ _ g28).trans (toNat_ofNat_toNat _).symm) h0
      (ProverX64V3Clmul.Execute.WalkMem.Spread.grpMask_lt) hinv
      (fun q hq ↦ (vbyte_keep hm1 g2x0 hq).trans (hx q hq)) hgx

/-- **The groups**, up to one holding an `EMPTY` byte `n` on (`stepPos`), `find` the probe from
the group at `pos`. -/
theorem group_loop (hpl : Placed prog k) (hR : ρ.Ok) (hca : CacheAt d a cx cache) (hE : RegsE E)
    (V : CacheEnvs ρ E I pR mR cR cx SG SB SK)
    (W : CacheWalksG prog jt cG cB cK iG iB iK iF pR dR mR cR gX kS fs SG SB SK G0 G1 G2 B0 K2 K3
      K4)
    (kG0 : KeepsE E I G0) (kG1 : KeepsE E I G1) (kG2 : KeepsE E I G2) (kB0 : KeepsE E I B0)
    (kK2 : KeepsE E I K2) (kK3 : KeepsE E I K3) (kK4 : KeepsE E I K4)
    {y : UInt64} (hkS : ∀ m ex, I m → kS.eval (E m ex) = y.toBitVec)
    {R : MachineState → Prop}
    (hitK : ∀ i, cx.t.find foldHash64 y = some i → ∀ lf ∈ fs, ∀ (m : MachineData)
      (ex : List Region) (st' : MachineState), I m → (E m ex).WFRo →
      lf.Holds (E m ex) k st' →
      (E m ex).load 3 8 4 = BitVec.ofNat 64 (cx.t.val i).toNat →
      Eventually ρ.tr R st')
    (missK : cx.t.find foldHash64 y = none → ∀ st' : MachineState,
      st'.pc = Host.addrOf (k + iF) → I st'.data → Eventually ρ.tr R st') :
    ∀ n F pos stride (st : MachineState),
      cx.t.find foldHash64 y = cx.t.probe foldHash64 y F pos stride → n < F →
      HasEmpty cx.t (stepPos cx.t.mask n pos stride) →
      st.pc = Host.addrOf (k + iG) → I st.data →
      (reg st.data pR).toNat &&& cx.t.mask = pos →
      (reg st.data dR).toNat = stride % 2 ^ 64 →
      reg st.data mR = BitVec.ofNat 64 cx.t.mask → reg st.data cR = cx.ctrl →
      (∀ q < 16, vbyte (st.data.zmms.get512 .mm0) q = (h2 (foldHash64 y)).toNat) →
      Eventually ρ.tr R st := by
  intro n
  induction n with
  | zero =>
    intro F pos stride st hF hn hEm hpc P hcx hdi hsi hcR hx0
    obtain ⟨F', rfl⟩ : ∃ F', F = F' + 1 := ⟨F - 1, by omega⟩
    exact group_step hpl hR hca hE V W kG0 kG1 kG2 kB0 kK2 kK3 kK4 hkS hitK missK hF
      (fun hne ↦ absurd hEm hne) hpc P hcx hdi hsi hcR hx0
  | succ n ih =>
    intro F pos stride st hF hn hEm hpc P hcx hdi hsi hcR hx0
    obtain ⟨F', rfl⟩ : ∃ F', F = F' + 1 := ⟨F - 1, by omega⟩
    exact group_step hpl hR hca hE V W kG0 kG1 kG2 kB0 kK2 kK3 kK4 hkS hitK missK hF
      (fun _ hF' st' ↦ ih F' _ _ st' hF' (by omega) hEm) hpc P hcx hdi hsi hcR hx0

/-- **The probe of a segment's cache, for any copy** (`CacheAt d a cx cache`), for the key `x`,
from its first group (`iG`, `pR` the key's hash, `dR` zero, `mR` the mask, `cR` the control bytes,
XMM0 the key's `h2`) under the invariant `I`: the machine reaches the copy's `GPow::find` (`iF`)
with no exponent for `x` in the cache, or a leaf of `fs`, from a machine `m` of `I` in the
bucket's environment, the bucket's exponent `e` (its `8`, a `u32`) the cache's for `x`. -/
theorem table_probe (hpl : Placed prog k) (hR : ρ.Ok) (hca : CacheAt d a cx cache) (hE : RegsE E)
    (V : CacheEnvs ρ E I pR mR cR cx SG SB SK)
    (W : CacheWalksG prog jt cG cB cK iG iB iK iF pR dR mR cR gX kS fs SG SB SK G0 G1 G2 B0 K2 K3
      K4)
    (kG0 : KeepsE E I G0) (kG1 : KeepsE E I G1) (kG2 : KeepsE E I G2) (kB0 : KeepsE E I B0)
    (kK2 : KeepsE E I K2) (kK3 : KeepsE E I K3) (kK4 : KeepsE E I K4)
    {x : K} (hkS : ∀ m ex, I m → kS.eval (E m ex) = x.lane.toBitVec)
    {st : MachineState} (hpc : st.pc = Host.addrOf (k + iG)) (P : I st.data)
    (hcx : reg st.data pR = BitVec.ofNat 64 (foldHash64 x.lane)) (hdi : reg st.data dR = 0#64)
    (hsi : reg st.data mR = BitVec.ofNat 64 cx.t.mask) (hcR : reg st.data cR = cx.ctrl)
    (hx0 : ∀ q < 16, vbyte (st.data.zmms.get512 .mm0) q = (h2 (foldHash64 x.lane)).toNat)
    {R : MachineState → Prop}
    (miss : ∀ st' : MachineState, st'.pc = Host.addrOf (k + iF) → I st'.data →
      cache x = none → Eventually ρ.tr R st')
    (found : ∀ lf ∈ fs, ∀ (m : MachineData) (ex : List Region) (st' : MachineState) (e : Nat),
      I m → (E m ex).WFRo → lf.Holds (E m ex) k st' →
      (E m ex).load 3 8 4 = BitVec.ofNat 64 e → e < 2 ^ 32 →
      cache x = some e → Eventually ρ.tr R st') :
    Eventually ρ.tr R st := by
  obtain ⟨mp, hrep, -⟩ := hca.2
  obtain ⟨n, hn, hEm⟩ := hasEmpty_of_rep hrep (foldHash64 x.lane)
  refine group_loop hpl hR hca hE V W kG0 kG1 kG2 kB0 kK2 kK3 kK4 hkS
    (fun i hf lf hlf m ex st' Pm hwf hH hv ↦ found lf hlf m ex st' _ Pm hwf hH hv
      (UInt32.toNat_lt _) (cache_find_some hca hf).2.2.2)
    (fun hf st' hpc' P' ↦ miss st' hpc' P' (cache_find_none hca hf))
    n (cx.t.mask + 1) _ 0 st rfl hn hEm hpc P
    (by rw [hcx, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (foldHash64_lt _)])
    (by rw [hdi]; rfl) hsi hcR hx0

end

public section

variable [Host] {ρ : RunCfg} {k : Nat} {z : HCtx}

omit [Host] in
/-- The cache's block is one of the segment's tables' blocks. -/
theorem cblock_mem (hm : z.h.cx.t.mask ≠ 0) : ((z.h.cx.ctrl - BitVec.ofNat 64 (16 * (z.h.cx.t.mask + 1)),
    16 * (z.h.cx.t.mask + 1) + z.h.cx.t.mask + 1 + 16) : Region) ∈ z.h.blocks := by
  rw [blocks_cache]
  simp only [cacheBlock, HashTable.block, hm, ↓reduceIte, ctrlOff_of_dvd (show 16 % 16 = 0 from rfl), List.mem_append, List.mem_singleton]
  exact .inl (.inr trivial)

/-- **The group at `pos`** of the cache's control bytes is the run's to read. -/
theorem grp_rd (hR : ρ.Ok) (hI : HIn ρ z) (H : HFrame z) {d : DataMem} (hd : d = z.m0.dmem) {pos : Nat} (hpos : pos ≤ z.h.cx.t.mask) :
    ∀ i < 16, ρ.Rd d (z.h.cx.ctrl + BitVec.ofNat 64 pos + BitVec.ofNat 64 i) := by
  subst hd
  by_cases hm : z.h.cx.t.mask = 0
  · intro i hi
    rw [show pos = 0 by omega, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
    exact hI.empty _ (by simp [emptyCtrls, hm]) _ _ (ProverAsm.Runtime.inRange_at _ hi)
  · have h := (hI.has_block hR H.on.rt.2.1 H.on.rt.2.2.1 H.on.held rfl (cblock_mem hm)).sub (o := 16 * (z.h.cx.t.mask + 1) + pos) (k := 16)
      (by dsimp only; omega)
    rw [BitVec.ofNat_add, ← BitVec.add_assoc, BitVec.sub_add_cancel] at h
    exact fun i hi ↦ (h i hi).1

/-- **A bucket of the cache** is the run's to read. -/
theorem bkt_rd (hR : ρ.Ok) (hI : HIn ρ z) (H : HFrame z) {d : DataMem} (hd : d = z.m0.dmem) {Ib : Nat} (hb : Ib ≤ z.h.cx.t.mask) (hm : z.h.cx.t.mask ≠ 0) :
    ∀ i < 16, ρ.Rd d (HashTable.bucketAt z.h.cx.ctrl 16 Ib + BitVec.ofNat 64 i) := by
  subst hd
  have h := (hI.has_block hR H.on.rt.2.1 H.on.rt.2.2.1 H.on.held rfl (cblock_mem hm)).sub (o := 16 * (z.h.cx.t.mask - Ib)) (k := 16)
    (by dsimp only; omega)
  rw [show z.h.cx.ctrl - BitVec.ofNat 64 (16 * (z.h.cx.t.mask + 1)) + BitVec.ofNat 64 (16 * (z.h.cx.t.mask - Ib)) =
      HashTable.bucketAt z.h.cx.ctrl 16 Ib by
    unfold HashTable.bucketAt
    rw [show 16 * (z.h.cx.t.mask + 1) = 16 * (z.h.cx.t.mask - Ib) + 16 * (Ib + 1) by rw [← Nat.mul_add]; congr 1; omega, BitVec.ofNat_add]
    generalize BitVec.ofNat 64 (16 * (z.h.cx.t.mask - Ib)) = a
    generalize BitVec.ofNat 64 (16 * (Ib + 1)) = b
    bv_omega] at h
  exact fun i hi ↦ (h i hi).1

/-- A table with a full bucket has more than one bucket. -/
theorem mask_ne (H : HFrame z) {Ib : Nat} (hb : Ib ≤ z.h.cx.t.mask) (hf : z.h.cx.t.Full Ib) : z.h.cx.t.mask ≠ 0 := fun h0 ↦ by
  obtain ⟨mp, hrep, -⟩ := cache_rep H
  have := (hrep.empty h0).2.2 0 (by decide)
  rw [show Ib = 0 by omega] at hf
  unfold RawTable.Full at hf
  rw [this] at hf
  exact absurd hf (by decide)

/-- **The probe of the segment's cache** for the key `x` in a copy of `walk::<Segment>`
(`table_probe` at its registers and environments), from its first group (`iG`, RCX the key's
hash, RDI zero, RSI the mask, `cR` the control bytes, XMM0 the key's `h2`) under the invariant
`I`: the machine reaches the copy's `GPow::find` (`iF`) with no exponent for `x` in the cache, or
a leaf of `fs`, from a machine `m` of `I` in the bucket's environment, the bucket's exponent `e`
(its `8`, a `u32`) the cache's for `x`. -/
theorem cache_probe (hpl : Placed code k) (hR : ρ.Ok) (hI : HIn ρ z) (H : HFrame z) (hw0 : GWords z z.m0.dmem)
    {I : MachineData → Prop}
    (hIon : ∀ {m : MachineData}, I m → m.dmem = z.m0.dmem ∧ rspOf m = z.R ∧ reg m .rax = z.ga)
    {jt : List (Nat × Nat)} {cG cB cK : List Nat} {iG iB iK iF : Nat} {cR : Reg64} {kS : Sym}
    {fs : List Leaf} {G0 G1 G2 B0 K2 K3 K4 : SState}
    (W : CacheWalks jt cG cB cK iG iB iK iF cR kS fs G0 G1 G2 B0 K2 K3 K4)
    (kG0 : Keeps z I G0) (kG1 : Keeps z I G1) (kG2 : Keeps z I G2) (kB0 : Keeps z I B0)
    (kK2 : Keeps z I K2) (kK3 : Keeps z I K3) (kK4 : Keeps z I K4)
    {x : K} (hkS : ∀ m ex ret, I m → kS.eval (genv z m ex ret) = x.lane.toBitVec)
    {st : MachineState} (hpc : st.pc = Host.addrOf (k + iG)) (P : I st.data)
    (hcx : reg st.data .rcx = BitVec.ofNat 64 (foldHash64 x.lane)) (hdi : reg st.data .rdi = 0#64)
    (hsi : reg st.data .rsi = BitVec.ofNat 64 z.h.cx.t.mask) (hcR : reg st.data cR = z.h.cx.ctrl)
    (hx0 : ∀ q < 16, vbyte (st.data.zmms.get512 .mm0) q = (h2 (foldHash64 x.lane)).toNat)
    {R : MachineState → Prop}
    (miss : ∀ st' : MachineState, st'.pc = Host.addrOf (k + iF) → I st'.data →
      z.s.seg.cache x = none → Eventually ρ.tr R st')
    (found : ∀ lf ∈ fs, ∀ (m : MachineData) (ex : List Region) (st' : MachineState) (e : Nat),
      I m → (genv z m ex 0).WFRo → lf.Holds (genv z m ex 0) k st' →
      (genv z m ex 0).load 3 8 4 = BitVec.ofNat 64 e → e < 2 ^ 32 →
      z.s.seg.cache x = some e → Eventually ρ.tr R st') :
    Eventually ρ.tr R st :=
  have kE : ∀ {S : SState}, Keeps z I S → KeepsE (fun m ex ↦ genv z m ex 0) I S :=
    fun h _ _ _ Pm hwf hm ↦ h Pm hwf hm
  table_probe (E := fun m ex ↦ genv z m ex 0) hpl hR (cache_at H)
    ⟨fun _ _ ↦ rfl, fun _ _ _ ↦ rfl, fun _ _ _ ↦ rfl⟩
    ⟨fun m Pm ↦
      have ⟨hd, hr, hax⟩ := hIon Pm
      ⟨[], genv_in hR hI (fun _ h ↦ nomatch h), genv_none H hd hr (by rw [hd]; exact hw0) hax 0⟩,
    fun m _ Pm hpos hc hand ↦
      have ⟨hd, hr, hax⟩ := hIon Pm
      ⟨_, genv_in hR hI (fun e he ↦ by rw [List.mem_singleton.1 he]; exact grp_rd hR hI H hd hpos), genv_grp H hd hr (by rw [hd]; exact hw0) hpos hc hand hax 0⟩,
    fun m _ Pm hle hf h9 ↦
      have ⟨hd, hr, hax⟩ := hIon Pm
      ⟨_, genv_in hR hI (fun e he ↦ by rw [List.mem_singleton.1 he]; exact bkt_rd hR hI H hd hle (mask_ne H hle hf)),
        genv_bkt H hd hr (by rw [hd]; exact hw0) hle hf h9 hax 0⟩⟩
    W.gen (kE kG0) (kE kG1) (kE kG2) (kE kB0) (kE kK2) (kE kK3) (kE kK4)
    (fun m ex Pm ↦ hkS m ex 0 Pm) hpc P hcx hdi hsi hcR hx0 miss found

end

#guard_axioms cache_probe

end ProverX64V3Clmul.Execute.SegWalk.GLog
