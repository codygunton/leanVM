module

public import ProverX64V3Clmul.Execute.SegWalk.GLog.CacheEnv
public import ProverX64V3Clmul.Execute.SegWalk.GLog.Probe
import ProverAsm.Heavy

/-!
# `walk::<Segment>`'s inlined `g_log_below` (x86-64): the probe of the segment's cache

Every copy probes the segment's cache with the same code, up to the register `cR` of its control
bytes and the term `kS` of its key: from a group (`iG`, `sGrp cR`, RCX the position, RDI the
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
open ProverAsm.Runtime.HashTable (RawTable h2)
open ProverX64V3Clmul.Execute.WalkMem.Spread (grpL xL zeroOf grpMask emptyMask emptyMask1 zX
  eval_zX eval_zeroOf grpMask_lt emptyMask_lt emptyMask1_lt byteV_xL)
open ProverX64V3Clmul.Pool.Fixups (byteV vbyte bucketIdxOf zBOf clrLowOf ctz_spec eval_zBOf
  eval_clrLowOf toNat_ofNat_toNat and_mask_mod)
open LeanVM.Parameters (K)

@[expose] public section

/-- **`S` keeps `I`**: a leaf `S` of a walk from a machine of `I` ends at one. -/
def Keeps [Kraken.Labels] (z : HCtx) (I : MachineData → Prop) (S : SState) : Prop :=
  ∀ ⦃m m' : MachineData⦄ ⦃ex : List Region⦄ ⦃ret : BitVec 64⦄, I m →
    (genv z m ex ret).WFRo → Match (genv z m ex ret) S m' → I m'

/-- The next group's position after a group without a matching byte, `16 + RDI + (RCX & RSI)`. -/
def nextC : Sym :=
  .bin .add .W64 (.lit 16) (.bin .add .W64 (.reg .rdi) (.bin .and .W64 (.reg .rcx) (.reg .rsi)))

/-- The next group's position after the scan, `16 + RDI + RCX`. -/
def nextK : Sym := .bin .add .W64 (.lit 16) (.bin .add .W64 (.reg .rdi) (.reg .rcx))

/-- The next stride, `16 + RDI`. -/
def nextD : Sym := .bin .add .W64 (.lit 16) (.reg .rdi)

/-- The lowest matching byte's bucket's end, `c - 16 · ((RCX + tzcnt R8) & RSI)`. -/
def bktEnd (c : Reg64) : Sym :=
  .bin .sub .W64 (.reg c) (.bin .shl .W64 (bucketIdxOf .rcx .r8 .rsi) (.lit 4))

/-- **A copy's cache probe**, its control bytes in `cR`, its key `kS`: the walks from a group
(`iG`), a matching byte (`iB`) and its bucket (`iK`), `iF` the call of `GPow::find`, `fs` the
bucket's leaves where it holds the key; what the leaves keep. -/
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

end

public section

variable [Kraken.Labels] {z : HCtx}

omit [Kraken.Labels] in
/-- The cache's mask is a word. -/
theorem cmask_lt [Kraken.Labels] (H : HFrame z) : z.h.cx.t.mask < 2 ^ 64 :=
  lt_of_lt_of_eq (LoopEnv.lt_of_wordAt (cache_at H).1.mask) (by norm_num)

/-- A vector register kept by a leaf (`xL r`): its bytes. -/
theorem vbyte_keep {env : Env} {S : SState} {m' : MachineData} (hm : Match env S m') {r : RegMm}
    (h : S.vreg r = some (xL r)) {q : Nat} (hq : q < 16) :
    vbyte (m'.zmms.get512 r) q = vbyte (env.zmms r) q := by
  rw [vbyte_of_vecOk (hm.vregs r _ h) (by omega), byteV_xL r hq]

end

public section

variable [Host] {k : Nat} {z : HCtx}

/-! ## The scan of a group's matching bytes -/

/-- **A group's matching bytes** (`iB`), the group at `pos` (XMM1), its stride `stride`: from the
mask `R` (R8) of `BitInv`, the machine reaches a leaf holding the key at `find?`'s byte, or else
`iF` when the group holds an `EMPTY` byte, else the next group (`iG`). -/
theorem bit_loop (hpl : Placed code k) (H : HFrame z) (hw0 : GWords z z.m0.dmem)
    {I : MachineData → Prop}
    (hIon : ∀ {m : MachineData}, I m → m.dmem = z.m0.dmem ∧ rspOf m = z.R ∧ reg m .rax = z.ga)
    {jt : List (Nat × Nat)} {cG cB cK : List Nat} {iG iB iK iF : Nat} {cR : Reg64} {kS : Sym}
    {fs : List Leaf} {G0 G1 G2 B0 K2 K3 K4 : SState}
    (W : CacheWalks jt cG cB cK iG iB iK iF cR kS fs G0 G1 G2 B0 K2 K3 K4)
    (kB0 : Keeps z I B0) (kK2 : Keeps z I K2) (kK3 : Keeps z I K3) (kK4 : Keeps z I K4)
    {y : UInt64} (hkS : ∀ m ex ret, I m → kS.eval (genv z m ex ret) = y.toBitVec)
    {pos stride : Nat} (hpos : pos ≤ z.h.cx.t.mask) {R : MachineState → Prop}
    (hit : ∀ j, (List.range 16).find? (z.h.cx.t.hit foldHash64 y pos) = some j →
      ∀ lf ∈ fs, ∀ (m : MachineData) (ex : List Region) (st' : MachineState), I m →
        (genv z m ex 0).WFRo → lf.Holds (genv z m ex 0) k st' →
        (genv z m ex 0).load 3 8 4 =
          BitVec.ofNat 64 (z.h.cx.t.val ((pos + j) &&& z.h.cx.t.mask)).toNat →
        Eventually (step1 Host.exe) R st')
    (endE : (List.range 16).find? (z.h.cx.t.hit foldHash64 y pos) = none →
      HasEmpty z.h.cx.t pos → ∀ st' : MachineState, st'.pc = Host.addrOf (k + iF) → I st'.data →
        Eventually (step1 Host.exe) R st')
    (nextG : (List.range 16).find? (z.h.cx.t.hit foldHash64 y pos) = none →
      ¬ HasEmpty z.h.cx.t pos → ∀ st' : MachineState, st'.pc = Host.addrOf (k + iG) →
        I st'.data →
        (reg st'.data .rcx).toNat &&& z.h.cx.t.mask = (pos + stride + 16) &&& z.h.cx.t.mask →
        (reg st'.data .rdi).toNat = (stride + 16) % 2 ^ 64 →
        reg st'.data .rsi = BitVec.ofNat 64 z.h.cx.t.mask → reg st'.data cR = z.h.cx.ctrl →
        (∀ q < 16, vbyte (st'.data.zmms.get512 .mm0) q = (h2 (foldHash64 y)).toNat) →
        Eventually (step1 Host.exe) R st') :
    ∀ n Rb j0 (st : MachineState), 16 - j0 < n → st.pc = Host.addrOf (k + iB) → I st.data →
      reg st.data .rcx = BitVec.ofNat 64 pos → (reg st.data .rdi).toNat = stride % 2 ^ 64 →
      reg st.data .rsi = BitVec.ofNat 64 z.h.cx.t.mask → reg st.data cR = z.h.cx.ctrl →
      reg st.data .r8 = BitVec.ofNat 64 Rb → Rb ≠ 0 → Rb < 2 ^ 16 →
      BitInv foldHash64 z.h.cx.t y pos Rb j0 →
      (∀ q < 16, vbyte (st.data.zmms.get512 .mm0) q = (h2 (foldHash64 y)).toNat) →
      (∀ q < 16, vbyte (st.data.zmms.get512 .mm1) q = (z.h.cx.t.ctrl (pos + q)).toNat) →
      Eventually (step1 Host.exe) R st
  | 0, _, _, _, h, _, _, _, _, _, _, _, _, _, _, _, _ => absurd h (Nat.not_lt_zero _)
  | n + 1, Rb, j0, st, hn, hpc, P, hcx, hdi, hsi, hcR, hr8, hR0, hRlt, hinv, hx0, hx1 => by
    obtain ⟨hd, hr, hax⟩ := hIon P
    obtain ⟨mp, hrep, -⟩ := cache_rep H
    have hmlt := cmask_lt H
    -- The lowest matching byte `b`, its bucket `Ib`, a full one.
    obtain ⟨hbit, hlow, hb16⟩ := ctz_spec hRlt hR0
    set b := (BitVec.ofNat 32 Rb).ctz.toNat with hb
    obtain ⟨hj0b, -, hcb⟩ := hinv.lowest_ge hbit
    set Ib := (pos + b) &&& z.h.cx.t.mask with hIb
    have hIm : Ib ≤ z.h.cx.t.mask := Nat.and_le_right
    have hlt : (z.h.cx.t.ctrl (pos + b)).toNat < 0x80 := by
      rw [hcb]; exact HashTable.RawTable.h2_lt (foldHash64_lt y)
    have hfull : z.h.cx.t.Full Ib := by
      unfold HashTable.RawTable.Full
      rw [← hrep.shape.ctrl_full hpos hb16 hlt]
      exact hlt
    -- The bucket's end.
    obtain ⟨hwfB, hmB⟩ := genv_none H hd hr (by rw [hd]; exact hw0) hax 0
    obtain ⟨b9, bcx, bsi, bdi, b8, bcR, bx0, bx1⟩ := W.b0
    refine walk_then hpl W.wB hwfB ⟨trivial, trivial⟩ hpc hmB
      ⟨fun st1 ⟨hm1, _, hpc1⟩ ↦ ?_, trivial⟩
    have P1 := kB0 P hwfB hm1
    obtain ⟨hd1, hr1, hax1⟩ := hIon P1
    have h9 : reg st1.data .r9 = z.h.cx.ctrl - BitVec.ofNat 64 (16 * Ib) :=
      (hm1.regs _ _ b9).trans (eval_bucketEnd hcR hcx hr8 hsi hmlt)
    have cx1 : reg st1.data .rcx = BitVec.ofNat 64 pos := (hm1.regs _ _ bcx).trans hcx
    have di1 : reg st1.data .rdi = reg st.data .rdi := hm1.regs _ _ bdi
    have si1 : reg st1.data .rsi = BitVec.ofNat 64 z.h.cx.t.mask := (hm1.regs _ _ bsi).trans hsi
    have r81 : reg st1.data .r8 = BitVec.ofNat 64 Rb := (hm1.regs _ _ b8).trans hr8
    have cR1 : reg st1.data cR = z.h.cx.ctrl := (hm1.regs _ _ bcR).trans hcR
    have x01 : ∀ q < 16, vbyte (st1.data.zmms.get512 .mm0) q = (h2 (foldHash64 y)).toNat :=
      fun q hq ↦ (vbyte_keep hm1 bx0 hq).trans (hx0 q hq)
    have x11 : ∀ q < 16, vbyte (st1.data.zmms.get512 .mm1) q = (z.h.cx.t.ctrl (pos + q)).toNat :=
      fun q hq ↦ (vbyte_keep hm1 bx1 hq).trans (hx1 q hq)
    -- The bucket's key against the key.
    obtain ⟨hwfK, hmK, hkey, hval⟩ := genv_bkt H hd1 hr1 (by rw [hd1]; exact hw0) hIm hfull h9
      hax1 0
    set envK := genv z st1.data [(HashTable.bucketAt z.h.cx.ctrl 16 Ib, 16)] 0 with henvK
    have hkC : (keyC kS).eval envK = decide (z.h.cx.t.key Ib = y) :=
      eval_keyC (hkS _ _ _ P1) hkey
    have hzB : (zBOf .r8).eval envK = !decide (Rb &&& (Rb - 1) = 0) :=
      eval_zBOf (env := envK) r81 (by omega) hRlt
    have hgK : ∀ j < 16, byteV envK (xL .mm1) j = (z.h.cx.t.ctrl (pos + j)).toNat :=
      fun j hj ↦ (byteV_xL .mm1 hj).trans (x11 j hj)
    have hE1 : (emptyMask1.eval envK).toNat = 0 ↔ ¬ HasEmpty z.h.cx.t pos := empty_zero hgK
    have hz1 : (zeroOf emptyMask1).eval envK = decide ((emptyMask1.eval envK).toNat = 0) :=
      eval_zeroOf emptyMask1_lt
    refine walk_cases hpl W.wK hwfK (fun lf hlf ↦ ?_) hpc1 hmK fun lf hlf st2 hH ↦ ?_
    · rcases List.mem_append.mp hlf with hlf | hlf
      · obtain ⟨-, i, hi⟩ := W.hits lf hlf
        rw [hi]; trivial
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
      exact bit_loop hpl H hw0 hIon W kB0 kK2 kK3 kK4 hkS hpos hit endE nextG n (Rb &&& (Rb - 1))
        (b + 1) st2 (by omega) hpc2 (kK2 P1 hwfK hm2) ((hm2.regs _ _ kcx).trans cx1)
        (by rw [show reg st2.data .rdi = reg st1.data .rdi from hm2.regs _ _ kdi, di1]; exact hdi) ((hm2.regs _ _ ksi).trans si1)
        ((hm2.regs _ _ kcR).trans cR1)
        ((hm2.regs _ _ k8).trans (eval_clrLowOf (env := envK) r81 (by omega) hRlt)) hb'
        (Nat.lt_of_le_of_lt Nat.and_le_left hRlt) (bitInv_next hinv hbit hlow hk')
        (fun q hq ↦ (vbyte_keep hm2 kx0 hq).trans (x01 q hq))
        (fun q hq ↦ (vbyte_keep hm2 kx1 hq).trans (x11 q hq))
    · -- No byte left, an `EMPTY` byte: the miss.
      have he : ((zeroOf emptyMask1).not).eval envK = true := hc.1
      have hb' : (zBOf .r8).eval envK = false := hc.2.1
      have hk' : (keyC kS).eval envK = false := hc.2.2.1
      rw [hzB, Bool.not_eq_false', decide_eq_true_eq] at hb'
      rw [hkC, decide_eq_false_iff_not] at hk'
      have hinv' := bitInv_next hinv hbit hlow hk'
      rw [hb'] at hinv'
      simp only [SBool.eval, Bool.not_eq_true', hz1, decide_eq_false_iff_not] at he
      have hhe : HasEmpty z.h.cx.t pos := Classical.byContradiction fun h ↦ he (hE1.mpr h)
      exact endE (bitInv_none hinv') hhe st2 hpc2 (kK3 P1 hwfK hm2)
    · -- No byte left, no `EMPTY` byte: the next group.
      have he : ((zeroOf emptyMask1).not).eval envK = false := hc.1
      have hb' : (zBOf .r8).eval envK = false := hc.2.1
      have hk' : (keyC kS).eval envK = false := hc.2.2.1
      rw [hzB, Bool.not_eq_false', decide_eq_true_eq] at hb'
      rw [hkC, decide_eq_false_iff_not] at hk'
      have hinv' := bitInv_next hinv hbit hlow hk'
      rw [hb'] at hinv'
      simp only [SBool.eval, Bool.not_eq_false', hz1, decide_eq_true_eq] at he
      have hdi' : (reg st1.data .rdi).toNat = stride % 2 ^ 64 := by rw [di1]; exact hdi
      refine nextG (bitInv_none hinv') (hE1.mp he) st2 hpc2 (kK4 P1 hwfK hm2) ?_ ?_
        ((hm2.regs _ _ n4si).trans si1) ((hm2.regs _ _ n4cR).trans cR1)
        (fun q hq ↦ (vbyte_keep hm2 n4x0 hq).trans (x01 q hq))
      · rw [show reg st2.data .rcx = _ from hm2.regs _ _ n4cx]
        simp only [nextK, Sym.eval, BinOp.apply, low_W64, ext_W64]
        change (BitVec.ofNat 64 16 + (reg st1.data .rdi + reg st1.data .rcx)).toNat &&& _ = _
        rw [cx1, BitVec.toNat_add, BitVec.toNat_add, hdi', BitVec.toNat_ofNat, BitVec.toNat_ofNat,
          ← and_mask_mod (x := pos + stride + 16) hmlt]
        congr 1
        omega
      · rw [show reg st2.data .rdi = _ from hm2.regs _ _ n4di]
        simp only [nextD, Sym.eval, BinOp.apply, low_W64, ext_W64]
        change (BitVec.ofNat 64 16 + reg st1.data .rdi).toNat = _
        rw [BitVec.toNat_add, hdi', BitVec.toNat_ofNat]
        omega

/-! ## The groups -/

/-- **A group** (`iG`) at `pos`, stride `stride`, the probe's `find` its probe from there: the
machine reaches a leaf holding the key at `find`'s bucket, `iF` when `find` misses, or (`next`)
the next group, `find` its probe from there. -/
theorem group_step (hpl : Placed code k) (H : HFrame z) (hw0 : GWords z z.m0.dmem)
    {I : MachineData → Prop}
    (hIon : ∀ {m : MachineData}, I m → m.dmem = z.m0.dmem ∧ rspOf m = z.R ∧ reg m .rax = z.ga)
    {jt : List (Nat × Nat)} {cG cB cK : List Nat} {iG iB iK iF : Nat} {cR : Reg64} {kS : Sym}
    {fs : List Leaf} {G0 G1 G2 B0 K2 K3 K4 : SState}
    (W : CacheWalks jt cG cB cK iG iB iK iF cR kS fs G0 G1 G2 B0 K2 K3 K4)
    (kG0 : Keeps z I G0) (kG1 : Keeps z I G1) (kG2 : Keeps z I G2) (kB0 : Keeps z I B0)
    (kK2 : Keeps z I K2) (kK3 : Keeps z I K3) (kK4 : Keeps z I K4)
    {y : UInt64} (hkS : ∀ m ex ret, I m → kS.eval (genv z m ex ret) = y.toBitVec)
    {R : MachineState → Prop}
    (hitK : ∀ i, z.h.cx.t.find foldHash64 y = some i → ∀ lf ∈ fs, ∀ (m : MachineData)
      (ex : List Region) (st' : MachineState), I m → (genv z m ex 0).WFRo →
      lf.Holds (genv z m ex 0) k st' →
      (genv z m ex 0).load 3 8 4 = BitVec.ofNat 64 (z.h.cx.t.val i).toNat →
      Eventually (step1 Host.exe) R st')
    (missK : z.h.cx.t.find foldHash64 y = none → ∀ st' : MachineState,
      st'.pc = Host.addrOf (k + iF) → I st'.data → Eventually (step1 Host.exe) R st')
    {F pos stride : Nat} (hF : z.h.cx.t.find foldHash64 y = z.h.cx.t.probe foldHash64 y (F + 1) pos stride)
    (next : ¬ HasEmpty z.h.cx.t pos →
      z.h.cx.t.find foldHash64 y =
        z.h.cx.t.probe foldHash64 y F ((pos + stride + 16) &&& z.h.cx.t.mask) (stride + 16) →
      ∀ st' : MachineState, st'.pc = Host.addrOf (k + iG) → I st'.data →
        (reg st'.data .rcx).toNat &&& z.h.cx.t.mask = (pos + stride + 16) &&& z.h.cx.t.mask →
        (reg st'.data .rdi).toNat = (stride + 16) % 2 ^ 64 →
        reg st'.data .rsi = BitVec.ofNat 64 z.h.cx.t.mask → reg st'.data cR = z.h.cx.ctrl →
        (∀ q < 16, vbyte (st'.data.zmms.get512 .mm0) q = (h2 (foldHash64 y)).toNat) →
        Eventually (step1 Host.exe) R st')
    {st : MachineState} (hpc : st.pc = Host.addrOf (k + iG)) (P : I st.data)
    (hcx : (reg st.data .rcx).toNat &&& z.h.cx.t.mask = pos)
    (hdi : (reg st.data .rdi).toNat = stride % 2 ^ 64)
    (hsi : reg st.data .rsi = BitVec.ofNat 64 z.h.cx.t.mask) (hcR : reg st.data cR = z.h.cx.ctrl)
    (hx0 : ∀ q < 16, vbyte (st.data.zmms.get512 .mm0) q = (h2 (foldHash64 y)).toNat) :
    Eventually (step1 Host.exe) R st := by
  obtain ⟨hd, hr, hax⟩ := hIon P
  have hmlt := cmask_lt H
  have hposm : pos ≤ z.h.cx.t.mask := hcx ▸ Nat.and_le_right
  have hand : reg st.data .rcx &&& reg st.data .rsi = BitVec.ofNat 64 pos := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, hsi, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hmlt, hcx,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hposm hmlt)]
  obtain ⟨hwf, hm, hbytes⟩ := genv_grp H hd hr (by rw [hd]; exact hw0) hposm hcR hand hax 0
  set env := genv z st.data [(z.h.cx.ctrl + BitVec.ofNat 64 pos, 16)] 0 with henv
  have hx : ∀ q < 16, vbyte (env.zmms .mm0) q = (h2 (foldHash64 y)).toNat := hx0
  set Rb := (grpMask.eval env).toNat with hRb
  have hinv : BitInv foldHash64 z.h.cx.t y pos Rb 0 := bitInv_start (grp_bits hbytes hx)
  have hE : (emptyMask.eval env).toNat = 0 ↔ ¬ HasEmpty z.h.cx.t pos := empty_zero hbytes
  have hz : (zeroOf emptyMask).eval env = decide ((emptyMask.eval env).toNat = 0) :=
    eval_zeroOf emptyMask_lt
  have hzX : zX.eval env = decide (Rb = 0) := eval_zX
  obtain ⟨g1cx, g1di, g1si, g1cR, g1x0⟩ := W.g1
  obtain ⟨g2cx, g28, g2si, g2di, g2cR, g2x0, g2x1⟩ := W.g2
  refine walk_then hpl W.wG hwf ⟨trivial, trivial, trivial, trivial⟩ hpc hm
    ⟨fun st1 ⟨hm1, hc, hpc1⟩ ↦ ?_, fun st1 ⟨hm1, hc, hpc1⟩ ↦ ?_,
      fun st1 ⟨hm1, hc, hpc1⟩ ↦ ?_, trivial⟩
  · -- No matching byte, an `EMPTY` byte: the miss.
    have he : ((zeroOf emptyMask).not).eval env = true := hc.1
    have h0 : zX.eval env = true := hc.2.1
    simp only [SBool.eval, Bool.not_eq_true', hz, decide_eq_false_iff_not] at he
    rw [hzX, decide_eq_true_eq] at h0
    rw [h0] at hinv
    have hhe : HasEmpty z.h.cx.t pos := Classical.byContradiction fun h ↦ he (hE.mpr h)
    have hfn : z.h.cx.t.find foldHash64 y = none := by
      rw [hF]; exact probe_miss (bitInv_none hinv) hhe
    exact missK hfn st1 hpc1 (kG0 P hwf hm1)
  · -- No matching byte, no `EMPTY` byte: the next group.
    have he : ((zeroOf emptyMask).not).eval env = false := hc.1
    have h0 : zX.eval env = true := hc.2.1
    simp only [SBool.eval, Bool.not_eq_false', hz, decide_eq_true_eq] at he
    rw [hzX, decide_eq_true_eq] at h0
    rw [h0] at hinv
    have hne := hE.mp he
    refine next hne (by rw [hF]; exact probe_step (bitInv_none hinv) hne) st1 hpc1
      (kG1 P hwf hm1) ?_ ?_ ((hm1.regs _ _ g1si).trans hsi) ((hm1.regs _ _ g1cR).trans hcR)
      (fun q hq ↦ (vbyte_keep hm1 g1x0 hq).trans (hx q hq))
    · rw [show reg st1.data .rcx = _ from hm1.regs _ _ g1cx]
      simp only [nextC, Sym.eval, BinOp.apply, low_W64, ext_W64]
      change (BitVec.ofNat 64 16 + (reg st.data .rdi + (reg st.data .rcx &&& reg st.data .rsi))).toNat
        &&& _ = _
      rw [hand, BitVec.toNat_add, BitVec.toNat_add, hdi, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        ← and_mask_mod (x := pos + stride + 16) hmlt]
      congr 1
      omega
    · rw [show reg st1.data .rdi = _ from hm1.regs _ _ g1di]
      simp only [nextD, Sym.eval, BinOp.apply, low_W64, ext_W64]
      change (BitVec.ofNat 64 16 + reg st.data .rdi).toNat = _
      rw [BitVec.toNat_add, hdi, BitVec.toNat_ofNat]
      omega
  · -- Matching bytes: the scan.
    have h0 : zX.eval env = false := hc.1
    rw [hzX, decide_eq_false_iff_not] at h0
    have hgx : ∀ q < 16, vbyte (st1.data.zmms.get512 .mm1) q = (z.h.cx.t.ctrl (pos + q)).toNat :=
      fun q hq ↦ (vbyte_of_vecOk (hm1.vregs _ _ g2x1) (by omega)).trans (hbytes q hq)
    exact bit_loop hpl H hw0 hIon W kB0 kK2 kK3 kK4 hkS hposm
      (fun j hf ↦ hitK _ (by rw [hF]; exact probe_hit hf))
      (fun hf he ↦ missK (by rw [hF]; exact probe_miss hf he))
      (fun hf hne ↦ next hne (by rw [hF]; exact probe_step hf hne))
      17 Rb 0 st1 (by omega) hpc1 (kG2 P hwf hm1)
      ((hm1.regs _ _ g2cx).trans (by
        simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]
        exact hand))
      (by rw [show reg st1.data .rdi = _ from hm1.regs _ _ g2di]; exact hdi) ((hm1.regs _ _ g2si).trans hsi)
      ((hm1.regs _ _ g2cR).trans hcR) ((hm1.regs _ _ g28).trans (toNat_ofNat_toNat _).symm) h0
      (ProverX64V3Clmul.Execute.WalkMem.Spread.grpMask_lt) hinv
      (fun q hq ↦ (vbyte_keep hm1 g2x0 hq).trans (hx q hq)) hgx

/-- **The groups**, up to one holding an `EMPTY` byte `n` on (`stepPos`), `find` the probe from
the group at `pos`. -/
theorem group_loop (hpl : Placed code k) (H : HFrame z) (hw0 : GWords z z.m0.dmem)
    {I : MachineData → Prop}
    (hIon : ∀ {m : MachineData}, I m → m.dmem = z.m0.dmem ∧ rspOf m = z.R ∧ reg m .rax = z.ga)
    {jt : List (Nat × Nat)} {cG cB cK : List Nat} {iG iB iK iF : Nat} {cR : Reg64} {kS : Sym}
    {fs : List Leaf} {G0 G1 G2 B0 K2 K3 K4 : SState}
    (W : CacheWalks jt cG cB cK iG iB iK iF cR kS fs G0 G1 G2 B0 K2 K3 K4)
    (kG0 : Keeps z I G0) (kG1 : Keeps z I G1) (kG2 : Keeps z I G2) (kB0 : Keeps z I B0)
    (kK2 : Keeps z I K2) (kK3 : Keeps z I K3) (kK4 : Keeps z I K4)
    {y : UInt64} (hkS : ∀ m ex ret, I m → kS.eval (genv z m ex ret) = y.toBitVec)
    {R : MachineState → Prop}
    (hitK : ∀ i, z.h.cx.t.find foldHash64 y = some i → ∀ lf ∈ fs, ∀ (m : MachineData)
      (ex : List Region) (st' : MachineState), I m → (genv z m ex 0).WFRo →
      lf.Holds (genv z m ex 0) k st' →
      (genv z m ex 0).load 3 8 4 = BitVec.ofNat 64 (z.h.cx.t.val i).toNat →
      Eventually (step1 Host.exe) R st')
    (missK : z.h.cx.t.find foldHash64 y = none → ∀ st' : MachineState,
      st'.pc = Host.addrOf (k + iF) → I st'.data → Eventually (step1 Host.exe) R st') :
    ∀ n F pos stride (st : MachineState),
      z.h.cx.t.find foldHash64 y = z.h.cx.t.probe foldHash64 y F pos stride → n < F →
      HasEmpty z.h.cx.t (stepPos z.h.cx.t.mask n pos stride) →
      st.pc = Host.addrOf (k + iG) → I st.data →
      (reg st.data .rcx).toNat &&& z.h.cx.t.mask = pos →
      (reg st.data .rdi).toNat = stride % 2 ^ 64 →
      reg st.data .rsi = BitVec.ofNat 64 z.h.cx.t.mask → reg st.data cR = z.h.cx.ctrl →
      (∀ q < 16, vbyte (st.data.zmms.get512 .mm0) q = (h2 (foldHash64 y)).toNat) →
      Eventually (step1 Host.exe) R st := by
  intro n
  induction n with
  | zero =>
    intro F pos stride st hF hn hE hpc P hcx hdi hsi hcR hx0
    obtain ⟨F', rfl⟩ : ∃ F', F = F' + 1 := ⟨F - 1, by omega⟩
    exact group_step hpl H hw0 hIon W kG0 kG1 kG2 kB0 kK2 kK3 kK4 hkS hitK missK hF
      (fun hne ↦ absurd hE hne) hpc P hcx hdi hsi hcR hx0
  | succ n ih =>
    intro F pos stride st hF hn hE hpc P hcx hdi hsi hcR hx0
    obtain ⟨F', rfl⟩ : ∃ F', F = F' + 1 := ⟨F - 1, by omega⟩
    exact group_step hpl H hw0 hIon W kG0 kG1 kG2 kB0 kK2 kK3 kK4 hkS hitK missK hF
      (fun _ hF' st' ↦ ih F' _ _ st' hF' (by omega) hE) hpc P hcx hdi hsi hcR hx0

/-- **The probe of the segment's cache** for the key `x`, from its first group (`iG`, RCX the
key's hash, RDI zero, RSI the mask, `cR` the control bytes, XMM0 the key's `h2`) under the
invariant `I`: the machine reaches the copy's `GPow::find` (`iF`) with no exponent for `x` in the
cache, or a leaf of `fs`, from a machine `m` of `I` in the bucket's environment, the bucket's
exponent `e` (its `8`, a `u32`) the cache's for `x`. -/
theorem cache_probe (hpl : Placed code k) (H : HFrame z) (hw0 : GWords z z.m0.dmem)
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
      z.s.seg.cache x = none → Eventually (step1 Host.exe) R st')
    (found : ∀ lf ∈ fs, ∀ (m : MachineData) (ex : List Region) (st' : MachineState) (e : Nat),
      I m → (genv z m ex 0).WFRo → lf.Holds (genv z m ex 0) k st' →
      (genv z m ex 0).load 3 8 4 = BitVec.ofNat 64 e → e < 2 ^ 32 →
      z.s.seg.cache x = some e → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  obtain ⟨mp, hrep, -⟩ := cache_rep H
  obtain ⟨n, hn, hE⟩ := hasEmpty_of_rep hrep (foldHash64 x.lane)
  refine group_loop hpl H hw0 hIon W kG0 kG1 kG2 kB0 kK2 kK3 kK4 hkS
    (fun i hf lf hlf m ex st' Pm hwf hH hv ↦ found lf hlf m ex st' _ Pm hwf hH hv
      (UInt32.toNat_lt _) (cache_find_some (cache_at H) hf).2.2.2)
    (fun hf st' hpc' P' ↦ miss st' hpc' P' (cache_find_none (cache_at H) hf))
    n (z.h.cx.t.mask + 1) _ 0 st rfl hn hE hpc P
    (by rw [hcx, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (foldHash64_lt _)])
    (by rw [hdi]; rfl) hsi hcR hx0

end

#guard_axioms cache_probe

end ProverX64V3Clmul.Execute.SegWalk.GLog
