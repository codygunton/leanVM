module

public import ProverX64V3Clmul.Execute.SegRun.Top.LaunchFence
public import ProverX64V3Clmul.Execute.SegRun.Top.Serial.Kit
public import ProverX64V3Clmul.Execute.SegRun.Top.Serial.W1
public import ProverX64V3Clmul.Execute.SegRun.Top.Serial.WalksM
import all ProverX64V3Clmul.Execute.SegRun.Top.Serial.WalksM
public import ProverX64V3Clmul.Execute.SegRun.Top.AgreeObjs
public import ProverX64V3Clmul.Execute.SegRun.Top.Ghosts
public import ProverX64V3Clmul.Execute.LoopEnv
public import ProverX64V3Clmul.Trace.Append.Resize

/-!
# `segments::run`'s serial part (x86-64): from a mark to the second walk's return

`mark_mem`: what memory holds of a marked pc: the plan's `at` entry, the pc's list with its mark,
and the mark's stream (`MkMem`), each in a window that is data memory the templates do not write
(`Win`). `mark_next`: from `Marked` the code reads them, puts `Stop::At(pc, mark, 1)` in the frame
and calls `walk::<Mem>`, which returns at `w2`; its three panics are not reached.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Serial

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier (Region InRegions VecHdr VecHdrAt)
open ProverAsm.Model.Execute (WalkState walkEmits interpMark Stream)
open ProverAsm.Model.Hints (GPow)
open ProverX64V3Clmul.Execute.SegRun.Top.Leave (EntryPre)
open ProverX64V3Clmul.Hints (GPowHdr DlogTableAt inRange_off0)
open ProverX64V3Clmul.Execute.WalkMem
open ProverX64V3Clmul.Execute.ExecOnce
open ProverX64V3Clmul.Execute.SegmentsRun (code)
open ProverAsm.Commit.X64 (InRange.exists not_inRange_of_apart')

@[expose] public section

/-- **What memory holds of the marked pc of `y`**: its `at` entry `atv` at `aA`, its list at `aL`
with the mark `mk`, the streams' `Vec` (`sp`, `sn`), and the mark's stream at `aS`, its entries'
slice `e`. -/
structure MkMem [Host] (c : Ctx) (y : WalkState GPow) (d : DataMem) (mk atv : Nat)
    (aA aL sp aS : BitVec 64) (sn : Nat) (e : BitVec 64 × Nat) (s : Stream) : Prop where
  mark : interpMark c.plan y.2.1.pc = some mk
  stream : y.2.1.streams[mk]? = some s
  next : s.next = 0
  at_ : aA = BitVec.ofNat 64 (wordOf c.m0.dmem (c.pl + 8#64) 8) + BitVec.ofNat 64 (4 * y.2.1.pc)
  atW : WordAt d aA 4 atv
  atPos : 0 < atv
  atLe : atv ≤ wordOf c.m0.dmem (c.pl + 40#64) 8
  list : aL = BitVec.ofNat 64 (wordOf c.m0.dmem (c.pl + 32#64) 8) + BitVec.ofNat 64 (32 * (atv - 1))
  markW : WordAt d (aL + 24#64) 4 mk
  markLt : mk < 2 ^ 32 - 1
  ptrW : WordAt d (c.ra + 8#64) 8 sp.toNat
  lenW : WordAt d (c.ra + 16#64) 8 sn
  markIn : mk < sn
  slot : aS = sp + BitVec.ofNat 64 (40 * mk)
  entries : StreamAt d aS e s
  winA : Win c d aA 4
  winL : Win c d aL 28
  winS : Win c d aS 40

/-- `mkA`'s own ghosts: the `Run`'s words, the windows' bases, the streams' `Vec`. -/
def mkOwn [Host] (c : Ctx) (d : DataMem) (aA aL sp aS : BitVec 64) (sn : Nat) :
    Nat → BitVec 64
  | 47 => BitVec.ofNat 64 (wordOf d (c.ra + 272#64) 8)
  | 48 => aA
  | 50 => aL
  | 52 => sp
  | 53 => BitVec.ofNat 64 sn
  | 54 => aS
  | 58 => BitVec.ofNat 64 (wordOf d (c.ra + 280#64) 8)
  | _ => 0

/-- **The ghosts of the first iteration**: the pc and `fp` of the mark's state `y` (47), its
`next_free` (58), the mark (51), the stream's entries' slice `e` (55, 56). -/
structure MkG (y : WalkState GPow) (mk : Nat) (e : BitVec 64 × Nat) (g : Nat → BitVec 64) :
    Prop where
  pc : (g 47).toNat % 2 ^ 32 = y.2.1.pc
  fp : (g 47).toNat / 2 ^ 32 = y.2.1.fp
  nextFree : (g 58).toNat % 2 ^ 32 = y.2.1.nextFree
  mark : g 51 = BitVec.ofNat 64 mk
  markLt : mk < 2 ^ 32
  ents : g 55 = e.1
  len : g 56 = BitVec.ofNat 64 e.2

/-- **After the second walk** (directive 98): from the mark's state `y`, at `at[pc]`'s mark `mk`
whose stream is `t`, to `Stop::At(pc, mk, 1)`. -/
def SecondRet [Host] [LanesPin] (c : Ctx) (it : BitVec 64) (y : WalkState GPow)
    (es : List ProverAsm.Model.Trace.Emit) (σ : RtState) (bl : List Region)
    (tb : Option GPowHdr) (st : MachineState) : Prop :=
  ∃ (mk : Nat) (e : BitVec 64 × Nat) (t : Stream) (g : Nat → BitVec 64) (d : DataMem),
    interpMark c.plan y.2.1.pc = some mk ∧ y.2.1.streams[mk]? = some t ∧ t.next = 0 ∧
      t.entries.isSome = (e.1 != 0) ∧ (∀ a, t.entries = some a → a.size = e.2) ∧ MkG y mk e g ∧
      At2 c.k c.m0 frameSize (Out c) NoH w2
        (AfterWalk c it y es (.at y.2.1.pc mk 1) σ bl [] tb limB d) g st c.rel

end

public section

variable [Host] {c : Ctx} {it : BitVec 64} {g : Nat → BitVec 64} {σ : RtState}
  {bl lv : List Region} {tb : Option GPowHdr} {st : MachineState} {s y : WalkState GPow}
  {es es' : List ProverAsm.Model.Trace.Emit} {d : DataMem}

/-- Shared reads in a window. -/
theorem win_reads (hso : Sofar c σ lv tb d)
    (h : SegRunPre c.K c.E c.rt c.S σ c.plan c.prog c.threads y es bl tb (c.virt d))
    {b : BitVec 64} {n : Nat} (hn : NoWrap b n)
    (h0 : 0 < n) (hr : ∀ j < n, c.K.reads (b + BitVec.ofNat 64 j)) : Win c d b n :=
  ⟨fun j hj ↦ (reads_static h (hr j hj)).1.2, hn, h0, fun j hj ↦ by
    obtain ⟨-, h3, h4, -⟩ := reads_static h (hr j hj)
    rintro ⟨w, hw, hin⟩
    rcases List.mem_cons.mp hw with rfl | hw
    · exact h3 (hso.frame_stack hin)
    · exact h4 ⟨w, List.mem_append_left _ hw, hin⟩⟩

/-- A part of a live block in a window. -/
theorem win_live (hL : Layout c) (hso : Sofar c σ lv tb d) {x : Region} (hx : x ∈ σ.live)
    {b : BitVec 64} {n : Nat} (hn : NoWrap b n)
    (h0 : 0 < n) (hr : ∀ j < n, InRange x.1 x.2 (b + BitVec.ofNat 64 j)) : Win c d b n :=
  ⟨fun j hj ↦ (hso.live_safe hx (hr j hj)).1.2, hn, h0, fun j hj ↦ by
    have hs := hso.live_safe hx (hr j hj)
    rintro ⟨w, hw, hin⟩
    rcases List.mem_cons.mp hw with rfl | hw
    · exact hs.2 (hso.frame_stack hin)
    · exact not_inRange_of_apart' (hso.objsLive w hw x hx) (hL.objs_noWrap w hw)
        (hso.apart.2.2 x hx).2.1 hin (hr j hj)⟩

/-- A plan header's word is the entry's. -/
theorem hdr_word (hso : Sofar c σ lv tb d)
    (h : SegRunPre c.K c.E c.rt c.S σ c.plan c.prog c.threads y es bl tb (c.virt d)) {o v : Nat}
    (hw : WordAt d (c.pl + BitVec.ofNat 64 (8 + o)) 8 v) (ho : o + 8 ≤ 72) :
    wordOf c.m0.dmem (c.pl + BitVec.ofNat 64 (8 + o)) 8 = v := by
  obtain ⟨ph, hs, -⟩ := h.shared
  refine (WordAt.of_agree hw fun i hi ↦ ?_).2
  have hr := (c.K.shared_hdr _ _ _ _ _ hs).2 (o + i) (by omega)
  have e : c.pl + 8#64 + BitVec.ofNat 64 (o + i) =
      c.pl + BitVec.ofNat 64 (8 + o) + BitVec.ofNat 64 i := by
    rw [BitVec.ofNat_add, BitVec.ofNat_add]
    simp only [BitVec.add_assoc]
  exact ((hso.image _ (.inr (.inl (e ▸ hr)))).2.2).symm

/-- **What memory holds of the marked pc.** -/
theorem mark_mem (hL : Layout c) (hM : Marked c it s y es' bl σ tb st) :
    ∃ mk atv aA aL sp aS sn e t, MkMem c y st.data.dmem mk atv aA aL sp aS sn e t := by
  have h := hM.pre
  have hso := hM.base.sofar
  obtain ⟨ph, hs, -⟩ := h.shared
  have hP := c.K.shared_plan _ _ _ _ _ hs
  -- the mark
  obtain ⟨-, mk, hmk, hcur⟩ := first_mark hM.walk rfl
  have hmk' : interpMark c.plan y.2.1.pc = some mk := hmk
  obtain ⟨l, hl, hlm⟩ := Option.bind_eq_some_iff.mp hmk'
  obtain ⟨hatw, hent⟩ := hP.atEntry _ hM.pcLt
  rw [hl] at hent
  obtain ⟨hpos, hle, hLst⟩ := hent
  have hmw := hLst.mark
  rw [hlm] at hmw
  -- the header's words
  have w8 := hdr_word hso h (o := 0) hP.atPtr (by decide)
  have w32 := hdr_word hso h (o := 24) hP.listsPtr (by decide)
  have w40 := hdr_word hso h (o := 32) hP.listsLen (by decide)
  -- the stream
  obtain ⟨_, hs', ent, _, _, _, _, _, hR, hrest⟩ := h.objs
  have hbl := hrest.2.2.2.2.2
  have hlt : mk < y.2.1.streams.size :=
    Nat.lt_of_lt_of_le ((h.planWF.streams _ l hl).2 mk hlm) h.streamsLen
  have hcur' : (y.2.1.streams[mk]?).map (·.next) = some 0 :=
    (ProverAsm.Model.Segments.interpCursors_getElem? y mk).symm.trans hcur
  rw [Array.getElem?_eq_getElem hlt] at hcur'
  have hn0 : y.2.1.streams[mk].next = 0 := Option.some.inj hcur'
  have hatL := c.K.shared_at _ _ _ _ _ hs _ hM.pcLt
  have hli := c.K.shared_lists _ _ _ _ _ hs (ph.atv y.2.1.pc - 1) (by omega)
  have hel : ∀ j < 40, InRegions (hs'.block 40)
      (hs'.ptr + BitVec.ofNat 64 (40 * mk) + BitVec.ofNat 64 j) := fun j hj ↦
    vec_elem_in hR.streams hlt hj
  obtain ⟨x, hx, -⟩ := hel 0 (by decide)
  have hxe : x = (hs'.ptr, 40 * hs'.cap.toNat) := by
    unfold VecHdr.block at hx
    split at hx
    · cases hx
    · exact List.mem_singleton.mp hx
  have hel' : ∀ j < 40, InRange x.1 x.2
      (hs'.ptr + BitVec.ofNat 64 (40 * mk) + BitVec.ofNat 64 j) := fun j hj ↦ by
    obtain ⟨x', hx', hin⟩ := hel j hj
    have : x' = (hs'.ptr, 40 * hs'.cap.toNat) := by
      unfold VecHdr.block at hx'
      split at hx'
      · cases hx'
      · exact List.mem_singleton.mp hx'
    rwa [this, ← hxe] at hin
  have hxl : x ∈ σ.live := hso.live_of_lv (by rw [hbl.1]; simp [hx])
  have hnw : NoWrap (hs'.ptr + BitVec.ofNat 64 (40 * mk)) 40 := by
    have hn := (hso.apart.2.2 x hxl).2.1
    have hcap := hR.streams.2.2.2
    rw [hxe] at hn
    unfold NoWrap at hn ⊢
    dsimp only at hn
    rw [toNat_add_ofNat _ _ (by omega)]
    omega
  refine ⟨mk, ph.atv y.2.1.pc, ph.atp + BitVec.ofNat 64 (4 * y.2.1.pc),
    ph.lists + BitVec.ofNat 64 (32 * (ph.atv y.2.1.pc - 1)), hs'.ptr,
    hs'.ptr + BitVec.ofNat 64 (40 * mk), y.2.1.streams.size, ent mk, y.2.1.streams[mk],
    { mark := hmk', stream := Array.getElem?_eq_getElem hlt, next := hn0, at_ := ?_, atW := hatw,
      atPos := hpos, atLe := le_of_le_of_eq hle w40.symm, list := ?_, markW := hmw,
      markLt := hLst.markLt mk hlm, ptrW := hR.streams.2.1, lenW := hR.streams.2.2.1,
      markIn := hlt, slot := rfl, entries := hR.stream mk hlt,
      winA := win_reads hso h hatL.1 (by decide) hatL.2, winL := win_reads hso h hli.1 (by decide) hli.2,
      winS := win_live hL hso hxl hnw (by decide) hel' }⟩
  · rw [show c.pl + 8#64 = c.pl + BitVec.ofNat 64 (8 + 0) from rfl, w8, BitVec.ofNat_toNat,
      BitVec.setWidth_eq]
  · rw [show c.pl + 32#64 = c.pl + BitVec.ofNat 64 (8 + 24) from rfl, w32, BitVec.ofNat_toNat,
      BitVec.setWidth_eq]

/-! ## The template at the mark -/

/-- **The regions of a template with windows**: each data memory, apart from what the templates
write. -/
theorem win_region {C : Cut2} {n0 : Nat} {ws : List (BitVec 64 × Nat)}
    (hR : C.regions g = baseRegions c ++ ws) (hro : ∀ r, r ∉ C.ro → r ∈ wIdx ∨ 13 + n0 ≤ r)
    (hlen : ws.length = n0)
    (hw : ∀ w ∈ ws, Win c d w.1 w.2) :
    ∀ r b n, 13 ≤ r → (C.regions g)[r]? = some (b, n) →
      Mapped d b n ∧ NoWrap b n ∧
      (∀ r2 b2 n2, r2 ≠ r → (C.regions g)[r2]? = some (b2, n2) → (r ∉ C.ro ∨ r2 ∉ C.ro) →
        Apart b n b2 n2) ∧
      ∀ j < n, Out c (b + BitVec.ofNat 64 j) ∨
        c.m0.dmem.get? (b + BitVec.ofNat 64 j) = none := fun r b n hr h ↦ by
  have hlt : ∀ {r2 : Nat} {x : BitVec 64 × Nat}, (C.regions g)[r2]? = some x → r2 < 13 + n0 :=
    fun {r2 x} hx ↦ by
      have := (List.getElem?_eq_some_iff.mp hx).1
      rw [hR, List.length_append, baseRegions_length, hlen] at this
      exact this
  have hmem : (b, n) ∈ ws := by
    rw [hR, List.getElem?_append_right (by rw [baseRegions_length]; exact hr)] at h
    exact List.mem_of_getElem? h
  have W := hw _ hmem
  refine ⟨W.map, W.noWrap, fun r2 b2 n2 _ h2 ho ↦ ?_, fun j hj ↦ .inl (W.out j hj)⟩
  have hr2 : r2 ∈ wIdx := by
    rcases ho with ho | ho
    · rcases hro r ho with hw' | hw'
      · exact absurd (wIdx_lt r hw') (by omega)
      · exact absurd (hlt h) (by omega)
    · exact (hro r2 ho).resolve_right (by have := hlt h2; omega)
  have h2' : (baseRegions c)[r2]? = some (b2, n2) := by
    rw [hR, List.getElem?_append_left (by rw [baseRegions_length]; exact wIdx_lt r2 hr2)] at h2
    exact h2
  have hpos2 : ∀ x ∈ baseRegions c, 0 < x.2 := by simp [baseRegions]
  refine apart_of_inRange W.pos (hpos2 _ (List.mem_of_getElem? h2')) fun p h3 h4 ↦ ?_
  obtain ⟨j, hj, rfl⟩ := InRange.exists h3
  obtain ⟨i, hi, e⟩ := InRange.exists h4
  exact not_out_of_wIdx hr2 h2' hi (e ▸ W.out j hj)

omit [Host] in
/-- A word in two halves. -/
theorem wordOf_halves (d : DataMem) (a : BitVec 64) :
    wordOf d a 8 = wordOf d a 4 + 2 ^ 32 * wordOf d (a + 4#64) 4 ∧ wordOf d a 4 < 2 ^ 32 := by
  have h : wordOf d a (4 + 4) = wordOf d a 4 + 256 ^ 4 * wordOf d (a + BitVec.ofNat 64 4) 4 := by
    unfold wordOf
    rw [List.range_add, List.map_append, List.sum_append, List.map_map, ← List.sum_map_mul_left]
    congr 2
    refine List.map_congr_left fun i _ ↦ ?_
    simp only [Function.comp, BitVec.ofNat_add, BitVec.add_assoc, pow_add]
    ring
  exact ⟨h, ProverX64V3Clmul.Trace.wordOf_lt' _ _ _⟩

/-- The low 32 bits, as a `movl` stores them. -/
theorem trunc32_eval {E : Env} {v : Sym} {x : Nat} (h : v.eval E = BitVec.ofNat 64 x)
    (hx : x < 2 ^ 32) : ((Sym.un .trunc .W32 v).eval E).toNat % 256 ^ 4 = x := by
  simp only [Sym.eval, UnOp.apply, h, toNat_ext, toNat_low, BitVec.toNat_ofNat, Width.bits]
  omega

/-- **`Stop::At(pc, mk, k)` written** in the stop's slot by a leaf that ends at the walk's call. -/
theorem stop_written {c : Ctx} {E : Env} {S : SState} {m : MachineData} (hm : Match E S m)
    {pc mk k : Nat}
    (hww : Ends.writesWords S.mem [(0, 1752, 4, .lit 2), (0, 1756, 4, lo32 47),
      (0, 1760, 4, .un .trunc .W32 (.var 51)), (0, 1768, 8, .lit k)] = true)
    (h0 : E.regions[0]? = some (c.R - 8#64, 2456)) (h47 : (E.vars 47).toNat % 2 ^ 32 = pc)
    (h51 : E.vars 51 = BitVec.ofNat 64 mk) (hmk : mk < 2 ^ 32) (hk : k < 2 ^ 64) :
    StopAtE m.dmem (Ctx.R c + 1744#64) (.at pc mk k) := by
  have e47 : (lo32 47).eval E = BitVec.ofNat 64 pc := lo32_eval h47
  have hpc32 : pc < 2 ^ 32 := by rw [← h47]; exact Nat.mod_lt _ (by decide)
  have add : ∀ a b : Nat, c.R + BitVec.ofNat 64 a + BitVec.ofNat 64 b =
      c.R + BitVec.ofNat 64 (a + b) := fun a b ↦ by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have w0 := Ends.Match.word_written hm hww (r := 0) (o := 1752) (n := 4) (v := .lit 2)
    (by simp) h0 (by decide)
  have w1 := Ends.Match.word_written hm hww (r := 0) (o := 1756) (n := 4) (v := lo32 47)
    (by simp) h0 (by decide)
  have w2 := Ends.Match.word_written hm hww (r := 0) (o := 1760) (n := 4)
    (v := .un .trunc .W32 (.var 51)) (by simp) h0 (by decide)
  have w3 := Ends.Match.word_written hm hww (r := 0) (o := 1768) (n := 8) (v := .lit k)
    (by simp) h0 (by decide)
  rw [Merge.frame_add c 1744] at w0
  rw [Merge.frame_add c 1748, e47, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := pc)
    (b := 2 ^ 64) (by omega), Nat.mod_eq_of_lt (a := pc) (b := 256 ^ 4) (by omega)] at w1
  rw [Merge.frame_add c 1752, trunc32_eval (E := E) (x := mk) (v := .var 51) h51 hmk] at w2
  rw [Merge.frame_add c 1760, show ((Sym.lit k).eval E).toNat = k from
    (BitVec.toNat_ofNat ..).trans (Nat.mod_eq_of_lt hk), Nat.mod_eq_of_lt (a := k) (b := 256 ^ 8) (by omega)] at w3
  exact ⟨w0, by rw [add 1744 4]; exact w1, by rw [add 1744 8]; exact w2, by rw [add 1744 16]; exact w3⟩

/-- The windows' addresses: `at[pc]`, `lists[at - 1]`, `streams[mark]`. -/
theorem mk_addr {E : Env} {a v l p m : Nat} (hv : 0 < v) (hv' : v < 2 ^ 32)
    (h13 : E.load 13 0 4 = BitVec.ofNat 64 v) (h14 : E.load 14 24 4 = BitVec.ofNat 64 m)
    (hpc : (lo32 47).eval E = BitVec.ofNat 64 p) (h40 : E.vars 40 = BitVec.ofNat 64 a)
    (h43 : E.vars 43 = BitVec.ofNat 64 l) :
    (Sym.bin .add .W64 (.var 40) (.bin .mul .W64 (lo32 47) (.lit 4))).eval E =
        BitVec.ofNat 64 a + BitVec.ofNat 64 (4 * p) ∧
      (Sym.bin .add .W64 (.var 43) mkOff).eval E =
        BitVec.ofNat 64 l + BitVec.ofNat 64 (32 * (v - 1)) ∧
      (Sym.bin .add .W64 (.var 52) (.bin .mul .W64 mkFive (.lit 8))).eval E =
        E.vars 52 + BitVec.ofNat 64 (40 * m) := by
  refine ⟨?_, ?_, ?_⟩
  · show BinOp.apply .add .W64 (E.vars 40)
      (BinOp.apply .mul .W64 ((lo32 47).eval E) (BitVec.ofNat 64 4)) = _
    rw [hpc, h40, ProverX64V3Clmul.Trace.mul_apply, ProverX64V3Clmul.Trace.add_apply, Nat.mul_comm]
  · show BinOp.apply .add .W64 (E.vars 43) (BinOp.apply .shl .W64
      (BinOp.apply .sub .W64 (E.load 13 0 4) (BitVec.ofNat 64 1)) (BitVec.ofNat 64 5)) = _
    rw [h13, h43, ProverX64V3Clmul.Trace.Append.sub_ofNat_apply hv (by omega),
      ProverX64V3Clmul.Trace.shl_apply _ _ (by decide), ProverX64V3Clmul.Trace.add_apply]
    rfl
  · show BinOp.apply .add .W64 (E.vars 52) (BinOp.apply .mul .W64
      (BinOp.apply .add .W64 (E.load 14 24 4)
        (BinOp.apply .mul .W64 (E.load 14 24 4) (BitVec.ofNat 64 4))) (BitVec.ofNat 64 8)) = _
    rw [h14, ProverX64V3Clmul.Trace.mul_apply, ProverX64V3Clmul.Trace.add_ofNat_apply,
      ProverX64V3Clmul.Trace.mul_apply, ProverX64V3Clmul.Trace.add_apply,
      show (m + m * 4) * 8 = 40 * m by omega]

/-- **The template at the mark.** -/
theorem mark_at (hL : Layout c) (hM : Marked c it s y es' bl σ tb st) {mk atv : Nat}
    {aA aL sp aS : BitVec 64} {sn : Nat} {e : BitVec 64 × Nat} {t : Stream}
    (hK : MkMem c y st.data.dmem mk atv aA aL sp aS sn e t)
    (hg : BaseG c it g) (hgo : ∀ j, 45 ≤ j → g j = mkOwn c st.data.dmem aA aL sp aS sn j) :
    At2 c.k c.m0 frameSize (Out c) NoH mkA (fun _ _ ↦ True) g st c.rel ∧
      (mkA.envAt c.k g st.data).load 13 0 4 = BitVec.ofNat 64 atv ∧
      (mkA.envAt c.k g st.data).load 14 24 4 = BitVec.ofNat 64 mk ∧
      (mkA.envAt c.k g st.data).load 15 16 8 = e.1 ∧
      (mkA.envAt c.k g st.data).load 15 24 8 = BitVec.ofNat 64 e.2 ∧
      (g 47).toNat % 2 ^ 32 = y.2.1.pc ∧ (g 47).toNat / 2 ^ 32 = y.2.1.fp ∧
      (g 58).toNat % 2 ^ 32 = y.2.1.nextFree := by
  set E := mkA.envAt c.k g st.data
  have g48 : g 48 = aA := hgo 48 (by decide)
  have g50 : g 50 = aL := hgo 50 (by decide)
  have g54 : g 54 = aS := hgo 54 (by decide)
  have g52 : g 52 = sp := hgo 52 (by decide)
  have hR : mkA.regions g = baseRegions c ++ [(aA, 4), (aL, 28), (aS, 40)] := by
    have h : mkA.regions g = _ := hg.regions _ _ _ [(48, 4), (50, 28), (54, 40)] _ _ _ _ _ _ _ _
    rw [h, ← g48, ← g50, ← g54]
    rfl
  have reg : ∀ {r : Nat} {b : BitVec 64} {n : Nat},
      (baseRegions c ++ [(aA, 4), (aL, 28), (aS, 40)])[r]? = some (b, n) → E.base r = b :=
    fun {r b n} h ↦ Env.base_eq (n := n) (by show (mkA.regions g)[r]? = _; rw [hR]; exact h)
  have b4 : E.base 4 = c.ra := reg (r := 4) (n := 288) rfl
  have b13 : E.base 13 = aA := reg (r := 13) (n := 4) rfl
  have b14 : E.base 14 = aL := reg (r := 14) (n := 28) rfl
  have b15 : E.base 15 = aS := reg (r := 15) (n := 40) rfl
  have mra : ∀ {o : Nat}, o + 8 ≤ 288 → WordAt st.data.dmem (c.ra + BitVec.ofNat 64 o) 8
      (wordOf st.data.dmem (c.ra + BitVec.ofNat 64 o) 8) := fun {o} ho ↦
    ⟨fun i hi ↦ by
      have h := (hM.base.sofar.obj_safe hL (r := (c.ra, 288)) (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
        (inRange_off0 (show o + i < 288 by omega))).1.2
      rwa [BitVec.ofNat_add, ← BitVec.add_assoc] at h, rfl⟩
  have wt : ∀ (a : BitVec 64), (BitVec.ofNat 64 (wordOf st.data.dmem a 8)).toNat =
      wordOf st.data.dmem a 8 := fun a ↦ by
    rw [BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt ((ProverX64V3Clmul.Trace.wordOf_lt' _ _ _).trans_eq (by norm_num))
  have g47 : g 47 = BitVec.ofNat 64 (wordOf st.data.dmem (c.ra + 272#64) 8) := hgo 47 (by decide)
  have g58 : g 58 = BitVec.ofNat 64 (wordOf st.data.dmem (c.ra + 280#64) 8) := hgo 58 (by decide)
  have g53 : g 53 = BitVec.ofNat 64 sn := hgo 53 (by decide)
  -- the `Run`'s words
  obtain ⟨_, _, _, _, _, _, _, _, hRun, _⟩ := hM.pre.objs
  have h272 := wordOf_halves st.data.dmem (c.ra + 272#64)
  have p1 : wordOf st.data.dmem (c.ra + 272#64) 4 = y.2.1.pc := hRun.pc.2
  have p2 : wordOf st.data.dmem (c.ra + 272#64 + 4#64) 4 = y.2.1.fp := by
    rw [BitVec.add_assoc]
    exact hRun.fp.2
  have p3 : wordOf st.data.dmem (c.ra + 280#64) 4 = y.2.1.nextFree := hRun.nextFree.2
  rw [p1, p2] at h272
  have h280 := wordOf_halves st.data.dmem (c.ra + 280#64)
  rw [p3] at h280
  have hpc : (g 47).toNat % 2 ^ 32 = y.2.1.pc := by
    rw [g47, wt, h272.1]
    omega
  have hfp : (g 47).toNat / 2 ^ 32 = y.2.1.fp := by
    rw [g47, wt, h272.1]
    omega
  have hnf : (g 58).toNat % 2 ^ 32 = y.2.1.nextFree := by
    rw [g58, wt, h280.1]
    omega
  -- the loads
  have l13 : E.load 13 0 4 = BitVec.ofNat 64 atv :=
    LoopEnv.load_of_wordAt b13 (by rw [BitVec.add_zero]; exact hK.atW)
  have l14 : E.load 14 24 4 = BitVec.ofNat 64 mk := LoopEnv.load_of_wordAt b14 hK.markW
  have l15 : E.load 15 16 8 = e.1 :=
    (LoopEnv.load_of_wordAt b15 hK.entries.entries).trans
      (by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq])
  have l15' : E.load 15 24 8 = BitVec.ofNat 64 e.2 := LoopEnv.load_of_wordAt b15 hK.entries.len
  have hatv : atv < 2 ^ 32 := by
    rw [← hK.atW.2]
    exact ProverX64V3Clmul.Trace.wordOf_lt' _ _ _
  have g40 : g 40 = BitVec.ofNat 64 (wordOf c.m0.dmem (c.pl + 8#64) 8) := by
    rw [← hg.plan8, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have ev40 : E.vars 40 = BitVec.ofNat 64 (wordOf c.m0.dmem (c.pl + 8#64) 8) := g40
  have g43 : g 43 = BitVec.ofNat 64 (wordOf c.m0.dmem (c.pl + 32#64) 8) := by
    rw [← hg.plan32, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have ev43 : E.vars 43 = BitVec.ofNat 64 (wordOf c.m0.dmem (c.pl + 32#64) 8) := g43
  obtain ⟨aa, al, as⟩ := mk_addr hK.atPos hatv l13 l14 (lo32_eval (E := E) hpc) ev40 ev43
  have z : ∀ a : BitVec 64, a + BitVec.ofInt 64 0 = a := fun a ↦ BitVec.add_zero a
  -- a word of the `Run` in the template
  have wb : ∀ {o v : Nat} {x : BitVec 64}, WordAt st.data.dmem (c.ra + BitVec.ofNat 64 o) 8 v →
      x.toNat = v → ∀ j < 8, st.data.dmem.get? (E.base 4 + BitVec.ofNat 64 (o + j)) =
        some (Sym.byteOf x j) := fun hw hx j hj ↦ by
    have := word_byte hw hx hj
    rw [Nat.zero_add] at this
    rw [b4, BitVec.ofNat_add, ← BitVec.add_assoc]
    exact this
  have hsn : sn < 2 ^ 64 := by
    rw [← hK.lenW.2]
    exact (ProverX64V3Clmul.Trace.wordOf_lt' _ _ _).trans_eq (by norm_num)
  refine ⟨at2_of_base hM.base hL hg hM.slots (C := mkA) (regs := mkR) (words := mkW)
    (rs := [(48, 4), (50, 28), (54, 40)]) (al := mkAl) (ro := [13, 14, 15]) (born := [])
    (vregs := []) (ret := 98) (labs := []) (bnds := []) (dty := []) rfl
    (fun _ h ↦ absurd h List.not_mem_nil) (fun p hp ↦ ?_) (fun w hw ↦ ?_) (fun p hp ↦ ?_)
    (fun _ h ↦ absurd h List.not_mem_nil) (fun _ h ↦ absurd h List.not_mem_nil)
    (fun _ h ↦ absurd h List.not_mem_nil)
    (win_region (n0 := 3) hR (fun r hr ↦ ?_) rfl fun w hw ↦ ?_) trivial,
    l13, l14, l15, l15', hpc, hfp, hnf⟩
  · -- the registers
    simp only [mkR, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact BitVec.eq_of_toNat_eq (hM.rax.trans hg.plan8.symm)
    · exact hM.rbx.trans (lo32_eval (E := E) hpc).symm
    · refine hM.r13.trans ?_
      show c.ma = E.base 3 + BitVec.ofInt 64 0
      rw [z, reg (r := 3) (b := c.ma) (n := 768) rfl]
    · refine hM.r15.trans ?_
      show c.ra = E.base 4 + BitVec.ofInt 64 0
      rw [z, b4]
  · -- the `Run`'s words
    simp only [mkW, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl
    · exact wb (o := 272) (x := g 47) (mra (by decide)) (by rw [g47]; exact wt _)
    · exact wb (o := 8) (x := g 52) hK.ptrW (by rw [g52])
    · exact wb (o := 16) (x := g 53) hK.lenW
        (by rw [g53, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hsn)
    · exact wb (o := 280) (x := g 58) (mra (by decide)) (by rw [g58]; exact wt _)
  · -- the windows' addresses
    simp only [mkAl, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl
    · refine aa.trans ?_
      show _ = E.base 13 + BitVec.ofInt 64 0
      rw [z, b13, hK.at_]
    · refine al.trans ?_
      show _ = E.base 14 + BitVec.ofInt 64 0
      rw [z, b14, hK.list]
    · refine as.trans ?_
      show g 52 + _ = E.base 15 + BitVec.ofInt 64 0
      rw [z, b15, hK.slot, g52]
  · by_cases h13 : r < 13
    · exact .inl (wIdx_of r h13 fun h ↦ hr (List.mem_append_left _ h))
    · refine .inr (Nat.le_of_not_lt fun h16 ↦ hr (List.mem_append_right baseRo ?_))
      have : r = 13 ∨ r = 14 ∨ r = 15 := by omega
      simpa using this
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl
    · exact hK.winA
    · exact hK.winL
    · exact hK.winS

/-! ## The step -/

/-- **`mark_cut` with the return** of the walk to iteration 1. -/
theorem mark_cut_back [LanesPin] (hp : PlacedBut 2006 code c.k) (hpre : EntryPre c) (hL : Layout c) {Stp : MachineState → Prop}
    (hwalk : ∀ mk, interpMark c.plan y.2.1.pc = some mk → WalkFromPin c y (.at y.2.1.pc mk 1) Stp)
    (htb0 : DlogTableAt c.σ0 c.m0.dmem c.tb0) (hM : Marked c it s y es' bl σ tb st) :
    Eventually (step1 Host.exe) (fun w ↦ ∃ mk, interpMark c.plan y.2.1.pc = some mk ∧ AtWalk c 98 y (.at y.2.1.pc mk 1) w ∧ Eventually (step1 Host.exe) (fun st' ↦ Stp st' ∨ WalkBack c y (.at y.2.1.pc mk 1) w st' ∧
      SecondRet c it y (c.es0 ++ es' ++ walkEmits c.plan c.prog .first s.2.2 s.1 s.2.1) σ bl tb st') w) st := by
  obtain ⟨mk, atv, aA, aL, sp, aS, sn, e, t, hK⟩ := mark_mem hL hM
  have hg := baseG_baseGhosts c it (mkOwn c st.data.dmem aA aL sp aS sn)
  set g := baseGhosts c it (mkOwn c st.data.dmem aA aL sp aS sn)
  obtain ⟨hA, l13, l14, l15, l15', hpc, hfp, hnf⟩ :=
    mark_at hL hM hK hg fun j hj ↦ baseGhosts_own hj
  have hso := hM.base.sofar
  obtain ⟨hwA, hspA, hedA, hcvA⟩ := mkA_leaf
  have hmk : mk < 2 ^ 32 := by have := hK.markLt; omega
  have hsn : sn < 2 ^ 64 := by
    rw [← hK.lenW.2]
    exact (ProverX64V3Clmul.Trace.wordOf_lt' _ _ _).trans_eq (by norm_num)
  have hatv : atv < 2 ^ 32 := by
    rw [← hK.atW.2]
    exact ProverX64V3Clmul.Trace.wordOf_lt' _ _ _
  have g53 : g 53 = BitVec.ofNat 64 sn :=
    (baseGhosts_own (own := mkOwn c st.data.dmem aA aL sp aS sn) (j := 53) (by decide)).trans rfl
  have ev53 : (mkA.envAt c.k g st.data).vars 53 = BitVec.ofNat 64 sn := g53
  refine At2.walkB hp hA wMkA ⟨trivial, trivial, trivial, trivial, trivial⟩
    ⟨fun _ ⟨_, hc, _⟩ ↦ ?_, fun _ ⟨_, hc, _⟩ ↦ ?_, fun _ ⟨_, hc, _⟩ ↦ ?_,
      fun st1 ⟨hm1, _, hpc1⟩ ↦ ?_, trivial⟩
  · -- the lists' bound
    refine absurd ?_ (Nat.not_lt_of_ge hK.atLe)
    have h : (SBool.not (.cmp .ult .W64 (.bin .sub .W64 (.load 13 0 4) (.lit 1)) (.var 42))).eval
        (mkA.envAt c.k g st.data) = true := hc.1
    have he : (Sym.bin .sub .W64 (.load 13 0 4) (.lit 1)).eval (mkA.envAt c.k g st.data) =
        BitVec.ofNat 64 (atv - 1) := by
      show BinOp.apply .sub .W64 ((mkA.envAt c.k g st.data).load 13 0 4) (BitVec.ofNat 64 1) = _
      rw [l13, ProverX64V3Clmul.Trace.Append.sub_ofNat_apply hK.atPos (by omega)]
    simp only [SBool.eval, he] at h
    simp only [Sym.eval, CmpOp.apply, low_W64, Bool.not_eq_true', BitVec.ult,
      decide_eq_false_iff_not, BitVec.toNat_ofNat, Width.bits] at h
    have h42 : ((mkA.envAt c.k g st.data).vars 42).toNat =
        wordOf c.m0.dmem (c.pl + 40#64) 8 := hg.plan40
    rw [h42] at h
    have := hK.atPos
    omega
  · -- the mark is a stream
    have h : (SBool.cmp .eq .W64 (.load 14 24 4) (.lit 4294967295)).eval
        (mkA.envAt c.k g st.data) = true := hc.1
    simp only [SBool.eval, CmpOp.apply, low_W64, beq_iff_eq] at h
    have h' : BitVec.ofNat 64 mk = BitVec.ofNat 64 4294967295 := l14.symm.trans h
    have := congrArg BitVec.toNat h'
    simp only [BitVec.toNat_ofNat] at this
    have := hK.markLt
    omega
  · -- the streams' bound
    have h : (SBool.or (.cmp .ult .W64 (.var 53) (.load 14 24 4))
        (.cmp .eq .W64 (.var 53) (.load 14 24 4))).eval (mkA.envAt c.k g st.data) = true := hc.1
    have he : (Sym.load 14 24 4).eval (mkA.envAt c.k g st.data) = BitVec.ofNat 64 mk := l14
    have he' : (Sym.var 53).eval (mkA.envAt c.k g st.data) = BitVec.ofNat 64 sn := ev53
    simp only [SBool.eval, he, he', CmpOp.apply, low_W64, Bool.or_eq_true, BitVec.ult,
      decide_eq_true_eq, beq_iff_eq] at h
    have hin := hK.markIn
    rcases h with h | h
    · simp only [BitVec.toNat_ofNat, Width.bits] at h
      omega
    · have := congrArg BitVec.toNat h
      simp only [BitVec.toNat_ofNat] at this
      omega
  · -- past the stream's reads
    have hR0 : (mkA.regions g)[0]? = some (c.R - 8#64, 2456) := by
      have h : mkA.regions g = _ := hg.regions _ _ _ [(48, 4), (50, 28), (54, 40)] _ _ _ _ _ _ _ _
      rw [h]
      rfl
    have hl := Prep.leaf_of hA hR0 hso hm1 hwA (by decide)
    obtain ⟨hB, hg1⟩ := sc_next hL hg (B := mkB) rfl hA hm1 (σs := mkσ) (by decide) hedA hcvA hpc1
      (P' := fun _ _ ↦ True) trivial
    set E := mkA.envAt c.k g st.data
    set g1 := gOf mkσ E
    have g51 : g1 51 = BitVec.ofNat 64 mk := l14
    have g55 : g1 55 = e.1 := l15
    have g56 : g1 56 = BitVec.ofNat 64 e.2 := l15'
    have h1 := hM.pre.leaf (own := []) hpre hL (by simp) hso hl
    obtain ⟨hregs, hwB, hww, hok, hcv⟩ := mkB_leaf
    refine At2.walkB hp hB wMkB ⟨rfl, trivial⟩ ⟨fun st2 ⟨hm2, _, hpc2⟩ ↦ ?_, trivial⟩
    have hRB : ∀ r < 13, (mkB.regions g1)[r]? = (baseRegions c)[r]? := fun r _ ↦ by
      have h : mkB.regions g1 = _ := hg1.regions _ _ _ [] _ _ _ _ _ _ _ _
      rw [h]
      exact congrArg (·[r]?) (List.append_nil _)
    have hB0 : (mkB.envAt c.k g1 st1.data).regions[0]? = some (c.R - 8#64, 2456) :=
      (hRB 0 (by decide)).trans rfl
    have hstop : StopAtE st2.data.dmem (Ctx.R c + 1744#64) (.at y.2.1.pc mk 1) :=
      stop_written hm2 hww hB0 hpc g51 hmk (by decide)
    refine .done _ ⟨mk, hK.mark, at_walk hpre hL (own := []) hB hRB h1 (by rw [List.append_nil]; exact hl.sofar) (hm1.df.trans hM.base.df) hm2 hregs hwB limB_fr hpc2 hstop,
      (walk_call_back hpre hL (hwalk _ hK.mark) htb0 (own := []) (i' := 98) (ret' := w2.ret) (B := w2) rfl hg1 hB
      hRB h1 (by rw [List.append_nil]; exact hl.sofar)
      (fun _ h ↦ absurd h List.not_mem_nil) (hm1.df.trans hM.base.df)
      hm2 hregs hwB limB_fr (by decide) (by
        rw [List.append_nil]
        exact hM.site.leaf hL hso hl (by decide)) hpc2 hstop
      (fun r b n hr h ↦ by
        have h' : mkB.regions g1 = _ := hg1.regions _ _ _ [] _ _ _ _ _ _ _ _
        rw [h', List.map_nil, List.append_nil,
          List.getElem?_eq_none (by rw [baseRegions_length]; exact hr)] at h
        cases h)
      (σs := []) (res := []) (resM := resM2) (lim := [(0, 0, 2400)]) (by decide) (by decide)
      hok hcv).mono fun st' h ↦ h.symm.imp id fun h ↦ ?_⟩
    have gk : ∀ j, (exOf [] resM2).contains j = false →
        gC [] [] resM2 (mkB.envAt c.k g1 st1.data) st'.data j = g1 j := fun j hj ↦
      gC_gok [] [] resM2 (mkB.envAt c.k g1 st1.data) st'.data j hj
    exact ⟨h.2, mk, e, t, gC [] [] resM2 (mkB.envAt c.k g1 st1.data) st'.data, _, hK.mark, hK.stream,
      hK.next, hK.entries.present, hK.entries.size,
      { pc := by rw [gk 47 (by decide)]; exact hpc
        fp := by rw [gk 47 (by decide)]; exact hfp
        nextFree := by rw [gk 58 (by decide)]; exact hnf
        mark := by rw [gk 51 (by decide)]; exact g51
        markLt := hmk
        ents := by rw [gk 55 (by decide)]; exact g55
        len := by rw [gk 56 (by decide)]; exact g56 }, h.1⟩

/-- **From a mark to the call of `walk::<Mem>` to iteration 1**, and from there to its return (`w2`), or the run stops. -/
theorem mark_cut [LanesPin] (hp : PlacedBut 2006 code c.k) (hpre : EntryPre c) (hL : Layout c) {Stp : MachineState → Prop}
    (hwalk : ∀ mk, interpMark c.plan y.2.1.pc = some mk → WalkFromPin c y (.at y.2.1.pc mk 1) Stp)
    (htb0 : DlogTableAt c.σ0 c.m0.dmem c.tb0) (hM : Marked c it s y es' bl σ tb st) :
    Eventually (step1 Host.exe) (fun w ↦ ∃ mk, interpMark c.plan y.2.1.pc = some mk ∧ AtWalk c 98 y (.at y.2.1.pc mk 1) w ∧ Eventually (step1 Host.exe) (fun st' ↦ Stp st' ∨
      SecondRet c it y (c.es0 ++ es' ++ walkEmits c.plan c.prog .first s.2.2 s.1 s.2.1) σ bl tb st') w) st :=
  (mark_cut_back hp hpre hL hwalk htb0 hM).mono fun _ ⟨mk, e, a, h⟩ ↦ ⟨mk, e, a, h.mono fun _ h ↦ h.imp_right And.right⟩

/-- **From a mark to the second walk's return** (`w2`), or the run stops. -/
theorem mark_next [LanesPin] (hp : PlacedBut 2006 code c.k) (hpre : EntryPre c) (hL : Layout c) {Stp : MachineState → Prop}
    (hwalk : ∀ mk, interpMark c.plan y.2.1.pc = some mk → WalkFromPin c y (.at y.2.1.pc mk 1) Stp)
    (htb0 : DlogTableAt c.σ0 c.m0.dmem c.tb0) (hM : Marked c it s y es' bl σ tb st) :
    Eventually (step1 Host.exe) (fun st' ↦ Stp st' ∨ SecondRet c it y
      (c.es0 ++ es' ++ walkEmits c.plan c.prog .first s.2.2 s.1 s.2.1) σ bl tb st') st :=
  (mark_cut hp hpre hL hwalk htb0 hM).bind fun _ ⟨_, _, _, h⟩ ↦ h

end

end ProverX64V3Clmul.Execute.SegRun.Top.Serial
