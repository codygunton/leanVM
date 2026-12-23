module

public import ProverX64V3Clmul.Execute.SegWalk.Arith.Back.ObsAB.Gen
public import ProverX64V3Clmul.Execute.SegWalk.Arith.Back.Xor

/-!
# `walk::<Segment>`'s `Xor`/`Mul` handler (x86-64), `back`'s observes: an event's push, any cell

An inlined `observe(x)` pushes `Event::Unwritten(x)` in two leaves, for any cell `x`:

- `AtP.toEvent`: from a cut with room for one event (`QE`) to the event's slot's cut (region 2,
  ghost 61, 8 bytes, at `ptr + 32 len`; `σev` gives the events' pointer, ghost 69, and the slot);
- `AtP.pushEvent`: from the slot's cut (`QS`), the length plus one (`16(sa)`), the tag `2` and the
  cell's `u32` in the slot: `MulMid` at `s0.event (.unwritten x)` at the next cut.

The caller's ghost facts beyond `QE`'s ride along in `X`, which the edges' `σ` must keep.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Arith.Back.ObsAB

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegWalk.FrameAddress (wordAt_lt toNat_ofNat_lt)
open ProverAsm.Model.Segments (SegMem)
open ProverAsm.Model.Hints (GPow)

@[expose] public section

/-- **At the event's slot's cut**: `Gh`, `MulMid` at `s0`, the events' capacity and pointer words
at `0(sa)`, `8(sa)`, room for one event, the length in ghost 66, the slot `ptr + 32 len` in ghost
61. -/
def QS [Kraken.Labels] (r : PC) (s0 : SegMem GPow) (g : Nat → BitVec 64) (d : MachineData) :
    Prop :=
  r.Gh g ∧ MulMid r.c r.aa r.ab r.ac s0 d ∧ ∃ cap ptr : Nat, WordAt d.dmem r.c.sa 8 cap ∧
    WordAt d.dmem (r.c.sa + 8#64) 8 ptr ∧ s0.seg.events.size < cap ∧
    g 66 = BitVec.ofNat 64 s0.seg.events.size ∧
    g 61 = BitVec.ofNat 64 ptr + BitVec.ofNat 64 (32 * s0.seg.events.size)

end

public section

section
variable [Kraken.Labels] {E : Env}

/-- `32 len` (`shlq $5`). -/
theorem shl5S_eval {x : Sym} {n : Nat} (h : x.eval E = BitVec.ofNat 64 n) (hn : 32 * n < 2 ^ 64) :
    (Sym.bin .shl .W64 x (.lit 5)).eval E = BitVec.ofNat 64 (32 * n) := by
  have h5 : shiftCount .W64 (BitVec.ofNat 64 5) = 5 := rfl
  apply BitVec.eq_of_toNat_eq
  show (BinOp.apply .shl .W64 (x.eval E) (BitVec.ofNat 64 5)).toNat = _
  simp only [BinOp.apply, h5, low_W64, ext_W64, BitVec.toNat_shiftLeft, h, BitVec.toNat_ofNat,
    Nat.shiftLeft_eq]
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  omega

end

section
variable [Kraken.Labels] {σ : RtState} {d : DataMem} {sa : BitVec 64} {h : SegHdrs}
  {s : SegMem GPow} {pg : Nat → BitVec 64} {pgt ga : BitVec 64} {n : Nat} {gh : GPowHdr}
  {tb : Option GPowHdr} {R : BitVec 64}

omit [Kraken.Labels] in
/-- The events' block, room for one event: one of the segment's blocks. -/
theorem events_mem (hlt : s.seg.events.size < h.x.events.cap.toNat) :
    (h.x.events.ptr, 32 * h.x.events.cap.toNat) ∈ h.blocks := by
  have hcap : h.x.events.cap ≠ 0 := fun e0 ↦ by rw [e0] at hlt; simp at hlt
  rw [blocks_eq]
  refine List.mem_append_left _ ?_
  simp only [VecHdr.block, hcap, ↓reduceIte, List.mem_singleton]

/-- The events' block does not wrap: `32 len` below `2^64`. -/
theorem events_lt (H : SegHeld σ d sa h s pg pgt ga n gh tb)
    (hlt : s.seg.events.size < h.x.events.cap.toNat) : 32 * h.x.events.cap.toNat < 2 ^ 64 + 1 ∧
      h.x.events.ptr.toNat + 32 * h.x.events.cap.toNat ≤ 2 ^ 64 := by
  have := H.disj.1 _ (mem_segRegions (events_mem (s := s) hlt))
  unfold NoWrap at this
  dsimp only at this
  omega

/-- **The next event's slot** (8 bytes at `ptr + 32 len`), room for one event: data memory, not
wrapping, apart from the frame and the segment. -/
theorem event_region (H : SegHeld σ d sa h s pg pgt ga n gh tb)
    (hF : FrameOk σ d R sa h s pg pgt ga n gh tb)
    (hlt : s.seg.events.size < h.x.events.cap.toNat) :
    Mapped d (h.x.events.ptr + BitVec.ofNat 64 (32 * s.seg.events.size)) 8 ∧
      NoWrap (h.x.events.ptr + BitVec.ofNat 64 (32 * s.seg.events.size)) 8 ∧
      Apart (R - 8#64) 2808 (h.x.events.ptr + BitVec.ofNat 64 (32 * s.seg.events.size)) 8 ∧
      Apart sa 272 (h.x.events.ptr + BitVec.ofNat 64 (32 * s.seg.events.size)) 8 := by
  have heb := events_mem (s := s) hlt
  have hT : (h.x.events.ptr, 32 * h.x.events.cap.toNat) ∈ ((ga, gpowBytes) :: (pgt, 8 * n) ::
      pageRegs pg n) ++ h.blocks ++ gh.blocks s.mem.g :=
    List.mem_append_left _ (List.mem_append_right _ heb)
  have hS := (List.pairwise_cons.1 (H.disj.2 :
    List.Pairwise (fun a b : Region ↦ Apart a.1 a.2 b.1 b.2)
    ((sa, segBytes) :: (((ga, gpowBytes) :: (pgt, 8 * n) :: pageRegs pg n) ++ h.blocks ++
      gh.blocks s.mem.g)))).1 _ hT
  exact sub_region (H.live _ heb).2.1 (H.disj.1 _ (mem_segRegions heb))
    (show 32 * s.seg.events.size + 8 ≤ 32 * h.x.events.cap.toNat by omega) (by decide)
    (hF.seg _ (mem_segRegions heb)) hS

end

variable [Host] {k : Nat} {r : PC} {A B C : Cut2} {Q Q' : (Nat → BitVec 64) → MachineData → Prop}
  {g : Nat → BitVec 64} {st st1 : MachineState} {S : SState} {s0 : SegMem GPow}

/-- **To the event's slot**: a leaf writing nothing from a cut with room for one event (`QE`) to
the slot's cut `B` (`σev`; region 2 at ghost 61, its alias `evA 69 66`): `QS` there, and the
caller's `Q'` from it. -/
theorem AtP.toEvent (P : r.Pre) (hA : AtP k r A Q g st) (hQ : QE r s0 g st.data) (hAk : CutOk A [])
    (hBk : CutOk B [(61, 8)]) (hal : B.aliases = [(evA 69 66, 2, 0)])
    (hm : Match (A.envAt k g st.data) S st1.data) (hpc : st1.pc = Host.addrOf (k + B.i))
    {lim : List (Nat × Nat × Nat)} (hok : edgeOk2 σev A B 2 S lim = true)
    (hw : writesWithin S [] = true)
    (hQ' : ∀ d, QS r s0 (gOf σev (A.envAt k g st.data)) d → Q' (gOf σev (A.envAt k g st.data)) d) :
    AtP k r B Q' (gOf σev (A.envAt k g st.data)) st1 := by
  obtain ⟨hg, M, ⟨cap, hcapW, hlt⟩, h66⟩ := hQ
  obtain ⟨σ1, h1, tb1, H, hF⟩ := M.held
  have W := segWords H
  have ecap : h1.x.events.cap.toNat = cap := wordAt_val_eq W.2.2.2.2.2.2.2.2.1 hcapW
  have hlt' : s0.seg.events.size < h1.x.events.cap.toNat := ecap ▸ hlt
  have hcapLt : cap < 2 ^ 64 := (wordAt_lt hcapW).trans_eq (by norm_num)
  have hEl := events_lt H hlt'
  set env := A.envAt k g st.data
  set g' := gOf σev env
  -- the events' pointer and the slot
  have hptr : (Sym.load 1 8 8).eval env = h1.x.events.ptr := by
    rw [seg_load hAk.rs hg W.2.2.2.2.2.2.2.2.2.1]
    apply BitVec.eq_of_toNat_eq; simp
  have h66e : (Sym.var 66).eval env = BitVec.ofNat 64 s0.seg.events.size := h66
  have hsh := shl5S_eval h66e (by omega)
  have h69' : g' 69 = h1.x.events.ptr := hptr
  have h61' : g' 61 = h1.x.events.ptr + BitVec.ofNat 64 (32 * s0.seg.events.size) := by
    show BinOp.apply .add .W64 ((Sym.load 1 8 8).eval env) ((shl5 66).eval env) = _
    rw [hptr, show shl5 66 = Sym.bin .shl .W64 (.var 66) (.lit 5) from rfl, hsh]
    simp only [BinOp.apply, low_W64, ext_W64]
  have h66' : g' 66 = BitVec.ofNat 64 s0.seg.events.size := (gOf_var rfl).trans h66
  have hg' : r.Gh g' := gh_of hg ⟨rfl, rfl, rfl, rfl⟩
  have hsame := leaf_none hA hm hw
  refine AtP.toNew hA hAk hBk hg hm hpc hok ⟨rfl, rfl, rfl, rfl⟩ h61' (event_region H hF hlt')
    ?_ fun hr hdf h12 hbp h15 ↦ hQ' _ ⟨hg', MulMid.frame P.op M (leaf_kept' hA hm)
      (fun p _ ↦ hsame p) hr (hdf.trans M.df) h12 hbp h15, cap, h1.x.events.ptr.toNat,
      hcapW.of_agree fun i _ ↦ hsame _, (W.2.2.2.2.2.2.2.2.2.1).of_agree fun i _ ↦ hsame _, hlt,
      h66', by rw [h61']; congr 1; apply BitVec.eq_of_toNat_eq; simp⟩
  -- the slot's alias
  intro q hq
  rw [hal, List.mem_singleton] at hq
  subst hq
  show (evA 69 66).eval (B.envAt k g' st1.data) = (B.envAt k g' st1.data).base 2 +
    BitVec.ofInt 64 0
  rw [base2 hBk.rs, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero, h61']
  have hv66 : (Sym.var 66).eval (B.envAt k g' st1.data) = BitVec.ofNat 64 s0.seg.events.size := by
    show (B.envAt k g' st1.data).vars 66 = _
    rw [envAt_vars]; exact h66'
  show BinOp.apply .add .W64 ((B.envAt k g' st1.data).vars 69)
    ((Sym.bin .shl .W64 (.var 66) (.lit 5)).eval (B.envAt k g' st1.data)) = _
  rw [envAt_vars, h69', shl5S_eval hv66 (by omega)]
  simp only [BinOp.apply, low_W64, ext_W64]

/-- **The event pushed**: from the slot's cut (`QS`), a leaf writing the length plus one at
`16(sa)`, the tag `2` and the cell `x`'s `u32` (`v`) in the slot (`limEv`), to a cut `C` over the
frame and the segment: `MulMid` at `s0.event (.unwritten x)` there, and the caller's `Q'` from
it. -/
theorem AtP.pushEvent (P : r.Pre) (hB : AtP k r B Q g st) (hQ : QS r s0 g st.data)
    (hBk : CutOk B [(61, 8)]) (hCk : CutOk C []) (hal : C.aliases = [])
    (hm : Match (B.envAt k g st.data) S st1.data) (hpc : st1.pc = Host.addrOf (k + C.i))
    {σ : List (Nat × Sym)} {lim : List (Nat × Nat × Nat)} (hok : edgeOk2 σ B C 2 S lim = true)
    (hσ : σ.lookup 17 = none ∧ σ.lookup 20 = none ∧ σ.lookup 56 = none ∧ σ.lookup 57 = none)
    (hw : writesWithin S limEv = true)
    (hlen : ∀ i < 8, findWrite 1 (16 + i) S.mem = some (.bin .add .W64 (.var 66) (.lit 1), i))
    (htag : ∀ i < 4, findWrite 2 i S.mem = some (.lit 2, i))
    {v : Sym} (hcell : ∀ i < 4, findWrite 2 (4 + i) S.mem = some (v, i)) {x : Nat}
    (hv : (v.eval (B.envAt k g st.data)).toNat = x) (hx : x < 2 ^ 32)
    (hQ' : MulMid r.c r.aa r.ab r.ac (s0.event (.unwritten x)) st1.data →
      Q' (gOf σ (B.envAt k g st.data)) st1.data) :
    AtP k r C Q' (gOf σ (B.envAt k g st.data)) st1 := by
  obtain ⟨hg, M, cap, ptr, hcapW, hptrW, hlt, h66, h61⟩ := hQ
  set env := B.envAt k g st.data
  have hcapLt : cap < 2 ^ 64 := (wordAt_lt hcapW).trans_eq (by norm_num)
  have h1r : env.regions[1]? = some (r.c.sa, 272) := by
    show (B.envAt k g st.data).regions[1]? = _
    rw [PC.regions_gh hBk.rs hg]; rfl
  have h2r : env.regions[2]? = some (g 61, 8) := by
    show (B.envAt k g st.data).regions[2]? = _
    rw [PC.regions_gh hBk.rs hg]; rfl
  have hnw1 : NoWrap r.c.sa 272 := hB.wf.noWrap 1 _ _ h1r
  have hnw2 : NoWrap (g 61) 8 := hB.wf.noWrap 2 _ _ h2r
  -- the leaf's writes: the length, the slot
  have hW := leaf_same hB hm hw
  have hY : ∀ p, InLim env limEv p → InRange (r.c.sa + 16#64) 8 p ∨ InRange (g 61) 8 p := by
    intro p hp
    rcases inLim_cons hp with hp | hp
    · exact .inl (inLim_one (lo := 16) (hi := 24) h1r hnw1 (by decide) (by decide) hp)
    · have := inLim_one (lo := 0) (hi := 8) h2r hnw2 (by decide) (by decide) hp
      rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at this
      exact .inr this
  have hs : SameOutside st.data.dmem st1.data.dmem fun p ↦ InRange (r.c.sa + 16#64) 8 p ∨
      InRange (BitVec.ofNat 64 ptr + BitVec.ofNat 64 (32 * s0.seg.events.size)) 32 p :=
    fun p hp ↦ hW p fun hl ↦ hp ((hY p hl).elim .inl fun h ↦ .inr (by
      rw [← h61]; unfold InRange at h ⊢; omega))
  have hlenW : WordAt st1.data.dmem (r.c.sa + 16#64) 8 (s0.seg.events.size + 1) :=
    wordAt_of_bytes (hm.bytesAt_write (r := 1) (o := 16) (n := 8) h1r (by decide) hlen) (by
      show (BinOp.apply .add .W64 (env.vars 66) (BitVec.ofNat 64 1)).toNat = _
      rw [show env.vars 66 = g 66 by rw [envAt_vars], h66]
      simp only [BinOp.apply, low_W64, ext_W64, BitVec.toNat_add, BitVec.toNat_ofNat]
      rw [Nat.mod_eq_of_lt (show s0.seg.events.size < 2 ^ 64 by omega)]
      omega) (by show _ < 2 ^ (8 * 8); omega)
  have hev : EventAt st1.data.dmem (g 61) (.unwritten x) := by
    refine ⟨?_, wordAt_of_bytes (hm.bytesAt_write (r := 2) (o := 4) (n := 4) h2r (by decide) hcell)
      hv (by show _ < 2 ^ (8 * 4); omega)⟩
    have := wordAt_of_bytes (hm.bytesAt_write (r := 2) (o := 0) (n := 4) h2r (by decide)
      fun i hi ↦ by rw [Nat.zero_add]; exact htag i hi)
      (v := 2) rfl (by decide)
    rwa [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at this
  rw [h61] at hev
  have hk := leaf_kept' hB hm
  exact AtP.step hB hm hpc hok hBk hCk (fresh_le (by rw [hCk.rs]; decide))
    (by rw [hal]; intro q hq; cases hq)
    (gh_of hg hσ) fun hr hdf h12 hbp h15 ↦ hQ' (MulMid.event P.op M hk hcapW hptrW hlt hs hlenW hev
      hr (hdf.trans M.df) h12 hbp h15)

end

end ProverX64V3Clmul.Execute.SegWalk.Arith.Back.ObsAB
