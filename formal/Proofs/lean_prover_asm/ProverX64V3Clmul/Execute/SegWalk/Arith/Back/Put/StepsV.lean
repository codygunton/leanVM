module

public import ProverX64V3Clmul.Execute.SegWalk.Arith.Back.Put.StepsT

/-!
# `walk::<Segment>`'s `Xor`/`Mul` handler (x86-64), `back`'s `put`: the event `Put`

- `grow_evSlot`: from `grow`, the events' pointer loaded, the new event's 32 bytes at
  `ptr + 32 · len` (`evSlot`, born: a block of the segment);
- `evSlot_linked`: the event `Put(t, v)` and the length plus one stored, a step to
  `s2.event (.put t v)` (`linked`).
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Arith.Back.Put

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegmentsSegment (code)
open ProverX64V3Clmul.Execute.SegWalk.FrameAddress (Out NoH nw_sub apart_sub' toNat_ofNat_lt)
open ProverX64V3Clmul.Execute.SegWalk.Arith.Put (PCtx PPre pctx Gh Stepped WP s2 s3 cx base_rs
  regions_rs cut_rsp lim1_in)
open ProverAsm.Model.Segments (SegMem)
open ProverAsm.Model.Hints (GPow)

public section

/-- `32 len` (`shlq $5`). -/
theorem shl5_eval [Kraken.Labels] {E : Env} {x : Sym} {n : Nat}
    (h : x.eval E = BitVec.ofNat 64 n) (hn : n < 2 ^ 64) :
    (Sym.bin .shl .W64 x (.lit 5)).eval E = BitVec.ofNat 64 (32 * n) := by
  have h5 : shiftCount .W64 (BitVec.ofNat 64 5) = 5 := rfl
  apply BitVec.eq_of_toNat_eq
  show (BinOp.apply .shl .W64 (x.eval E) (BitVec.ofNat 64 5)).toNat = _
  simp only [BinOp.apply, h5, low_W64, ext_W64, BitVec.toNat_shiftLeft, h, BitVec.toNat_ofNat,
    Nat.shiftLeft_eq]
  rw [Nat.mod_eq_of_lt hn]
  omega

variable [Kraken.Labels] {σ : RtState} {d : DataMem} {sa : BitVec 64} {h : SegHdrs}
  {s : SegMem GPow} {pg : Nat → BitVec 64} {pgt ga : BitVec 64} {n : Nat} {gh : GPowHdr}
  {tb : Option GPowHdr}

omit [Kraken.Labels] in
/-- **The events' block**, of a `Vec` with room. -/
theorem events_block (hlt : s.seg.events.size < h.x.events.cap.toNat) :
    (h.x.events.ptr, 32 * h.x.events.cap.toNat) ∈ h.blocks := by
  have hcap : h.x.events.cap ≠ 0 := fun e0 ↦ by rw [e0] at hlt; simp at hlt
  rw [SegWalk.blocks_eq]
  refine List.mem_append_left _ ?_
  simp only [VecHdr.block, hcap, ↓reduceIte, List.mem_singleton]

end

public section

variable [Host] {k : Nat} {X : PCtx}

/-- **The new event's slot**: from `grow`, the event's 32 bytes at `evSlot`. -/
theorem grow_evSlot (hp : Placed code k) (H : PPre X) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k X.m 8 (Out (pctx X)) (Hn X) grow (BG X) g st) :
    Eventually (step1 Host.exe) (AtB k X evSlot (BV X)) st := by
  obtain ⟨hg, hdf, σ2, h2, tb2, hs, hown, hnw, h48, h38, hlt⟩ := hA.p
  refine hA.walk hp wG ⟨trivial, trivial⟩ ⟨fun st' hl ↦ ?_, trivial⟩
  obtain ⟨hm, -, hpc⟩ := hl
  set E := grow.envAt k g st.data with hE
  have hreg := regions_rs (k := k) (B := grow) (rest := []) rfl (g := g) (d := st.data)
  rw [hg.base, hg.sa] at hreg
  have h1 : E.regions[1]? = some (X.c.sa, 272) := by rw [hreg]; rfl
  have hH := hs.held
  have hV := hH.full.seg.events
  have hptr : (Sym.load 1 8 8).eval E = h2.x.events.ptr := by
    rw [load_word (Env.base_eq h1) hV.2.1]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (BitVec.isLt _)]
  set g' := gOf (σV wG.S0) E with hg'def
  have hv : GOk (σV wG.S0) [] E g' := fun _ _ ↦ rfl
  have hg' : Gh X g' := Gh.of_gok hg hv (keys_ok (ks := [23, 39]) rfl (by decide))
  obtain ⟨rax, rcx⟩ := ok_G_regs
  have h39 : g' 39 = h2.x.events.ptr := by
    show (Arith.Put.rg wG.S0 .rax).eval E = _
    rw [rax]; exact hptr
  have hcap64 := BitVec.isLt h2.x.events.cap
  have h32 : (Arith.Put.rg wG.S0 .rcx).eval E = BitVec.ofNat 64 (32 * (s2 X).seg.events.size) := by
    rw [rcx]; exact shl5_eval (x := .var 38) h38 (by omega)
  have h23 : g' 23 = h2.x.events.ptr + BitVec.ofNat 64 (32 * (s2 X).seg.events.size) := by
    show (mkAdd64 (Arith.Put.rg wG.S0 .rax) (Arith.Put.rg wG.S0 .rcx)).eval E = _
    rw [eval_mkAdd64, h32, rax, hptr]
  have hsame : ∀ p, st'.data.dmem.get? p = st.data.dmem.get? p := fun p ↦
    hm.sameOutside_within hA.wf (FrameAddress.edgeOk2_lim ok_GV.1) p fun ⟨_, hq, _⟩ ↦ by cases hq
  -- The event's bytes, in the events' block.
  have hblk := events_block (s := s2 X) hlt
  have hnwB : NoWrap h2.x.events.ptr (32 * h2.x.events.cap.toNat) :=
    hH.disj.1 _ (mem_segRegions hblk)
  have hle : 32 * (s2 X).seg.events.size + 32 ≤ 32 * h2.x.events.cap.toNat := by omega
  have hin : ∀ p, InRange (h2.x.events.ptr + BitVec.ofNat 64 (32 * (s2 X).seg.events.size)) 32 p →
      InRange h2.x.events.ptr (32 * h2.x.events.cap.toNat) p := fun p hp ↦
    inRange_of_off hnwB hle hp
  have hF3 := (FrameOk.of_step H.on H.frame H.lk hs).1
  have hregB : (evSlot.envAt k g' st'.data).regions = [(X.c.R - 8#64, 2808), (X.c.sa, 272),
      (h2.x.events.ptr + BitVec.ofNat 64 (32 * (s2 X).seg.events.size), 32)] := by
    rw [regions_rs (k := k) (B := evSlot) (rest := [(23, 32)]) rfl, hg'.base, hg'.sa]
    simp only [List.map_cons, List.map_nil, h23]
  have hfr : Fresh2 X.m st'.data (Out (pctx X)) evSlot g' 2 := by
    intro r hr b n hb
    have hb' : (evSlot.envAt k g' st'.data).regions[r]? = some (b, n) := hb
    rw [hregB] at hb'
    have hr3 : r < 3 := (List.getElem?_eq_some_iff.mp hb').1
    obtain rfl : r = 2 := by omega
    simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
      Prod.mk.injEq] at hb'
    obtain ⟨rfl, rfl⟩ := hb'
    refine ⟨fun i hi ↦ ?_, nw_sub hnwB hle (by decide), fun r2 b2 n2 hne hb2 _ ↦ ?_,
      fun h ↦ absurd (show 2 ∈ evSlot.born by decide) h, fun _ i hi ↦ ?_⟩
    · rw [hsame]
      exact mapped_byte (hH.live _ hblk).2.1 (hin _ (inRange_off0 hi))
    · have hb2' : (evSlot.envAt k g' st'.data).regions[r2]? = some (b2, n2) := hb2
      rw [hregB] at hb2'
      have hr23 : r2 < 3 := (List.getElem?_eq_some_iff.mp hb2').1
      match r2, hr23 with
      | 0, _ =>
        simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb2'
        obtain ⟨rfl, rfl⟩ := hb2'
        exact apart_sub' hnwB hle (by decide)
          (ProverX64V3Clmul.KeccakGkr.apart_symm (hF3.seg _ (mem_segRegions hblk)))
      | 1, _ =>
        simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
          Prod.mk.injEq] at hb2'
        obtain ⟨rfl, rfl⟩ := hb2'
        exact apart_sub' hnwB hle (by decide) (ProverX64V3Clmul.KeccakGkr.apart_symm
          ((List.pairwise_cons.1 hH.disj.2).1 _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
            (List.mem_append_left _ (List.mem_append_right _ hblk))))))
      | 2, _ => exact absurd rfl hne
    · rcases blocks_out hs ⟨_, hblk, hin _ (inRange_off0 hi)⟩ with h | h
      · exact .inl h
      · exact .inr (Option.isNone_iff_eq_none.1 h)
  have hal : ∀ q ∈ evSlot.aliases, q.1.eval (evSlot.envAt k g' st'.data) =
      (evSlot.envAt k g' st'.data).base q.2.1 + BitVec.ofInt 64 q.2.2 := by
    intro q hq
    simp only [evSlot, mkCut, List.mem_singleton] at hq
    subst hq
    show evSym.eval _ = _ + BitVec.ofInt 64 0
    rw [Env.base_eq (by rw [hregB]; rfl), show BitVec.ofInt 64 0 = 0#64 from rfl,
      BitVec.add_zero, ← h23]
    show (mkAdd64 (.var 39) (.bin .shl .W64 (.var 38) (.lit 5))).eval _ =
      (mkAdd64 (Arith.Put.rg wG.S0 .rax) (Arith.Put.rg wG.S0 .rcx)).eval E
    rw [eval_mkAdd64, eval_mkAdd64, rcx]
    rfl
  exact .done _ ⟨g', hA.next (B := evSlot) (σ := σV wG.S0) (p := 2) (lim := []) hm hpc ok_GV.1
    hfr hal
    (bounds_ok H.mid.align (by
      rw [(base_rs (k := k) (B := evSlot) (rest := [(23, 32)]) rfl).1]; exact hg'.base))
    (hcov_of (B := evSlot) (rest := []) rfl hg hv hA.wf ok_GV.2
      fun q hq ↦ .inl (by rwa [List.append_nil] at hq))
    ⟨hg', hm.df.trans hdf, σ2, h2, tb2, hs.of_same hsame, hown, hnw, h48, h38, hlt, h39⟩⟩

end

end ProverX64V3Clmul.Execute.SegWalk.Arith.Back.Put
