module

public import ProverX64V3Clmul.Execute.SegWalk.Arith.Back.Put.StepsT
public import ProverX64V3Clmul.Execute.SegWalk.Arith.Put.Cert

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
open ProverX64V3Clmul.Execute.SegWalk.Arith.Put (own_false own_true1 own_true2 setSlot_g
  setSlot_ownR s1_slot s1_seg_own put_s3 wordAt_of_bytes toBitVec_eq_ofNat word_eq load_word
  cellAt_written linked_eval events_block stepped_withQ stepped_same blocks_out out_pgt
  stepped_setSlot)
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


end

public section

variable [Host] {ρ : RunCfg} {k : Nat} {X : PCtx}

/-- **The new event's slot**: from `grow`, the event's 32 bytes at `evSlot`. -/
theorem grow_evSlot (hR : ρ.Ok) (hI : HIn ρ (pctx X)) (hp : Placed code k) (H : PPre X) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k X.m 8 (Out (pctx X)) (Hn X) grow (BG X) g st) :
    Eventually ρ.tr (AtB k X evSlot (BV X)) st := by
  obtain ⟨hg, hdf, σ2, h2, tb2, hs, hown, hnw, h48, h38, hlt⟩ := hA.p
  refine At2.walkE hR hp hA (Arith.Put.cut0 hR hI rfl hA.p.1 _) wG ⟨trivial, trivial⟩ ⟨fun st' hl ↦ ?_, trivial⟩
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

/-- **The event `Put(t, v)` pushed**: from the event's slot, `linked` at `s2.event (.put t v)`. -/
theorem evSlot_linked (hR : ρ.Ok) (hI : HIn ρ (pctx X)) (hp : Placed code k) (H : PPre X) (htLt : X.t < 2 ^ 32) {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k X.m 8 (Out (pctx X)) (Hn X) evSlot (BV X) g st) :
    Eventually ρ.tr (AtB k X linked (BL X)) st := by
  obtain ⟨hg, hdf, hst⟩ := hA.p
  obtain ⟨-, -, -, -, hown, hnw, h48, h38, -, -⟩ := id hst
  set E := evSlot.envAt k g st.data with hE
  have hreg := regions_rs (k := k) (B := evSlot) (rest := [(23, 32)]) rfl (g := g) (d := st.data)
  rw [hg.base, hg.sa] at hreg
  have h1 : E.regions[1]? = some (X.c.sa, 272) := by rw [hreg]; rfl
  have h2r : E.regions[2]? = some (g 23, 32) := by rw [hreg]; rfl
  have hlen64 : (s2 X).seg.events.size < 2 ^ 59 := by
    obtain ⟨σ2, h2, tb2, hs, -, -, -, -, hlt, -⟩ := id hst
    have := hs.held.disj.1 _ (mem_segRegions (events_block (s := s2 X) hlt))
    unfold NoWrap at this
    omega
  -- The event's address.
  have h23 : g 23 = g 39 + BitVec.ofNat 64 (32 * (s2 X).seg.events.size) := by
    have ha := hA.m.aliases evSym 2 0 rfl
    rw [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero, Env.base_eq h2r] at ha
    rw [← ha]
    show (mkAdd64 (.var 39) (.bin .shl .W64 (.var 38) (.lit 5))).eval E = _
    rw [eval_mkAdd64, shl5_eval (x := .var 38) (show E.vars 38 = _ from h38) (by omega)]
    rfl
  refine At2.walkE hR hp hA (by obtain ⟨σ2, h2, tb2, hs, -, -, -, -, hlt, h39⟩ := id hst; exact Arith.Put.cut_ev_of hR hI rfl hg hs hlt (by rw [h23, h39])) wV ⟨trivial, trivial⟩ ⟨fun st' hl ↦ ?_, trivial⟩
  obtain ⟨hm, -, hpc⟩ := hl
  have hnw2 : NoWrap (g 23) 32 := hA.wf.noWrap 2 _ _ h2r
  have hnwS : NoWrap X.c.sa segBytes := H.on.held.disj.1 _ List.mem_cons_self
  -- The writes: the length, the event.
  have hW := hm.sameOutside_within hA.wf (FrameAddress.edgeOk2_lim ok_VL.1)
  have hY : ∀ p, InLim E Arith.Put.limEv p → InRange (X.c.sa + 16#64) 8 p ∨ InRange (g 23) 32 p := by
    rintro p ⟨q, hq, b, sz, hb, hb1, hb2⟩
    simp only [Arith.Put.limEv, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · rw [h1] at hb
      simp only [Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      exact .inl (lim1_in H (lo := 16) (hi := 24) (by decide) hb1 hb2).1
    · rw [h2r] at hb
      simp only [Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      dsimp only at hb1 hb2
      refine .inr ?_
      rw [ProverX64V3Clmul.Runtime.inRange_iff hnw2]
      omega
  obtain ⟨wl, w0, w4, w8, w16, w24⟩ := ok_V_push
  have v0 : (Sym.var 30).eval E = BitVec.ofNat 64 X.v.c0.lane.toNat :=
    hg.v0.trans (toBitVec_eq_ofNat _)
  have v1 : (Sym.var 31).eval E = BitVec.ofNat 64 X.v.c1.lane.toNat :=
    hg.v1.trans (toBitVec_eq_ofNat _)
  have v2 : (Sym.var 32).eval E = BitVec.ofNat 64 X.v.c2.lane.toNat :=
    hg.v2.trans (toBitVec_eq_ofNat _)
  have hlen : WordAt st'.data.dmem (X.c.sa + 16#64) 8 ((s2 X).seg.events.size + 1) :=
    wordAt_of_bytes (hm.bytesAt_write (r := 1) (o := 16) (n := 8) h1 (by decide) wl) (by
      show (BinOp.apply .add .W64 (E.vars 38) (BitVec.ofNat 64 1)).toNat = _
      rw [show E.vars 38 = g 38 from rfl, h38]
      simp only [BinOp.apply, low_W64, ext_W64, BitVec.toNat_add, BitVec.toNat_ofNat]
      rw [Nat.mod_eq_of_lt (by omega)]
      omega) (by show _ < 2 ^ (8 * 8); omega)
  have hev : EventAt st'.data.dmem (g 23) (.put X.t X.v) := by
    refine ⟨?_, wordAt_of_bytes (hm.bytesAt_write (r := 2) (o := 4) (n := 4) h2r (by decide) w4)
      (by rw [tLo_eval hg.t htLt]; exact toNat_ofNat_lt (by omega)) (by show _ < 2 ^ (8 * 4); omega),
      wordAt_of_bytes (hm.bytesAt_write (r := 2) (o := 8) (n := 8) h2r (by decide) w8)
        (by rw [v0]; exact toNat_ofNat_lt (UInt64.toNat_lt_size _)) (UInt64.toNat_lt_size _),
      wordAt_of_bytes (hm.bytesAt_write (r := 2) (o := 16) (n := 8) h2r (by decide) w16)
        (by rw [v1]; exact toNat_ofNat_lt (UInt64.toNat_lt_size _)) (UInt64.toNat_lt_size _),
      wordAt_of_bytes (hm.bytesAt_write (r := 2) (o := 24) (n := 8) h2r (by decide) w24)
        (by rw [v2]; exact toNat_ofNat_lt (UInt64.toNat_lt_size _)) (UInt64.toNat_lt_size _)⟩
    have := wordAt_of_bytes (hm.bytesAt_write (r := 2) (o := 0) (n := 4) h2r (by decide) w0)
      (w := 0) rfl (by decide)
    rwa [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at this
  have hk := hm.kept_ro hA.wf
  have hstep : Stepped X bFr ((s2 X).event (.put X.t X.v)) (fun _ ↦ True) st'.data := by
    refine stepped_segW H hst (cut_rsp (B := evSlot) (rest := [(23, 32)]) rfl rfl hA hg) hk hW
      (fun σ3 h3 tb3 hs3 hq ↦ ?_) rfl ?_
    · obtain ⟨-, -, -, -, hlt, h39⟩ := hq
      have hH := hs3.held
      have hblk := events_block (s := s2 X) hlt
      have hnwB : NoWrap h3.x.events.ptr (32 * h3.x.events.cap.toNat) :=
        hH.disj.1 _ (mem_segRegions hblk)
      have h23' : g 23 = h3.x.events.ptr + BitVec.ofNat 64 (32 * (s2 X).seg.events.size) := by
        rw [h23, h39]
      have hle : 32 * (s2 X).seg.events.size + 32 ≤ 32 * h3.x.events.cap.toNat := by omega
      have hin : ∀ p, InRange (g 23) 32 p →
          InRange h3.x.events.ptr (32 * h3.x.events.cap.toNat) p :=
        fun p hp ↦ inRange_of_off hnwB hle (h23' ▸ hp)
      have hseg : ∀ p, InRange (X.c.sa + 16#64) 8 p → InRange X.c.sa segBytes p :=
        fun p hp ↦ inRange_of_off (o := 16) (k := 8) hnwS (by decide) hp
      refine ⟨fun p hp ↦ ?_, hH.event hk hlt (fun p _ h1 h2 ↦ hW p fun hy ↦ ?_) hlen
        (h23' ▸ hev), trivial⟩
      · rcases hY p hp with h | h
        · exact ⟨⟨_, List.mem_cons_self, hseg p h⟩, .inl (hseg p h)⟩
        · exact ⟨⟨_, mem_segRegions hblk, hin p h⟩, .inr (.inl ⟨_, hblk, hin p h⟩)⟩
      · rcases hY p hy with h | h
        · exact h1 h
        · exact h2 (h23' ▸ h)
    · unfold s2; rw [setSlot_ownR]; exact s1_seg_own
  have hs3 : s3 X = (s2 X).event (.put X.t X.v) := by unfold s3; rw [hown]; rfl
  have hv : GOk [] [] E (gOf [] E) := fun _ _ ↦ rfl
  have hg' : Gh X (gOf [] E) := Gh.of_gok hg hv (keys_ok (ks := []) rfl (by decide))
  refine .done _ ⟨_, hA.next (B := linked) (σ := []) (p := 2) (lim := Arith.Put.limEv) hm hpc
    ok_VL.1 (fresh2_none (by decide)) (fun q hq ↦ by cases hq)
    (bounds_ok H.mid.align (by
      rw [(base_rs (k := k) (B := linked) (rest := []) rfl).1]; exact hg'.base))
    (hcov_of (B := linked) (rest := [(23, 32)]) rfl hg hv hA.wf ok_VL.2 fun q hq ↦ ?_)
    ⟨hg', hm.df.trans hdf, ?_⟩⟩
  · simp only [evSlot, mkCut, Arith.Put.limEv, List.mem_append, List.mem_cons,
      List.not_mem_nil, or_false] at hq
    rcases hq with h | h | h
    · exact .inl (List.mem_append_left _ h)
    · exact .inl (List.mem_append_right _ (by rw [h]; exact List.mem_singleton_self _))
    · subst h
      exact .inr ⟨by decide, by decide, by decide⟩
  · rw [hs3]
    exact stepped_withQ hstep fun _ _ ↦ ⟨hnw, h48⟩

end

end ProverX64V3Clmul.Execute.SegWalk.Arith.Back.Put
