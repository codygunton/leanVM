module

public import ProverX64V3Clmul.Execute.SegWalk.Arith.Back.Put.Store
public import ProverX64V3Clmul.Execute.SegWalk.Arith.Put.Cert
public import ProverX64V3Clmul.Execute.SegWalk.Put.Model
public import ProverX64V3Clmul.Execute.SegWalk.Arith.Put.Count

/-!
# `walk::<Segment>`'s `Xor`/`Mul` handler (x86-64), `back`'s `put`: the store's tests

`cell_next`: from the slot's cell, not written: the value stored (`stored`, the model's `s2`);
written with another word: the segment gives up (`abandoned`, `put_conflict`); written with the
same word: the cell left as it is (`put_same`); both to `exit`, `put` done.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Arith.Back.Put

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegmentsSegment (code)
open ProverX64V3Clmul.Execute.SegWalk.FrameAddress (Out NoH toNat_ofNat_lt)
open ProverX64V3Clmul.Execute.SegWalk.Arith.Put (PCtx PPre pctx Gh Stepped s0 s1 s2 cx newCell
  base_rs regions_rs cut_rsp lim1_in stepped_write)
open ProverX64V3Clmul.Execute.SegWalk.Arith.Put (own_false own_true1 own_true2 setSlot_g
  setSlot_ownR s1_slot s1_seg_own put_s3 wordAt_of_bytes toBitVec_eq_ofNat word_eq load_word
  cellAt_written linked_eval events_block stepped_withQ stepped_same blocks_out out_pgt
  stepped_setSlot)
open ProverAsm.Model.Segments (SegMem)
open ProverAsm.Model.Hints (GPow)

public section

variable [Host] {ρ : RunCfg} {k : Nat} {X : PCtx}



/-- **The store's tests**: from the slot's cell, not written: the cell stored (`stored`); written,
`put` done (`exit`): another word abandons the segment, the same word leaves it. -/
theorem cell_next (hR : ρ.Ok) (hI : HIn ρ (pctx X)) (hp : Placed code k) (H : PPre X) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k X.m 8 (Out (pctx X)) (Hn X) cell (BC X) g st) :
    Eventually ρ.tr
      (fun st' ↦ AtB k X stored (BT X) st' ∨ AtB k X exit (BX X) st') st := by
  obtain ⟨hg, hdf, hst⟩ := hA.p
  obtain ⟨σ2, h2, tb2, hs, hcell, hplace, hfl⟩ := id hst
  set E := cell.envAt k g st.data with hE
  have hreg := regions_rs (k := k) (B := cell) (rest := [(22, 32)]) rfl (g := g) (d := st.data)
  rw [hg.base, hg.sa] at hreg
  have hr1 : E.regions[1]? = some (X.c.sa, 272) := by rw [hreg]; rfl
  have hr2 : E.regions[2]? = some (g 22, 32) := by rw [hreg]; rfl
  have b2 : E.base 2 = g 22 := Env.base_eq hr2
  have hrsp : rspOf st.data = X.c.R := cut_rsp (B := cell) (rest := [(22, 32)]) rfl rfl hA hg
  have hown1 := s1_seg_own (X := X)
  have hnwS : NoWrap X.c.sa segBytes := H.on.held.disj.1 _ List.mem_cons_self
  -- The cell's words as the code loads them, the value's lanes.
  have l0 : (Sym.load 2 0 8).eval E = BitVec.ofNat 64 (cx X).word.c0.lane.toNat :=
    load_word b2 (by rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]; exact hcell.c0)
  have l8 : (Sym.load 2 8 8).eval E = BitVec.ofNat 64 (cx X).word.c1.lane.toNat :=
    load_word b2 hcell.c1
  have l16 : (Sym.load 2 16 8).eval E = BitVec.ofNat 64 (cx X).word.c2.lane.toNat :=
    load_word b2 hcell.c2
  have l28 : (Sym.load 2 28 1).eval E = BitVec.ofNat 64 (stateCode (cx X).state) :=
    load_word b2 hcell.state
  have v0 : (Sym.var 30).eval E = BitVec.ofNat 64 X.v.c0.lane.toNat :=
    hg.v0.trans (toBitVec_eq_ofNat _)
  have v1 : (Sym.var 31).eval E = BitVec.ofNat 64 X.v.c1.lane.toNat :=
    hg.v1.trans (toBitVec_eq_ofNat _)
  have v2 : (Sym.var 32).eval E = BitVec.ofNat 64 X.v.c2.lane.toNat :=
    hg.v2.trans (toBitVec_eq_ofNat _)
  -- The tests.
  have e0 : (SBool.cmp .eq .W64 (.load 2 0 8) (.var 30)).not.eval E =
      !decide ((cx X).word.c0.lane.toNat = X.v.c0.lane.toNat) := by
    show (!CmpOp.apply .eq .W64 ((Sym.load 2 0 8).eval E) ((Sym.var 30).eval E)) = _
    rw [l0, v0, Arith.Put.eq64 (UInt64.toNat_lt_size _) (UInt64.toNat_lt_size _)]
  have e1 : (SBool.cmp .eq .W64 (.load 2 8 8) (.var 31)).not.eval E =
      !decide ((cx X).word.c1.lane.toNat = X.v.c1.lane.toNat) := by
    show (!CmpOp.apply .eq .W64 ((Sym.load 2 8 8).eval E) ((Sym.var 31).eval E)) = _
    rw [l8, v1, Arith.Put.eq64 (UInt64.toNat_lt_size _) (UInt64.toNat_lt_size _)]
  have e2 : (SBool.cmp .eq .W64 (.load 2 16 8) (.var 32)).eval E =
      decide ((cx X).word.c2.lane.toNat = X.v.c2.lane.toNat) := by
    show CmpOp.apply .eq .W64 ((Sym.load 2 16 8).eval E) ((Sym.var 32).eval E) = _
    rw [l16, v2, Arith.Put.eq64 (UInt64.toNat_lt_size _) (UInt64.toNat_lt_size _)]
  have eS : (SBool.cmp .eq .W8 (.un (.zext .W8) .W32 (.load 2 28 1)) (.lit 2)).not.eval E =
      !decide ((cx X).state = .written) := by
    show (!CmpOp.apply .eq .W8 (UnOp.apply (.zext .W8) .W32 ((Sym.load 2 28 1).eval E))
      (BitVec.ofNat 64 2)) = _
    rw [l28]
    generalize (cx X).state = cs
    cases cs <;> decide
  have zS : (Sym.un (.zext .W8) .W32 (.load 2 28 1)).eval E =
      BitVec.ofNat 64 (stateCode (cx X).state) := by
    show UnOp.apply (.zext .W8) .W32 ((Sym.load 2 28 1).eval E) = _
    rw [l28]
    generalize (cx X).state = cs
    cases cs <;> decide
  have written : ∀ b : Bool, (!decide ((cx X).state = .written)) = b → b = false →
      (cx X).state = .written := fun b h hb ↦ by subst hb; simpa using h
  have lane_ne : ∀ {a b : Nat}, (!decide (a = b)) = true → a ≠ b := fun h ↦ by simpa using h
  have lane_eq : ∀ {a b : Nat}, (!decide (a = b)) = false → a = b := fun h ↦ by simpa using h
  have hk0 : ∀ {S : SState} {st' : MachineState}, Match E S st'.data →
      Kept st.data.dmem st'.data.dmem := fun hm ↦ hm.kept_ro hA.wf
  -- The edges to `exit`: the dirty ranges, `dirtyRs` and `abandoned`, covered.
  have hLx : ∀ q ∈ cell.dirty ++ Arith.Put.limAb, q ∈ dirtyRs ++ Arith.Put.limAb ∨
      (q.1 ≠ 0 ∧ q.1 ∉ cell.ro ∧ q.2.2 ≤ sizeAt cell.toCut q.1) := by
    intro q hq
    simp only [cell, mkCut, List.mem_append] at hq
    rcases hq with (h | h) | h
    · exact .inl (List.mem_append_left _ h)
    · simp only [cellDirty, List.mem_singleton] at h
      subst h
      exact .inr ⟨by decide, by decide, by decide⟩
    · exact .inl (List.mem_append_right _ h)
  -- Another word: the segment gives up.
  have abandon : ∀ {S : SState} {st' : MachineState}, Match E S st'.data →
      st'.pc = Host.addrOf (k + exit.i) → edgeOk2 [] cell exit 2 S Arith.Put.limAb = true →
      (∀ i < 1, findWrite 1 (264 + i) S.mem = some (.lit 1, i)) →
      (cx X).state = .written → (cx X).word ≠ X.v → AtB k X exit (BX X) st' := by
    intro S st' hm hpc hok hab hwr hne
    have hk := hk0 hm
    have hW := hm.sameOutside_within hA.wf (FrameAddress.edgeOk2_lim hok)
    have hw : SameOutside st.data.dmem st'.data.dmem (InRange (X.c.sa + 264#64) 1) :=
      fun p hp ↦ hW p fun ⟨q, hq, b, sz, hb, h1, h2⟩ ↦ hp (by
        simp only [Arith.Put.limAb, List.mem_singleton] at hq
        subst hq
        rw [hr1] at hb
        simp only [Option.some.injEq, Prod.mk.injEq] at hb
        obtain ⟨rfl, rfl⟩ := hb
        dsimp only at h1 h2
        exact (lim1_in H (lo := 264) (hi := 265) (by decide) h1 h2).1)
    have h1b : st'.data.dmem.get? (X.c.sa + 264#64) = some 1 := by
      have hb := hm.bytesAt_write (r := 1) (o := 264) (n := 1) (v := .lit 1) hr1 (by decide) hab
      have := hb 0 (by simp)
      rw [show BitVec.ofNat 64 264 = 264#64 from rfl, show BitVec.ofNat 64 0 = 0#64 from rfl,
        BitVec.add_zero] at this
      rw [this]
      simp only [List.range_one, List.map_cons, List.map_nil, List.getElem_cons_zero, Sym.eval]
      rfl
    have hstep : Stepped X bFr (s1 X).abandon (fun _ ↦ True) st'.data :=
      stepped_write H (stepped_withQ hst fun _ _ ↦ trivial) hrsp hk hw
        (fun p hp ↦ by
          have hseg : InRange X.c.sa segBytes p :=
            inRange_of_off (o := 264) (k := 1) hnwS (by decide) hp
          exact ⟨.inl hseg, fun hf ↦ absurd hseg
            (ProverX64V3Clmul.KeccakGkr.not_inRange_of_apart' H.frame.noWrap
              (H.on.held.disj.1 _ List.mem_cons_self) (H.frame.seg _ List.mem_cons_self) hf)⟩)
        (fun _ _ _ hs _ ↦ ⟨hs.held.abandon hk hw h1b, trivial⟩) rfl hown1
    have hput : X.s.put X.t X.v = (s1 X).abandon :=
      SegMem.put_conflict X.s X.t X.v s1_slot hwr hne
    have hv : GOk [] [] E (gOf [] E) := fun _ _ ↦ rfl
    have hg' : Gh X (gOf [] E) := Gh.of_gok hg hv (keys_ok (ks := []) rfl (by decide))
    exact ⟨_, hA.next (B := exit) (σ := []) (p := 2) (lim := Arith.Put.limAb) hm hpc hok
      (fresh2_none (by decide)) (fun q hq ↦ by cases hq)
      (bounds_ok H.mid.align (by
        rw [(base_rs (k := k) (B := exit) (rest := []) rfl).1]; exact hg'.base))
      (hcov_of (B := exit) (rest := [(22, 32)]) rfl hg hv hA.wf ok_CX1.2 hLx)
      ⟨hg', hm.df.trans hdf, by rw [hput]; exact hstep⟩⟩
  refine At2.walkE hR hp hA (by obtain ⟨hg, -, _, _, _, hs, -, hpl, -⟩ := hA.p; exact Arith.Put.cut_cell_of hR hI rfl hg hs hpl) wC ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩
    ⟨fun st' hl ↦ ?_, fun st' hl ↦ ?_, fun st' hl ↦ ?_, fun st' hl ↦ ?_, fun st' hl ↦ ?_,
      trivial⟩
  · -- not written: the store
    obtain ⟨hm, hc, hpc⟩ := hl
    have c1 := hc.1
    dsimp only at c1
    rw [eS] at c1
    have hnw : (cx X).state ≠ .written := by simpa using c1
    have hk := hk0 hm
    set g' := gOf (σT wC.S0) E with hg'def
    have hv : GOk (σT wC.S0) [] E g' := fun _ _ ↦ rfl
    have hg' : Gh X g' := Gh.of_gok hg hv (keys_ok (ks := [48]) rfl (by decide))
    have h48 : g' 48 = BitVec.ofNat 64 (stateCode (cx X).state) := by
      show (Arith.Put.rg wC.S0 .r13).eval E = _
      rw [ok_C_r13]
      exact zS
    have hW := hm.sameOutside_within hA.wf (FrameAddress.edgeOk2_lim ok_CT.1)
    have hw : SameOutside st.data.dmem st'.data.dmem (InRange (g 22) 32) :=
      fun p hp ↦ hW p fun ⟨q, hq, b, sz, hb, h1, h2⟩ ↦ hp (by
        simp only [cellDirty, List.mem_singleton] at hq
        subst hq
        rw [hr2] at hb
        simp only [Option.some.injEq, Prod.mk.injEq] at hb
        obtain ⟨rfl, rfl⟩ := hb
        dsimp only at h1 h2
        have hnw2 := hA.wf.noWrap 2 _ _ hr2
        rw [ProverX64V3Clmul.Runtime.inRange_iff hnw2]
        omega)
    obtain ⟨s0b, s8b, s16b, s28b⟩ := ok_C_store
    have w0 : WordAt st'.data.dmem (g 22) 8 X.v.c0.lane.toNat := by
      have := wordAt_of_bytes (hm.bytesAt_write (r := 2) (o := 0) (n := 8) hr2 (by decide) s0b)
        (by rw [v0]; exact toNat_ofNat_lt (UInt64.toNat_lt_size _)) (UInt64.toNat_lt_size _)
      rwa [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at this
    have w1 : WordAt st'.data.dmem (g 22 + 8#64) 8 X.v.c1.lane.toNat :=
      wordAt_of_bytes (hm.bytesAt_write (r := 2) (o := 8) (n := 8) hr2 (by decide) s8b)
        (by rw [v1]; exact toNat_ofNat_lt (UInt64.toNat_lt_size _)) (UInt64.toNat_lt_size _)
    have w2 : WordAt st'.data.dmem (g 22 + 16#64) 8 X.v.c2.lane.toNat :=
      wordAt_of_bytes (hm.bytesAt_write (r := 2) (o := 16) (n := 8) hr2 (by decide) s16b)
        (by rw [v2]; exact toNat_ofNat_lt (UInt64.toNat_lt_size _)) (UInt64.toNat_lt_size _)
    have ws : WordAt st'.data.dmem (g 22 + 28#64) 1 2 :=
      wordAt_of_bytes (hm.bytesAt_write (r := 2) (o := 28) (n := 1) hr2 (by decide) s28b) rfl
        (by decide)
    have wc : AgreeAt st.data.dmem st'.data.dmem (g 22 + 24#64) 4 := fun i hi ↦ by
      have := hm.mem 2 (g 22) 32 hr2 (24 + i) (by omega)
      simp only [memByte, ok_C_count i hi] at this
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact this
    have hstep : Stepped X bFr (s2 X) (fun _ ↦ True) st'.data :=
      stepped_setSlot H hst hrsp hk hw (cellAt_written hcell w0 w1 w2 wc ws)
        (fun _ hq ↦ hq.2.1) hown1
    refine .done _ (.inl ⟨g', hA.next (B := stored) (σ := σT wC.S0) (p := 2) (lim := cellDirty)
      hm hpc ok_CT.1 (fresh2_none (by decide)) (fun q hq ↦ by cases hq)
      (bounds_ok H.mid.align (by
        rw [(base_rs (k := k) (B := stored) (rest := []) rfl).1]; exact hg'.base))
      (hcov_of (B := stored) (rest := [(22, 32)]) rfl hg hv hA.wf ok_CT.2 fun q hq ↦ ?_)
      ⟨hg', hm.df.trans hdf, stepped_withQ hstep fun _ _ ↦ ⟨hnw, h48, hfl⟩⟩⟩)
    simp only [cell, mkCut, List.mem_append] at hq
    rcases hq with (h | h) | h
    · exact .inl h
    · simp only [cellDirty, List.mem_singleton] at h
      subst h
      exact .inr ⟨by decide, by decide, by decide⟩
    · simp only [cellDirty, List.mem_singleton] at h
      subst h
      exact .inr ⟨by decide, by decide, by decide⟩
  · -- written, lane 0 another
    obtain ⟨hm, hc, hpc⟩ := hl
    have c1 := hc.1; have c2 := hc.2.1
    dsimp only at c1 c2
    rw [e0] at c1; rw [eS] at c2
    exact .done _ (.inr (abandon hm hpc ok_CX1.1 ok_C_ab.1 (written _ c2 rfl)
      fun h ↦ lane_ne c1 (by rw [h])))
  · -- written, lane 1 another
    obtain ⟨hm, hc, hpc⟩ := hl
    have c1 := hc.1; have c3 := hc.2.2.1
    dsimp only at c1 c3
    rw [e1] at c1; rw [eS] at c3
    exact .done _ (.inr (abandon hm hpc ok_CX2 ok_C_ab.2.1 (written _ c3 rfl)
      fun h ↦ lane_ne c1 (by rw [h])))
  · -- written, the same word
    obtain ⟨hm, hc, hpc⟩ := hl
    have c1 := hc.1; have c2 := hc.2.1; have c3 := hc.2.2.1; have c4 := hc.2.2.2.1
    dsimp only at c1 c2 c3 c4
    rw [e2] at c1; rw [e1] at c2; rw [e0] at c3; rw [eS] at c4
    have hk := hk0 hm
    have heq : (cx X).word = X.v := word_eq (lane_eq c3) (lane_eq c2) (by simpa using c1)
    have hsame : ∀ p, st'.data.dmem.get? p = st.data.dmem.get? p := fun p ↦
      hm.sameOutside_within hA.wf (FrameAddress.edgeOk2_lim ok_CX3) p
        fun ⟨_, hq, _⟩ ↦ by cases hq
    have hstep : Stepped X bFr ((s1 X).setSlot X.t (cx X)) (fun _ ↦ True) st'.data :=
      stepped_setSlot H hst hrsp hk (fun p _ ↦ hsame p)
        (CellAt.agree hcell (AgreeAt.of_inRange fun p _ ↦ hsame p)) (fun _ hq ↦ hq.2.1) hown1
    have hput : X.s.put X.t X.v = (s1 X).setSlot X.t (cx X) :=
      SegMem.put_same X.s X.t X.v s1_slot (written _ c4 rfl) heq
    have hv : GOk [] [] E (gOf [] E) := fun _ _ ↦ rfl
    have hg' : Gh X (gOf [] E) := Gh.of_gok hg hv (keys_ok (ks := []) rfl (by decide))
    exact .done _ (.inr ⟨_, hA.next (B := exit) (σ := []) (p := 2) (lim := []) hm hpc ok_CX3
      (fresh2_none (by decide)) (fun q hq ↦ by cases hq)
      (bounds_ok H.mid.align (by
        rw [(base_rs (k := k) (B := exit) (rest := []) rfl).1]; exact hg'.base))
      (hcov_of (B := exit) (rest := [(22, 32)]) rfl hg hv hA.wf ok_CX1.2
        fun q hq ↦ hLx q (by rw [List.append_nil] at hq; exact List.mem_append_left _ hq))
      ⟨hg', hm.df.trans hdf, by rw [hput]; exact hstep⟩⟩)
  · -- written, lane 2 another
    obtain ⟨hm, hc, hpc⟩ := hl
    have c1 := hc.1; have c4 := hc.2.2.2.1
    dsimp only at c1 c4
    rw [e2] at c1; rw [eS] at c4
    exact .done _ (.inr (abandon hm hpc ok_CX4 ok_C_ab.2.2 (written _ c4 rfl)
      fun h ↦ by rw [h] at c1; simp at c1))

end

end ProverX64V3Clmul.Execute.SegWalk.Arith.Back.Put
