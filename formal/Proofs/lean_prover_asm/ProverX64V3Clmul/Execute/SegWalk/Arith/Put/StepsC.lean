module

public import ProverX64V3Clmul.Execute.SegWalk.Arith.Put.Store
import ProverX64V3Clmul.Execute.SegWalk.Callee.ReadK.SetOver

/-!
# `walk::<Segment>`'s `Xor`/`Mul` handler (x86-64), `put`: the store's tests

From the slot's cell (`cell`): not written, the value stored (`store_leaf`, to `stored`); written,
another word, the flag `abandoned` set (`conflict_leaf`, to `exit`); written, the same word, the
machine left (`same_leaf`, to `exit`).
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Arith.Put

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegmentsSegment (code)
open ProverX64V3Clmul.Execute.SegWalk.FrameAddress (Out NoH)
open ProverAsm.Model.Segments (SegMem)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Execute (Cell)
open ProverAsm.Runtime.LibcWitness (wordAt_of_write)

public section

variable [Host] {k : Nat} {X : PCtx}

omit [Host] in
theorem s1_seg_own : (s1 X).seg.own = X.s.seg.own :=
  (ProverAsm.Model.Segments.SegMem.keeps_slot (s0 X) X.t).1

omit [Host] in
/-- The slot's machine keeps the own ranges. -/
theorem s1_own : (s1 X).own = X.s.own := by
  funext c
  unfold SegMem.own
  rw [s1_seg_own]

omit [Host] in
theorem s1_slot : (s0 X).slot X.t = (cx X, s1 X) := rfl

omit [Host] in
theorem setSlot_g (s : SegMem GPow) (c : Nat) (x : Cell) : (s.setSlot c x).mem.g = s.mem.g := by
  unfold SegMem.setSlot; split <;> rfl

omit [Host] in
/-- The not-own flag across ghosts that keep RBP's. -/
theorem Flag.of_eq {g g' : Nat → BitVec 64} (h : Flag X g) (he : g' 34 = g 34) : Flag X g' := by
  unfold Flag at *; rw [he]; exact h

/-- The cell's region at `cell`, and its writes' bytes. -/
theorem cell_regions {g : Nat → BitVec 64} (hg : Gh X g) {d : MachineData} :
    (cell.envAt k g d).regions = [(X.c.R - 8#64, 2808), (X.c.sa, 272), (g 22, 32)] :=
  regions_eq (B := cell) (rest := [(22, 32)]) rfl hg

/-- **The frame across a leaf from `cell`**: a byte of `cell`'s dirty ranges or the leaf's writes
`lim` is one of the target's dirty ranges, or (the slot's cell, born) the callees' outer memory
or not data memory at the entry. -/
theorem cell_cov {B : Cut2} {σ : List (Nat × Sym)} {L lim : List (Nat × Nat × Nat)}
    (hcL : L.all (covered σ [] cell B) = true) {g : Nat → BitVec 64} {st : MachineState}
    {P : (Nat → BitVec 64) → MachineData → Prop}
    (hA : At2 k X.m 8 (Out (pctx X)) NoH cell P g st) {d' : MachineData}
    (hsplit : ∀ a, InLim (cell.envAt k g st.data) (cell.dirty ++ lim) a →
      InLim (cell.envAt k g st.data) L a ∨ InLim (cell.envAt k g st.data) cellDirty a) :
    ∀ a, InLim (cell.envAt k g st.data) (cell.dirty ++ lim) a ∨ NoH g a →
      InLim (B.envAt k (gOf σ (cell.envAt k g st.data)) d') B.dirty a ∨
        NoH (gOf σ (cell.envAt k g st.data)) a ∨ Out (pctx X) a ∨ Unm X.m a := by
  rintro a (ha | ha)
  · rcases hsplit a ha with h | ⟨q, hq, b, sz, hb, h1, h2⟩
    · exact .inl (covered_all (σ := σ) (ex := []) (fun _ _ ↦ rfl) hcL h)
    · simp only [cellDirty, List.mem_singleton] at hq
      subst hq
      have hb' := hb
      rw [regions_rs (k := k) (B := cell) (rest := [(22, 32)]) rfl] at hb'
      simp only [List.map_cons, List.map_nil, List.getElem?_cons_succ, List.getElem?_cons_zero,
        Option.some.injEq, Prod.mk.injEq] at hb'
      obtain ⟨-, rfl⟩ := hb'
      exact .inr (.inr (born_out hA (r := 2) (by decide) hb (by omega) h2))
  · exact ha.elim

/-- A byte of the cut's range `(2, 0, 32)`: the slot's cell. -/
theorem cell_lim {g : Nat → BitVec 64} (hg : Gh X g) {d : MachineData}
    (hnw : NoWrap (g 22) 32) {p : BitVec 64} (h : InLim (cell.envAt k g d) cellDirty p) :
    InRange (g 22) 32 p := by
  have := inLim_range (r := 2) (lo := 0) (hi := 32) (sz := 32)
    (by rw [cell_regions hg]; rfl) hnw le_rfl h
  rwa [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at this

/-- A byte of the cut's range `(1, 264, 265)`: the flag `abandoned`. -/
theorem ab_lim {g : Nat → BitVec 64} (hg : Gh X g) (H : PPre X) {d : MachineData} {p : BitVec 64}
    (h : InLim (cell.envAt k g d) limAb p) : InRange (X.c.sa + 264#64) 1 p :=
  inLim_range (r := 1) (lo := 264) (hi := 265) (sz := 272)
    (by rw [cell_regions hg]; rfl) (H.on.held.disj.1 _ List.mem_cons_self) (by decide) h

/-- **Not written: the value stored**, a leaf of `wC` at `stored`. -/
theorem store_leaf (H : PPre X) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k X.m 8 (Out (pctx X)) NoH cell (PC X) g st) (hw : (cx X).state ≠ .written)
    {st' : MachineState} (hm : Match (cell.envAt k g st.data) wC.S0 st'.data)
    (hpc : st'.pc = Host.addrOf (k + 9232)) : AtP k X stored (PT X) st' := by
  obtain ⟨hg, hdf, σ2, h2, tb2, hs, hcell, hplace, hflag⟩ := hA.p
  have hreg := cell_regions (k := k) hg (d := st.data)
  have hb2 : (cell.envAt k g st.data).regions[2]? = some (g 22, 32) := by rw [hreg]; rfl
  obtain ⟨r, hr, hrin⟩ := slot_in hs.held hplace
  have hnwr : NoWrap r.1 r.2 := hs.held.disj.1 r hr
  have hnw22 : NoWrap (g 22) 32 := hA.wf.noWrap 2 (g 22) 32 hb2
  have hk : Kept st.data.dmem st'.data.dmem := hm.kept_ro hA.wf
  -- The walk wrote the cell alone.
  have hwY : SameOutside st.data.dmem st'.data.dmem (InRange (g 22) 32) := fun p hp ↦
    hm.sameOutside_within hA.wf (FrameAddress.edgeOk2_lim ok_CT.1) p fun h ↦ hp (cell_lim hg hnw22 h)
  -- The new cell.
  have hE : (cell.envAt k g st.data).vars = g := rfl
  have hv : ∀ (j : Nat) (x : UInt64), g j = x.toBitVec →
      ((Sym.var j).eval (cell.envAt k g st.data)).toNat % 256 ^ 8 = x.toNat := fun j x h ↦ by
    show (g j).toNat % 2 ^ 64 = x.toBitVec.toNat
    rw [h]
    exact Nat.mod_eq_of_lt x.toBitVec.isLt
  have hnc : CellAt st'.data.dmem (g 22) (newCell X) := by
    obtain ⟨c0, c1, c2, c3⟩ := ok_C_store
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · have := wordAt_of_write hm hb2 (o := 0) (n := 8) (by decide) c0 (hv 30 _ hg.v0)
      rwa [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at this
    · exact wordAt_of_write hm hb2 (o := 8) (n := 8) (by decide) c1 (hv 31 _ hg.v1)
    · exact wordAt_of_write hm hb2 (o := 16) (n := 8) (by decide) c2 (hv 32 _ hg.v2)
    · refine wAgree hcell.count fun i hi ↦ ?_
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, hm.mem 2 (g 22) 32 hb2 (24 + i) (by omega)]
      unfold memByte
      rw [ok_C_keep i hi]
      rfl
    · exact wordAt_of_write hm hb2 (o := 28) (n := 1) (by decide) c3 rfl
  have hstep : Stepped X putFr (s2 X) (fun _ ↦ (cx X).state ≠ .written ∧
      gOf (σT wC.S0) (cell.envAt k g st.data) 48 = BitVec.ofNat 64 (stateCode (cx X).state) ∧
      Flag X (gOf (σT wC.S0) (cell.envAt k g st.data))) st'.data := by
    refine stepped_write' H (Q := fun h ↦ h = h2) ⟨σ2, h2, tb2, hs, rfl⟩
      (cut_rsp (B := cell) (rest := [(22, 32)]) rfl rfl hA hg) hk hwY ?_ (setSlot_g _ _ _)
      s1_seg_own
    rintro σ3 h3 tb3 hs3 rfl
    refine ⟨fun p hp ↦ .inl ?_, fun p hp ↦ hs3.held.notOwned p ⟨r, hr, hrin p hp⟩,
      fun l hl i hi hp ↦ hs3.held.got r hr l hl i hi (hrin _ hp), ?_⟩
    · rcases hplace with ⟨ho, he, hlt⟩ | ⟨-, i, hi, hf, -, he⟩
      · refine .inr (.inr ⟨X.t, hlt, ?_, he ▸ hp⟩)
        have : (s1 X).own X.t = true := by rw [s1_own]; exact ho
        exact this
      · obtain ⟨b, hb, o, ho32, hbo⟩ := overCell_in hs3.held hi hf
        refine .inr (.inl ⟨b, hb, ?_⟩)
        rw [he, hbo] at hp
        exact inRange_sub (hs3.held.disj.1 _ (mem_segRegions hb)) ho32 hp
    have hQ : (cx X).state ≠ .written ∧
        gOf (σT wC.S0) (cell.envAt k g st.data) 48 = BitVec.ofNat 64 (stateCode (cx X).state) ∧
        Flag X (gOf (σT wC.S0) (cell.envAt k g st.data)) := by
      refine ⟨hw, ?_, hflag.of_eq rfl⟩
      show (rg wC.S0 .r12).eval _ = _
      rw [ok_C_r12]
      exact stateReg_eval (Env.base_eq hb2) hcell
    rcases hplace with ⟨ho, he, hlt⟩ | ⟨ho, i, hi, hf, hkey, he⟩
    · refine ⟨h3, rfl, fun _ h ↦ h, ?_, hQ⟩
      rw [he] at hnc
      exact hs3.held.setOwn hk (by rw [s1_own]; exact ho) hlt
        (fun p _ hp ↦ hwY p (by rw [he]; exact hp)) hnc
    · refine ⟨h3.setOver i (newCell X), rfl, fun _ h ↦ h, ?_, hQ⟩
      rw [he] at hnc hwY
      exact hs3.held.setOver hk (by rw [s1_own]; exact ho) hi hf hkey
        (fun p _ hp ↦ hwY p hp) hnc
  have hg' : Gh X (gOf (σT wC.S0) (cell.envAt k g st.data)) :=
    hg.over (lookup_none (ks := [48]) rfl (by simp [keptGh]))
  exact ⟨_, at2_nextO (B := stored) (P' := PT X) (H' := NoH) hA hm hpc ok_CT.1
    (fresh2_none (by decide)) (fun q hq ↦ by cases hq)
    (bounds_ok H.mid.align (by
      rw [(base_rs (k := k) (B := stored) (rest := []) rfl).1]; exact hg'.base))
    (cell_cov (L := dirtyRs) ok_CT.2 hA fun a ha ↦ by
      rcases inLim_append.1 ha with h | h
      · rcases inLim_append.1 h with h | h
        · exact .inl h
        · exact .inr h
      · exact .inr h)
    ⟨hg', hm.df.trans hdf, hstep⟩⟩

/-- **Written, another word: the segment gives up**, a leaf of `wC` at `exit`. -/
theorem conflict_leaf (H : PPre X) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k X.m 8 (Out (pctx X)) NoH cell (PC X) g st) (hw : (cx X).state = .written)
    (hne : (cx X).word ≠ X.v) {S : SState} (hok : edgeOk2 [] cell exit 2 S limAb = true)
    (hab : ∀ i < 1, findWrite 1 (264 + i) S.mem = some (.lit 1, i))
    {st' : MachineState} (hm : Match (cell.envAt k g st.data) S st'.data)
    (hpc : st'.pc = Host.addrOf (k + 9257)) : AtP k X exit (PX X) st' := by
  obtain ⟨hg, hdf, σ2, h2, tb2, hs, -, -, -⟩ := hA.p
  have hreg := cell_regions (k := k) hg (d := st.data)
  have hb1 : (cell.envAt k g st.data).regions[1]? = some (X.c.sa, 272) := by rw [hreg]; rfl
  have hk : Kept st.data.dmem st'.data.dmem := hm.kept_ro hA.wf
  have hwY : SameOutside st.data.dmem st'.data.dmem (InRange (X.c.sa + 264#64) 1) := fun p hp ↦
    hm.sameOutside_within hA.wf (FrameAddress.edgeOk2_lim hok) p fun h ↦ hp (ab_lim hg H h)
  have h1 : st'.data.dmem.get? (X.c.sa + 264#64) = some 1 := by
    have h := hm.bytesAt_write hb1 (o := 264) (n := 1) (by decide) hab 0 (by simp)
    rw [BitVec.add_zero] at h
    rw [h]
    simp only [List.getElem_map, List.getElem_range, Sym.eval]
    decide
  have hnwS : NoWrap X.c.sa segBytes := H.on.held.disj.1 _ List.mem_cons_self
  have hput : X.s.put X.t X.v = (s1 X).abandon :=
    ProverAsm.Model.Segments.SegMem.put_conflict X.s X.t X.v s1_slot hw hne
  have hstep : Stepped X putFr (X.s.put X.t X.v) (fun _ ↦ True) st'.data := by
    rw [hput]
    refine stepped_write H (Q := fun _ ↦ True) ⟨σ2, h2, tb2, hs, trivial⟩
      (cut_rsp (B := cell) (rest := [(22, 32)]) rfl rfl hA hg) hk hwY
      (fun p hp ↦ ⟨.inl (inRange_of_off hnwS (o := 264) (k := 1) (by decide) hp), fun hf ↦
        absurd (inRange_of_off hnwS (o := 264) (k := 1) (by decide) hp)
          (ProverX64V3Clmul.KeccakGkr.not_inRange_of_apart' H.frame.noWrap hnwS
            (H.frame.seg _ List.mem_cons_self) hf)⟩)
      (fun σ3 h3 tb3 hs3 _ ↦ ⟨hs3.held.abandon hk hwY h1, trivial⟩) rfl s1_seg_own
  have hg' : Gh X (gOf [] (cell.envAt k g st.data)) := hg.over (lookup_none (ks := []) rfl (by simp))
  exact ⟨_, at2_nextO (B := exit) (P' := PX X) (H' := NoH) hA hm hpc hok
    (fresh2_none (by decide)) (fun q hq ↦ by cases hq)
    (bounds_ok H.mid.align (by
      rw [(base_rs (k := k) (B := exit) (rest := []) rfl).1]; exact hg'.base))
    (cell_cov (L := dirtyRs ++ limAb) ok_CX1.2 hA fun a ha ↦ by
      rcases inLim_append.1 ha with h | h
      · rcases inLim_append.1 h with h | h
        · exact .inl (inLim_append.2 (.inl h))
        · exact .inr h
      · exact .inl (inLim_append.2 (.inr h)))
    ⟨hg', hm.df.trans hdf, hstep⟩⟩

/-- **Written, the same word: the machine left**, a leaf of `wC` at `exit`. -/
theorem same_leaf (H : PPre X) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k X.m 8 (Out (pctx X)) NoH cell (PC X) g st) (hw : (cx X).state = .written)
    (heq : (cx X).word = X.v) {st' : MachineState}
    (hm : Match (cell.envAt k g st.data) wC.S3 st'.data)
    (hpc : st'.pc = Host.addrOf (k + 9257)) : AtP k X exit (PX X) st' := by
  obtain ⟨hg, hdf, σ2, h2, tb2, hs, -, -, -⟩ := hA.p
  have hk : Kept st.data.dmem st'.data.dmem := hm.kept_ro hA.wf
  have hput : X.s.put X.t X.v = s1 X :=
    ProverAsm.Model.Segments.SegMem.put_same' s1_slot hw heq
  have hstep : Stepped X putFr (X.s.put X.t X.v) (fun _ ↦ True) st'.data := by
    rw [hput]
    exact stepped_keep H (Q := fun _ ↦ True) ⟨σ2, h2, tb2, hs, trivial⟩
      (cut_rsp (B := cell) (rest := [(22, 32)]) rfl rfl hA hg) hk
      (same_of_nil hA.wf hm (FrameAddress.edgeOk2_lim ok_CX3)) s1_seg_own fun _ _ ↦ trivial
  have hg' : Gh X (gOf [] (cell.envAt k g st.data)) := hg.over (lookup_none (ks := []) rfl (by simp))
  exact ⟨_, at2_nextO (B := exit) (P' := PX X) (H' := NoH) hA hm hpc ok_CX3
    (fresh2_none (by decide)) (fun q hq ↦ by cases hq)
    (bounds_ok H.mid.align (by
      rw [(base_rs (k := k) (B := exit) (rest := []) rfl).1]; exact hg'.base))
    (cell_cov (L := dirtyRs ++ limAb) ok_CX1.2 hA fun a ha ↦ by
      rw [List.append_nil] at ha
      rcases inLim_append.1 ha with h | h
      · exact .inl (inLim_append.2 (.inl h))
      · exact .inr h)
    ⟨hg', hm.df.trans hdf, hstep⟩⟩

/-- **The store's tests**: from the slot's cell, not written: the cell stored (`stored`); written,
`put` done (`exit`): another word abandons the segment, the same word leaves it. -/
theorem cell_next (hp : Placed code k) (H : PPre X) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k X.m 8 (Out (pctx X)) NoH cell (PC X) g st) :
    Eventually (step1 Host.exe)
      (fun st' ↦ AtP k X stored (PT X) st' ∨ AtP k X exit (PX X) st') st := by
  obtain ⟨hg, -, -, -, -, -, hcell, -, -⟩ := hA.p
  have hb2 : (cell.envAt k g st.data).base 2 = g 22 :=
    Env.base_eq (by rw [cell_regions hg]; rfl)
  -- The tests, as the cell's fields.
  have eW := state_eval hb2 hcell
  have eL : ∀ (o j : Nat) (x y : UInt64), WordAt st.data.dmem (g 22 + BitVec.ofNat 64 o) 8 x.toNat →
      g j = y.toBitVec →
      (SBool.cmp .eq .W64 (.load 2 o 8) (.var j)).eval (cell.envAt k g st.data) =
        decide (x.toBitVec = y.toBitVec) := fun o j x y hx hy ↦ by
    show CmpOp.apply .eq .W64 ((Sym.load 2 o 8).eval _) (g j) = _
    rw [load_word hb2 hx, hy, lane_eval, eq64_eval]
  have hc0 : WordAt st.data.dmem (g 22 + BitVec.ofNat 64 0) 8 (cx X).word.c0.lane.toNat := by
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]; exact hcell.c0
  have e0 := eL 0 30 _ _ hc0 hg.v0
  have e1 := eL 8 31 _ _ hcell.c1 hg.v1
  have e2 := eL 16 32 _ _ hcell.c2 hg.v2
  have hword : (cx X).word = X.v ↔ _ := word_eq_iff
  have n0 : (SBool.cmp .eq .W64 (.load 2 0 8) (.var 30)).not.eval (cell.envAt k g st.data) =
      !decide ((cx X).word.c0.lane.toBitVec = X.v.c0.lane.toBitVec) := by
    show (!_) = _; rw [e0]
  have n1 : (SBool.cmp .eq .W64 (.load 2 8 8) (.var 31)).not.eval (cell.envAt k g st.data) =
      !decide ((cx X).word.c1.lane.toBitVec = X.v.c1.lane.toBitVec) := by
    show (!_) = _; rw [e1]
  refine hA.walk hp wC ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩
    ⟨?_, ?_, ?_, ?_, ?_, trivial⟩ <;> intro st' ⟨hm, hcd, hpc⟩ <;>
    simp only [CondsOk, AllOf, eW, n0, n1, e2, and_true] at hcd <;> simp at hcd
  · exact .done _ (.inl (store_leaf H hA hcd hm hpc))
  · exact .done _ (.inr (conflict_leaf H hA hcd.2 (fun h ↦ hcd.1 (hword.1 h).1) ok_CX1.1
      ok_C_ab.1 hm hpc))
  · exact .done _ (.inr (conflict_leaf H hA hcd.2.2 (fun h ↦ hcd.1 (hword.1 h).2.1) ok_CX2
      ok_C_ab.2.1 hm hpc))
  · exact .done _ (.inr (same_leaf H hA hcd.2.2.2 (hword.2 ⟨hcd.2.2.1, hcd.2.1, hcd.1⟩) hm hpc))
  · exact .done _ (.inr (conflict_leaf H hA hcd.2.2.2 (fun h ↦ hcd.1 (hword.1 h).2.2) ok_CX4
      ok_C_ab.2.2 hm hpc))

end

end ProverX64V3Clmul.Execute.SegWalk.Arith.Put
