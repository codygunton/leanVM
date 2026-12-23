module

public import ProverX64V3Clmul.Execute.SegWalk.BitDecompose.Body.StepsO
import ProverX64V3Clmul.Execute.SegWalk.Callee.ReadK.SetOver

/-!
# `walk::<Segment>`'s `BitDecompose` handler (x86-64), the loop: the store's tests

From the slot's cell (`cell`): not written, the bit stored (`store_leaf`, to `stored`); written,
another word, the flag `abandoned` set (`conflict_leaf`, to `exit`); written, the same word, its
zero lanes rewritten as they were (`same_leaf`, to `exit`). As `Arith/Put/StepsC.lean`.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.BitDecompose.Body

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegmentsSegment (code)
open ProverX64V3Clmul.Execute.SegWalk.FrameAddress (Out NoH)
open ProverX64V3Clmul.Execute.SegWalk.PutKit
open ProverX64V3Clmul.Execute.SegWalk.Arith.Put (load_word state_eval stateReg_eval inLim_range
  lane_eval eq64_eval word_eq_iff same_of_nil at2_nextO noWrap_sub)
open ProverAsm.Model.Segments (SegMem)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Execute (Cell)
open ProverAsm.Runtime.LibcWitness (wordAt_of_write)

public section

variable [Host] {k : Nat} {X : PCtx}

/-- The cell's region at `cell`. -/
theorem cell_regions {g : Nat → BitVec 64} (hg : Gh X g) {d : MachineData} :
    (cell.envAt k g d).regions = [(X.d.R - 8#64, 2808), (X.d.sa, 272), (g 22, 32)] :=
  regions_eq (B := cell) (rest := [(22, 32)]) rfl hg

/-- **The frame across a leaf from `cell`**: a byte of `cell`'s dirty ranges or the leaf's writes
is one of the target's dirty ranges, or (the slot's cell, born) outer memory or not data memory
at the entry. -/
theorem cell_cov {B : Cut2} {σ : List (Nat × Sym)} {L lim : List (Nat × Nat × Nat)}
    (hcL : L.all (covered σ [] cell B) = true) {g : Nat → BitVec 64} {st : MachineState}
    {P : (Nat → BitVec 64) → MachineData → Prop}
    (hA : At2 k X.d.m0 8 (Out X.d) NoH cell P g st) {d' : MachineData}
    (hsplit : ∀ a, InLim (cell.envAt k g st.data) (cell.dirty ++ lim) a →
      InLim (cell.envAt k g st.data) L a ∨ InLim (cell.envAt k g st.data) cellDirty a) :
    ∀ a, InLim (cell.envAt k g st.data) (cell.dirty ++ lim) a ∨ NoH g a →
      InLim (B.envAt k (gOf σ (cell.envAt k g st.data)) d') B.dirty a ∨
        NoH (gOf σ (cell.envAt k g st.data)) a ∨ Out X.d a ∨ Unm X.d.m0 a := by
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
theorem ab_lim {g : Nat → BitVec 64} (hg : Gh X g) (H : HFrame X.d) {d : MachineData}
    {p : BitVec 64} (h : InLim (cell.envAt k g d) limAb p) : InRange (X.d.sa + 264#64) 1 p :=
  inLim_range (r := 1) (lo := 264) (hi := 265) (sz := 272)
    (by rw [cell_regions hg]; rfl) (H.on.held.disj.1 _ List.mem_cons_self) (by decide) h

/-- A zero lane of the word: the code's literal `0`'s bytes. -/
theorem zero_lane {x : UInt64} (hx : x.toNat = 0) {E : Env} :
    ((Sym.lit 0).eval E).toNat % 256 ^ 8 = x.toNat := by
  rw [hx]; rfl

/-- **Not written: the bit stored**, a leaf of `wC` at `stored`. -/
theorem store_leaf (H : BPre X) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k X.d.m0 8 (Out X.d) NoH cell (PC X fr) g st) (hw : (cx X).state ≠ .written)
    {st' : MachineState} (hm : Match (cell.envAt k g st.data) wC.S0 st'.data)
    (hpc : st'.pc = Host.addrOf (k + 3030)) : AtP k X stored (PT X fr) st' := by
  obtain ⟨hg, hdf, σ2, h2, tb2, hs, hcell, hplace, hflag⟩ := hA.p
  have hreg := cell_regions (k := k) hg (d := st.data)
  have hb2 : (cell.envAt k g st.data).regions[2]? = some (g 22, 32) := by rw [hreg]; rfl
  have hnw22 : NoWrap (g 22) 32 := hA.wf.noWrap 2 (g 22) 32 hb2
  have hk : Kept st.data.dmem st'.data.dmem := hm.kept_ro hA.wf
  have hwY : SameOutside st.data.dmem st'.data.dmem (InRange (g 22) 32) := fun p hp ↦
    hm.sameOutside_within hA.wf (FrameAddress.edgeOk2_lim ok_CT.1) p fun h ↦
      hp (cell_lim hg hnw22 h)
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
    · exact wordAt_of_write hm hb2 (o := 8) (n := 8) (by decide) c1 (zero_lane H.v1)
    · exact wordAt_of_write hm hb2 (o := 16) (n := 8) (by decide) c2 (zero_lane H.v2)
    · refine wAgree hcell.count fun i hi ↦ ?_
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, hm.mem 2 (g 22) 32 hb2 (24 + i) (by omega)]
      unfold memByte
      rw [ok_C_keep i hi]
      rfl
    · exact wordAt_of_write hm hb2 (o := 28) (n := 1) (by decide) c3 rfl
  have hstep : Stepped X fr (s2 X) (fun _ ↦ (cx X).state ≠ .written ∧
      gOf (σT wC.S0) (cell.envAt k g st.data) 48 = BitVec.ofNat 64 (stateCode (cx X).state) ∧
      PutKit.Flag X (gOf (σT wC.S0) (cell.envAt k g st.data))) st'.data := by
    refine stepped_withQ (stepped_setSlot H.toHFrame (Q := fun h ↦ SlotPlace X h (g 22))
      ⟨σ2, h2, tb2, hs, hplace⟩ (cut_rsp (B := cell) (rest := [(22, 32)]) rfl rfl hA hg) hk hwY
      hnc (fun _ h ↦ h) s1_seg_own) fun _ _ ↦ ⟨hw, ?_, hflag.of_eq rfl⟩
    show (rg wC.S0 .r12).eval _ = _
    rw [ok_C_r12]
    exact stateReg_eval (Env.base_eq hb2) hcell
  have hg' : Gh X (gOf (σT wC.S0) (cell.envAt k g st.data)) :=
    hg.over H.ex (lookup_none (ks := [48]) rfl (by decide))
  exact ⟨_, at2_nextO (B := stored) (P' := PT X fr) (H' := NoH) hA hm hpc ok_CT.1
    (fresh2_none (by decide)) (fun q hq ↦ by cases hq)
    (bounds_ok H.align (by
      rw [(base_rs (k := k) (B := stored) (rest := []) rfl).1]; exact hg'.base)
      (os := [56, 200]) (by decide))
    (cell_cov (L := dirtyRs) ok_CT.2 hA fun a ha ↦ by
      rcases inLim_append.1 ha with h | h
      · rcases inLim_append.1 h with h | h
        · exact .inl h
        · exact .inr h
      · exact .inr h)
    ⟨hg', hm.df.trans hdf, hstep⟩⟩

/-- **Written, another word: the segment gives up**, a leaf of `wC` at `exit`. -/
theorem conflict_leaf (H : BPre X) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k X.d.m0 8 (Out X.d) NoH cell (PC X fr) g st) (hw : (cx X).state = .written)
    (hne : (cx X).word ≠ X.v) {S : SState} (hok : edgeOk2 [] cell exit 2 S limAb = true)
    (hab : ∀ i < 1, findWrite 1 (264 + i) S.mem = some (.lit 1, i))
    {st' : MachineState} (hm : Match (cell.envAt k g st.data) S st'.data)
    (hpc : st'.pc = Host.addrOf (k + 2949)) : AtP k X exit (PX X fr) st' := by
  obtain ⟨hg, hdf, σ2, h2, tb2, hs, -, -, -⟩ := hA.p
  have hreg := cell_regions (k := k) hg (d := st.data)
  have hb1 : (cell.envAt k g st.data).regions[1]? = some (X.d.sa, 272) := by rw [hreg]; rfl
  have hk : Kept st.data.dmem st'.data.dmem := hm.kept_ro hA.wf
  have hwY : SameOutside st.data.dmem st'.data.dmem (InRange (X.d.sa + 264#64) 1) := fun p hp ↦
    hm.sameOutside_within hA.wf (FrameAddress.edgeOk2_lim hok) p fun h ↦
      hp (ab_lim hg H.toHFrame h)
  have h1 : st'.data.dmem.get? (X.d.sa + 264#64) = some 1 := by
    have h := hm.bytesAt_write hb1 (o := 264) (n := 1) (by decide) hab 0 (by simp)
    rw [BitVec.add_zero] at h
    rw [h]
    simp only [List.getElem_map, List.getElem_range, Sym.eval]
    decide
  have hnwS : NoWrap X.d.sa segBytes := H.on.held.disj.1 _ List.mem_cons_self
  have hput : X.d.s.put X.t X.v = (s1 X).abandon :=
    ProverAsm.Model.Segments.SegMem.put_conflict X.d.s X.t X.v s1_slot hw hne
  have hstep : Stepped X fr (X.d.s.put X.t X.v) (fun _ ↦ True) st'.data := by
    rw [hput]
    refine stepped_write H.toHFrame (Q := fun _ ↦ True) ⟨σ2, h2, tb2, hs, trivial⟩
      (cut_rsp (B := cell) (rest := [(22, 32)]) rfl rfl hA hg) hk hwY
      (fun p hp ↦ ⟨.inl (inRange_of_off hnwS (o := 264) (k := 1) (by decide) hp), fun hf ↦
        absurd (inRange_of_off hnwS (o := 264) (k := 1) (by decide) hp)
          (ProverX64V3Clmul.KeccakGkr.not_inRange_of_apart' H.frame.noWrap hnwS
            (H.frame.seg _ List.mem_cons_self) hf)⟩)
      (fun σ3 h3 tb3 hs3 _ ↦ ⟨hs3.held.abandon hk hwY h1, trivial⟩) rfl s1_seg_own
  have hg' : Gh X (gOf [] (cell.envAt k g st.data)) :=
    hg.over H.ex (lookup_none (ks := []) rfl (by decide))
  exact ⟨_, at2_nextO (B := exit) (P' := PX X fr) (H' := NoH) hA hm hpc hok
    (fresh2_none (by decide)) (fun q hq ↦ by cases hq)
    (bounds_ok H.align (by
      rw [(base_rs (k := k) (B := exit) (rest := []) rfl).1]; exact hg'.base)
      (os := [56, 200]) (by decide))
    (cell_cov (L := dirtyRs ++ limAb) ok_CX1.2 hA fun a ha ↦ by
      rcases inLim_append.1 ha with h | h
      · rcases inLim_append.1 h with h | h
        · exact .inl (inLim_append.2 (.inl h))
        · exact .inr h
      · exact .inl (inLim_append.2 (.inr h)))
    ⟨hg', hm.df.trans hdf, hstep⟩⟩

/-- **Written, the same word: the machine left**, a leaf of `wC` at `exit`; the code rewrites the
word's zero lanes, the bytes they held. -/
theorem same_leaf (H : BPre X) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k X.d.m0 8 (Out X.d) NoH cell (PC X fr) g st) (hw : (cx X).state = .written)
    (heq : (cx X).word = X.v) {st' : MachineState}
    (hm : Match (cell.envAt k g st.data) wC.S3 st'.data)
    (hpc : st'.pc = Host.addrOf (k + 2949)) : AtP k X exit (PX X fr) st' := by
  obtain ⟨hg, hdf, σ2, h2, tb2, hs, hcell, -, -⟩ := hA.p
  have hreg := cell_regions (k := k) hg (d := st.data)
  have hb2 : (cell.envAt k g st.data).regions[2]? = some (g 22, 32) := by rw [hreg]; rfl
  have hnw22 : NoWrap (g 22) 32 := hA.wf.noWrap 2 (g 22) 32 hb2
  have hk : Kept st.data.dmem st'.data.dmem := hm.kept_ro hA.wf
  -- The rewritten bytes: zero, as the cell's lanes 1 and 2 (the word's) were.
  have hz : ∀ i < 16, st.data.dmem.get? (g 22 + BitVec.ofNat 64 (8 + i)) = some 0 := by
    intro i hi
    have h1 : (cx X).word.c1.lane.toNat = 0 := by rw [heq]; exact H.v1
    have h2 : (cx X).word.c2.lane.toNat = 0 := by rw [heq]; exact H.v2
    rcases Nat.lt_or_ge i 8 with h8 | h8
    · have := ProverX64V3Clmul.Hints.get?_of_wordAt hcell.c1 h8
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, h1, Nat.zero_div] at this
      rw [this]; rfl
    · have := ProverX64V3Clmul.Hints.get?_of_wordAt hcell.c2 (i := i - 8) (by omega)
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, h2, show 16 + (i - 8) = 8 + i by omega,
        Nat.zero_div] at this
      rw [this]; rfl
  have hsame : ∀ p, st'.data.dmem.get? p = st.data.dmem.get? p := by
    intro p
    by_cases hp : InLim (cell.envAt k g st.data) [(2, 8, 24)] p
    · have hin := inLim_range (r := 2) (lo := 8) (hi := 24) hb2 hnw22 (by decide) hp
      obtain ⟨i, hi, rfl⟩ := addr_of_range (b := g 22 + BitVec.ofNat 64 8) (n := 16) (a := p)
        (by
          have := (ProverX64V3Clmul.Runtime.inRange_iff (noWrap_sub hnw22 (o := 8) (n := 16) (by decide) (by decide))).1 hin
          omega)
        (by
          have := (ProverX64V3Clmul.Runtime.inRange_iff (noWrap_sub hnw22 (o := 8) (n := 16) (by decide) (by decide))).1 hin
          omega)
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, hz i hi,
        hm.mem 2 (g 22) 32 hb2 (8 + i) (by omega)]
      unfold memByte
      rw [ok_C_same i hi]
      simp [Sym.eval, Sym.byteOf]
    · exact hm.sameOutside_within hA.wf (FrameAddress.edgeOk2_lim ok_CX3) p hp
  have hput : X.d.s.put X.t X.v = s1 X :=
    ProverAsm.Model.Segments.SegMem.put_same' s1_slot hw heq
  have hstep : Stepped X fr (X.d.s.put X.t X.v) (fun _ ↦ True) st'.data := by
    rw [hput]
    exact stepped_keep H.toHFrame (Q := fun _ ↦ True) ⟨σ2, h2, tb2, hs, trivial⟩
      (cut_rsp (B := cell) (rest := [(22, 32)]) rfl rfl hA hg) hk hsame s1_seg_own
      fun _ _ ↦ trivial
  have hg' : Gh X (gOf [] (cell.envAt k g st.data)) :=
    hg.over H.ex (lookup_none (ks := []) rfl (by decide))
  exact ⟨_, at2_nextO (B := exit) (P' := PX X fr) (H' := NoH) hA hm hpc ok_CX3
    (fresh2_none (by decide)) (fun q hq ↦ by cases hq)
    (bounds_ok H.align (by
      rw [(base_rs (k := k) (B := exit) (rest := []) rfl).1]; exact hg'.base)
      (os := [56, 200]) (by decide))
    (cell_cov (L := dirtyRs ++ limAb) ok_CX1.2 hA fun a ha ↦ by
      rcases inLim_append.1 ha with h | h
      · rcases inLim_append.1 h with h | h
        · exact .inl (inLim_append.2 (.inl h))
        · exact .inr h
      · exact .inr (by
          obtain ⟨q, hq, b, sz, hb, h1, h2⟩ := h
          simp only [List.mem_singleton] at hq
          subst hq
          dsimp only at h1 h2
          exact ⟨(2, 0, 32), List.mem_singleton_self _, b, sz, hb, by dsimp only; omega,
            by dsimp only; omega⟩))
    ⟨hg', hm.df.trans hdf, hstep⟩⟩

/-- **The store's tests**: from the slot's cell, not written: the cell stored (`stored`); written,
`put` done (`exit`): another word abandons the segment, the same word leaves it. -/
theorem cell_next (hp : Placed code k) (H : BPre X) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k X.d.m0 8 (Out X.d) NoH cell (PC X fr) g st) :
    Eventually (step1 Host.exe)
      (fun st' ↦ AtP k X stored (PT X fr) st' ∨ AtP k X exit (PX X fr) st') st := by
  obtain ⟨hg, -, -, -, -, -, hcell, -, -⟩ := hA.p
  have hb2 : (cell.envAt k g st.data).base 2 = g 22 :=
    Env.base_eq (by rw [cell_regions hg]; rfl)
  have eW := state_eval hb2 hcell
  have eL : ∀ (o : Nat) (s : Sym) (x y : UInt64),
      WordAt st.data.dmem (g 22 + BitVec.ofNat 64 o) 8 x.toNat →
      s.eval (cell.envAt k g st.data) = y.toBitVec →
      (SBool.cmp .eq .W64 (.load 2 o 8) s).eval (cell.envAt k g st.data) =
        decide (x.toBitVec = y.toBitVec) := fun o s x y hx hy ↦ by
    show CmpOp.apply .eq .W64 ((Sym.load 2 o 8).eval _) (s.eval _) = _
    rw [load_word hb2 hx, hy, lane_eval, eq64_eval]
  have hc0 : WordAt st.data.dmem (g 22 + BitVec.ofNat 64 0) 8 (cx X).word.c0.lane.toNat := by
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]; exact hcell.c0
  have z1 : (Sym.lit 0).eval (cell.envAt k g st.data) = X.v.c1.lane.toBitVec := by
    apply BitVec.eq_of_toNat_eq
    rw [show X.v.c1.lane.toBitVec.toNat = X.v.c1.lane.toNat from rfl, H.v1]; rfl
  have z2 : (Sym.lit 0).eval (cell.envAt k g st.data) = X.v.c2.lane.toBitVec := by
    apply BitVec.eq_of_toNat_eq
    rw [show X.v.c2.lane.toBitVec.toNat = X.v.c2.lane.toNat from rfl, H.v2]; rfl
  have e0 := eL 0 (.var 30) _ _ hc0 hg.v0
  have e1 := eL 8 (.lit 0) _ _ hcell.c1 z1
  have e2 := eL 16 (.lit 0) _ _ hcell.c2 z2
  have hword : (cx X).word = X.v ↔ _ := word_eq_iff
  have n0 : (SBool.cmp .eq .W64 (.load 2 0 8) (.var 30)).not.eval (cell.envAt k g st.data) =
      !decide ((cx X).word.c0.lane.toBitVec = X.v.c0.lane.toBitVec) := by
    show (!_) = _; rw [e0]
  have n1 : (SBool.cmp .eq .W64 (.load 2 8 8) (.lit 0)).not.eval (cell.envAt k g st.data) =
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

end ProverX64V3Clmul.Execute.SegWalk.BitDecompose.Body
