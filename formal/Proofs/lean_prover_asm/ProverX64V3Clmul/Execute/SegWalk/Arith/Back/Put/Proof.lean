module

public import ProverX64V3Clmul.Execute.SegWalk.Arith.Back.Put.StepsL
public import ProverX64V3Clmul.Execute.SegWalk.Arith.Put.Cert
public import ProverX64V3Clmul.Execute.SegWalk.RunStep
public import ProverX64V3Clmul.Execute.SegWalk.Arith.Back.Put.StepsP
public import ProverX64V3Clmul.Execute.SegWalk.Arith.MidOf

/-!
# `walk::<Segment>`'s `Xor`/`Mul` handler (x86-64), `back`'s `put`: `PutBSpec`

`put_bspec`: from `put`'s entry in `back` (8805) under `BPutPre`, `reads`' entry (8895) at
`s.put t v` (`ReadsPre`), or a stop entry. The steps along the cuts (`StepsE` … `StepsL`) reach
`exit` with the machine stepped to `s.put t v` (`exit_chain`); there the frame's bytes outside the
piece's writes are the entry's (`exit_keep`), so `Mid` carries over (`Mid.of_step`) and `back`'s
words with it.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Arith.Back.Put

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier ProverAsm.Statement.RawVec
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegmentsSegment (code)
open ProverX64V3Clmul.Execute.SegWalk.FrameAddress (Out NoH out_frame)
open ProverX64V3Clmul.Execute.SegWalk.Arith.Put (PCtx PPre pctx Gh Stepped WP exists_ppre
  regions_rs base_rs cut_rsp hframe slot_frame WP_ro)
open ProverX64V3Clmul.Execute.SegWalk.Arith.Put (own_false own_true1 own_true2 setSlot_g
  setSlot_ownR s1_slot s1_seg_own put_s3 wordAt_of_bytes toBitVec_eq_ofNat word_eq load_word
  cellAt_written linked_eval events_block stepped_withQ stepped_same blocks_out out_pgt
  stepped_setSlot)
open ProverAsm.Model.Segments (SegMem)
open ProverAsm.Model.Hints (GPow)

public section

variable [Host] {ρ : RunCfg} {k : Nat} {X : PCtx}

/-! ## The chain of cuts -/

/-- **From `linked` to `exit`**, or a stop entry. -/
theorem linked_exit (hR : ρ.Ok) (hF : ρ.Full) (hI : HIn ρ (pctx X)) (hp : Placed code k) (hSp : SpreadE ρ X.c.rt X.c.S) (H : PPre X)
    (htLt : X.t < 2 ^ 32) (hcell : X.t < 2 ^ 28) {st : MachineState} (h : AtB k X linked (BL X) st) :
    Eventually ρ.tr (fun st' ↦ AtB k X exit (BX X) st' ∨ ρ.Stp st') st := by
  obtain ⟨g, hA⟩ := h
  refine (linked_next hR hF hI hp hSp H htLt hcell hA).bindR fun st1 h1 ↦ ?_
  rcases h1 with ⟨g1, hA1⟩ | h | h
  · exact (afterSpread_exit hR hI hp H hA1).monoR fun _ h ↦ .inl h
  · exact .done _ (.inl h)
  · exact .done _ (.inr h)

/-- **From `stored` to `exit`**, or a stop entry. -/
theorem stored_exit (hR : ρ.Ok) (hF : ρ.Full) (hI : HIn ρ (pctx X)) (hp : Placed code k) (hG : GrowOneE ρ eventGrowOneSym 32 8 X.c.rt X.c.S)
    (hSp : SpreadE ρ X.c.rt X.c.S) (H : PPre X) (htLt : X.t < 2 ^ 32) (hcell : X.t < 2 ^ 28) {st : MachineState}
    (h : AtB k X stored (BT X) st) :
    Eventually ρ.tr (fun st' ↦ AtB k X exit (BX X) st' ∨ ρ.Stp st') st := by
  obtain ⟨g, hA⟩ := h
  refine (stored_next hR hF hI hp hG H hA).bindR fun st1 h1 ↦ ?_
  rcases h1 with h | ⟨g1, hA1⟩ | h
  · exact linked_exit hR hF hI hp hSp H htLt hcell h
  · refine (grow_evSlot hR hI hp H hA1).bindR fun st2 ⟨g2, hA2⟩ ↦ ?_
    exact (evSlot_linked hR hI hp H htLt hA2).bindR fun st3 h3 ↦ linked_exit hR hF hI hp hSp H htLt hcell h3
  · exact .done _ (.inr h)

/-- **From `cell` to `exit`**, or a stop entry. -/
theorem cell_exit (hR : ρ.Ok) (hF : ρ.Full) (hI : HIn ρ (pctx X)) (hp : Placed code k) (hG : GrowOneE ρ eventGrowOneSym 32 8 X.c.rt X.c.S)
    (hSp : SpreadE ρ X.c.rt X.c.S) (H : PPre X) (htLt : X.t < 2 ^ 32) (hcell : X.t < 2 ^ 28) {st : MachineState}
    (h : AtB k X cell (BC X) st) :
    Eventually ρ.tr (fun st' ↦ AtB k X exit (BX X) st' ∨ ρ.Stp st') st := by
  obtain ⟨g, hA⟩ := h
  refine (cell_next hR hI hp H hA).bindR fun st1 h1 ↦ ?_
  rcases h1 with h | h
  · exact stored_exit hR hF hI hp hG hSp H htLt hcell h
  · exact .done _ (.inl h)

/-- **From the entry to `exit`**, or a stop entry. -/
theorem exit_chain (hR : ρ.Ok) (hF : ρ.Full) (hI : HIn ρ (pctx X)) (hp : Placed code k) (hO : OverE ρ X.c.rt X.c.S)
    (hG : GrowOneE ρ eventGrowOneSym 32 8 X.c.rt X.c.S) (hSp : SpreadE ρ X.c.rt X.c.S)
    (H : PPre X) (htLt : X.t < 2 ^ 32) (hcell : X.t < 2 ^ 28) {aa ab : Nat}
    (hB : BPutPre X.c aa ab X.ac X.s X.t X.v X.m) :
    Eventually ρ.tr (fun st' ↦ AtB k X exit (BX X) st' ∨ ρ.Stp st')
      ⟨X.m, Host.addrOf (k + 8805)⟩ := by
  refine (entry_ens hR hI hp H htLt (entry_at (k := k) H hB)).bindR fun st1 ⟨g1, hA1⟩ ↦ ?_
  refine (ens_next hR hF hI hp hO H htLt hA1).bindR fun st2 h2 ↦ ?_
  rcases h2 with ⟨g2, hA2⟩ | h | h
  · exact (pgSlot_cell hR hI hp H htLt hA2).bindR fun st3 h3 ↦ cell_exit hR hF hI hp hG hSp H htLt hcell h3
  · exact cell_exit hR hF hI hp hG hSp H htLt hcell h
  · exact .done _ (.inr h)

/-! ## At `exit` -/

/-- A byte of the frame's range `(o, n)` from `R`, as numbers. -/
theorem fr_in (H : PPre X) {o n : Nat} (hn : 0 < n) (hon : o + n ≤ 2800) {p : BitVec 64}
    (hp : InRange (X.c.R + BitVec.ofNat 64 o) n p) :
    InRange (frameReg X.c.R).1 (frameReg X.c.R).2 p ∧
      X.c.R.toNat + o ≤ p.toNat ∧ p.toNat < X.c.R.toNat + o + n := by
  have h := FrameAddress.frame_sub (hframe H) (j := o + 8) (n := n) (by omega)
    (by unfold frameRegBytes; omega) hn
  rw [Nat.add_sub_cancel, show (pctx X).R = X.c.R from rfl] at h
  have h8 : 8 ≤ X.c.R.toNat := by
    have := H.on.rt.1.1; rw [H.mid.rsp] at this; omega
  refine ⟨h.2.2 p hp, ?_⟩
  have := (ProverX64V3Clmul.Runtime.inRange_iff h.1).1 hp
  rw [h.2.1] at this
  omega

/-- The frame's bounds: `R ≥ 8`, the frame below `2^64`. -/
theorem frame_nums (H : PPre X) :
    8 ≤ X.c.R.toNat ∧ X.c.R.toNat - 8 + 2808 ≤ 2 ^ 64 ∧ (X.c.R - 8#64).toNat = X.c.R.toNat - 8 := by
  have h8 : 8 ≤ X.c.R.toNat := by
    have := H.on.rt.1.1; rw [H.mid.rsp] at this; omega
  have e := ProverX64V3Clmul.KeccakGkr.toNat_sub_of_le (S := 8) h8
  have hnw : NoWrap (X.c.R - 8#64) 2808 := H.frame.noWrap
  unfold NoWrap at hnw
  exact ⟨h8, by omega, e⟩

/-- **The frame's bytes the piece leaves**: at `exit`, a frame byte at or above `R`, outside
`144(%rsp)` and `208(%rsp)`, is the entry's. -/
theorem exit_keep (H : PPre X) {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k X.m 8 (Out (pctx X)) (Hn X) exit P g st) (hg : Gh X g)
    {p : BitVec 64} (hp : InRange (frameReg X.c.R).1 (frameReg X.c.R).2 p)
    (h1 : X.c.R.toNat ≤ p.toNat) (h2 : p.toNat < X.c.R.toNat + 144 ∨ X.c.R.toNat + 152 ≤ p.toNat)
    (h3 : p.toNat < X.c.R.toNat + 208 ∨ X.c.R.toNat + 216 ≤ p.toNat) :
    st.data.dmem.get? p = X.m.dmem.get? p := by
  obtain ⟨h8, hnw, e8⟩ := frame_nums H
  have hreg := regions_rs (k := k) (B := exit) (rest := []) rfl (g := g) (d := st.data)
  rw [hg.base, hg.sa] at hreg
  have hpF : (X.c.R - 8#64).toNat ≤ p.toNat ∧ p.toNat < (X.c.R - 8#64).toNat + 2808 :=
    (ProverX64V3Clmul.Runtime.inRange_iff (by rw [e8]; omega)).1 hp
  refine hA.frame p fun h ↦ ?_
  rcases h with ⟨q, hq, b, sz, hb, hb1, hb2⟩ | hn | ho | hu
  · rw [hreg] at hb
    simp only [exit, mkCut, dirtyRs, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl <;>
      simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq,
        Prod.mk.injEq] at hb <;> obtain ⟨rfl, rfl⟩ := hb <;> dsimp only at hb1 hb2
    · omega
    · omega
    · omega
    · have hnwS : NoWrap X.c.sa 272 := H.on.held.disj.1 _ List.mem_cons_self
      exact ProverX64V3Clmul.KeccakGkr.not_inRange_of_apart' H.frame.noWrap hnwS
        (H.frame.seg _ List.mem_cons_self) hp
        ((ProverX64V3Clmul.Runtime.inRange_iff hnwS).2 ⟨by omega, by omega⟩)
  · exact hn hp
  · obtain ⟨i, hi, rfl⟩ := addr_of_range hpF.1 hpF.2
    exact out_frame (hframe H) i hi ho
  · exact ProverX64V3Clmul.KeccakGkr.not_isNone_of_isSome (mapped_byte H.frame.mapped hp) hu

/-- **A frame word the piece leaves**, at `R + o`, is the entry's at `exit`. -/
theorem exit_word (H : PPre X) {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k X.m 8 (Out (pctx X)) (Hn X) exit P g st) (hg : Gh X g)
    {o n v : Nat} (hn : 0 < n) (hon : o + n ≤ 2800) (h2 : o + n ≤ 144 ∨ 152 ≤ o)
    (h3 : o + n ≤ 208 ∨ 216 ≤ o) (hw : WordAt X.m.dmem (X.c.R + BitVec.ofNat 64 o) n v) :
    WordAt st.data.dmem (X.c.R + BitVec.ofNat 64 o) n v :=
  hw.of_agree fun i hi ↦ by
    obtain ⟨hF, hb1, hb2⟩ := fr_in H hn hon (inRange_off0 (b := X.c.R + BitVec.ofNat 64 o) hi)
    exact exit_keep H hA hg hF (by omega) (by omega) (by omega)

/-- The frame's words at `R` itself. -/
theorem exit_word0 (H : PPre X) {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k X.m 8 (Out (pctx X)) (Hn X) exit P g st) (hg : Gh X g)
    {v : Nat} (hw : WordAt X.m.dmem X.c.R 8 v) : WordAt st.data.dmem X.c.R 8 v := by
  have e : X.c.R + BitVec.ofNat 64 0 = X.c.R := BitVec.add_zero _
  have := exit_word (o := 0) H hA hg (by decide) (by decide) (by decide) (by decide) (e ▸ hw)
  rwa [e] at this

/-- **The piece's writes are off the rows' area**: the callees' stack, or frame bytes below
`R + 216`. -/
theorem wp_off (H : PPre X) {p : BitVec 64} (hW : WP X bFr p) :
    scratchRet X.c.m0 (X.c.S + 8) p ∨
      (InRange (frameReg X.c.R).1 (frameReg X.c.R).2 p ∧ ¬ rowsArea X.c.R p) := by
  obtain ⟨h8, hnw, e8⟩ := frame_nums H
  have hrows : ∀ {p : BitVec 64}, p.toNat < X.c.R.toNat + 216 → ¬ rowsArea X.c.R p := by
    intro p hp hr
    have := (fr_in H (o := 1152) (n := 304) (by decide) (by decide) (rowsArea_wide hr)).2
    omega
  rcases hW with hs | hs | ⟨q, hq, hin⟩
  · left
    unfold scratchRet at hs ⊢
    rwa [H.mid.entry.1, ← H.mid.rsp]
  · right
    refine ⟨slot_frame H hs, hrows ?_⟩
    have := (ProverX64V3Clmul.Runtime.inRange_iff (by rw [e8]; omega)).1 hs
    rw [e8] at this
    omega
  · right
    simp only [bFr, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · obtain ⟨hF, -, hb⟩ := fr_in H (o := 144) (n := 8) (by decide) (by decide) hin
      exact ⟨hF, hrows (by omega)⟩
    · obtain ⟨hF, -, hb⟩ := fr_in H (o := 208) (n := 8) (by decide) (by decide) hin
      exact ⟨hF, hrows (by omega)⟩

/-- **At `exit`, `reads`' entry**: `ReadsPre` at `s.put t v`. -/
theorem exit_reads (H : PPre X) (hx : X.isXor = false) {aa ab : Nat}
    (hB : MulMid X.c aa ab X.ac X.s X.m) {st : MachineState} (h : AtB k X exit (BX X) st) :
    st.pc = Host.addrOf (k + 8895) ∧
      ReadsPre X.c false aa ab X.ac (X.s.put X.t X.v) st.data := by
  obtain ⟨g, hA⟩ := h
  obtain ⟨hg, hdf, σ2, h2, tb2, hs, -⟩ := hA.p
  obtain ⟨h8, hnw, e8⟩ := frame_nums H
  have hrsp := cut_rsp (B := exit) (rest := []) rfl rfl hA hg
  have hreg := regions_rs (k := k) (B := exit) (rest := []) rfl (g := g) (d := st.data)
  rw [hg.base, hg.sa] at hreg
  have M := H.mid
  rw [hx] at M
  -- The frame outside `fw` is the entry's.
  have hkeep : ∀ p, InRange (frameReg X.c.R).1 (frameReg X.c.R).2 p → ¬ fw X.c p →
      st.data.dmem.get? p = X.m.dmem.get? p := by
    intro p hp hfw
    have hpF : (X.c.R - 8#64).toNat ≤ p.toNat ∧ p.toNat < (X.c.R - 8#64).toNat + 2808 :=
      (ProverX64V3Clmul.Runtime.inRange_iff (by rw [e8]; omega)).1 hp
    rw [e8] at hpF
    have h144 := FrameAddress.frame_sub (hframe H) (j := 152) (n := 32) (by decide) (by decide)
      (by decide)
    have h192 := FrameAddress.frame_sub (hframe H) (j := 200) (n := errBytes) (by decide)
      (by decide) (by decide)
    rw [show (pctx X).R = X.c.R from rfl] at h144 h192
    refine exit_keep H hA hg hp ?_ ?_ ?_
    · by_contra hlt
      exact hfw (.inl ((ProverX64V3Clmul.Runtime.inRange_iff (by rw [e8]; omega)).2
        ⟨by rw [e8]; omega, by rw [e8]; omega⟩))
    · by_contra hc
      exact hfw (.inr ⟨(144, 32), by simp, (ProverX64V3Clmul.Runtime.inRange_iff h144.1).2
        ⟨by rw [h144.2.1]; omega, by rw [h144.2.1]; omega⟩⟩)
    · by_contra hc
      exact hfw (.inr ⟨(192, errBytes), by simp, (ProverX64V3Clmul.Runtime.inRange_iff h192.1).2
        ⟨by rw [h192.2.1]; omega, by rw [h192.2.1]; simp only [errBytes]; omega⟩⟩)
  have hM : Mid X.c false X.ac (X.s.put X.t X.v) st.data :=
    Mid.of_step M H.step H.rows H.on H.frame H.lk H.rowsOff hs (fun p hp ↦ wp_off H hp)
      (fun p hp ↦ WP_ro H (frIn H) hp) (SegMem.put_own _ _ _) (SegMem.put_rows _ _ _) hrsp hdf
      ((hA.m.regs .r15 _ rfl).trans (hA.fixed.regs .r15)) hkeep
      (exit_word H hA hg (by decide) (by decide) (by decide) (by decide) M.acW)
      (exit_word H hA hg (by decide) (by decide) (by decide) (by decide) M.acW48)
      (exit_word H hA hg (by decide) (by decide) (by decide) (by decide) M.tag)
      (exit_word0 H hA hg M.segW)
      (exit_word H hA hg (by decide) (by decide) (by decide) (by decide) M.pendW)
      (exit_word H hA hg (by decide) (by decide) (by decide) (by decide) M.fixW)
  have hreg12 : ∀ r : Reg64, (exit.S.reg r = some (.var r.idx)) →
      reg st.data r = reg X.m r := fun r hr ↦
    (hA.m.regs r _ hr).trans (hA.fixed.regs r)
  refine ⟨hA.pc, { hM with
    aaW := exit_word H hA hg (by decide) (by decide) (by decide) (by decide) hB.aaW
    abW := exit_word H hA hg (by decide) (by decide) (by decide) (by decide) hB.abW
    r10 := ?_
    r12 := by rw [hreg12 .r12 rfl]; exact hB.r12
    rbp := by rw [hreg12 .rbp rfl]; exact hB.rbp
    nbump := by rw [SegMem.put_nbump]; exact hB.nbump
    fit := fun j ↦ by rw [SegMem.put_count]; exact hB.fit j }⟩
  show st.data.regs.get64 .r10 = _
  rw [hA.m.regs .r10 _ rfl]
  show (exit.envAt k g st.data).base 1 + BitVec.ofInt 64 0 = _
  rw [Env.base_eq (show (exit.envAt k g st.data).regions[1]? = some (X.c.sa, 272) by
    rw [hreg]; rfl)]
  exact BitVec.add_zero _

/-! ## The piece -/

/-- **`PutBSpec`**: `MUL`'s back-solve's `put(t, c · k⁻¹)` (8805 → 8895), from `Segment::over`'s,
`grow_one<Event>`'s and `Segment::spread`'s contracts. -/
theorem put_bspec (hR : ρ.Ok) (hF : ρ.Full) {c : OpCtx} (hI : HIn ρ c.toHCtx) (hp : Placed code k) (hO : OverE ρ c.rt c.S)
    (hG : GrowOneE ρ eventGrowOneSym 32 8 c.rt c.S) (hSp : SpreadE ρ c.rt c.S) :
    PutBSpec ρ k c := by
  intro aa ab ac s t v m Hop _ hsr hroom hB
  obtain ⟨σ1, h1, tb1, H⟩ := exists_ppre (t := t) (v := v) hB.toMid
  have htLt : t < 2 ^ 32 := by
    have := hB.tLt; unfold ProverAsm.Model.Execute.maxCells at this; omega
  exact (exit_chain (X := ⟨c, false, ac, t, s, v, m, σ1, h1, tb1⟩) hR hF (hI.of_segStep Hop.toPieceCore H.step hsr hroom) hp hO hG hSp H htLt hB.tLt hB).monoR
    fun _ h ↦ h.elim (fun h ↦ .inl (exit_reads H rfl hB.toMulMid h)) .inr

end

#guard_axioms put_bspec

end ProverX64V3Clmul.Execute.SegWalk.Arith.Back.Put
