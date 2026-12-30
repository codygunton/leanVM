module

public import ProverX64V3Clmul.Execute.SegWalk.Arith.Put.StepsO
public import ProverX64V3Clmul.Execute.SegWalk.Arith.Put.StepsC
public import ProverX64V3Clmul.Execute.SegWalk.Arith.Put.StepsT
public import ProverX64V3Clmul.Execute.SegWalk.Arith.Put.StepsL
public import ProverX64V3Clmul.Execute.SegWalk.Arith.Pieces
public import ProverX64V3Clmul.Execute.SegWalk.RunStep

/-!
# `walk::<Segment>`'s `Xor`/`Mul` handler (x86-64), `put`: the piece's contract

`put_run`: from the entry (9167) through the cuts to `row`'s entry (9257) with `put(c, v)` done,
or a stop entry. `put_spec`: `PutSpec`, `RowPre` at the exit from `Mid.of_step` (the piece's
step, its writes off the rows), `put_count` and `put_nbump`.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Arith.Put

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegmentsSegment (code)
open ProverX64V3Clmul.Execute.SegWalk.FrameAddress (Out NoH)
open ProverAsm.Model.Segments (SegMem)
open ProverAsm.Model.Hints (GPow)

public section

variable [Host] {ρ : RunCfg} {k : Nat} {X : PCtx}

/-- **The piece's run**: from the entry, `put` done at `row`'s entry, or a stop entry. -/
theorem put_run (hR : ρ.Ok) (hF : ρ.Full) (hI : HIn ρ (pctx X)) (hp : Placed code k) (hO : OverE ρ X.c.rt X.c.S)
    (hG : GrowOneE ρ ProverAsm.Statement.RawVec.eventGrowOneSym 32 8
      X.c.rt X.c.S) (hSp : SpreadE ρ X.c.rt X.c.S) (H : PPre X) (ht : X.t = X.ac)
    (hv : ValRegs X.m X.v) (hrsi : (reg X.m .rsi).toNat = X.ac) :
    Eventually ρ.tr (fun st ↦ AtP k X exit (PX X) st ∨ ρ.Stp st)
      ⟨X.m, Host.addrOf (k + 9167)⟩ := by
  have fromCell : ∀ st, AtP k X cell (PC X) st →
      Eventually ρ.tr (fun st ↦ AtP k X exit (PX X) st ∨ ρ.Stp st) st :=
    fun _ ⟨_, hC⟩ ↦ (cell_next hR hI hp H hC).bindR fun _ h ↦ h.elim
      (fun ⟨_, hT⟩ ↦ (stored_next hR hF hI hp hG H ht hT).bindR fun _ h ↦ h.elim
        (fun ⟨_, hL⟩ ↦ linked_next hR hF hI hp hSp H ht hL) fun h ↦ .done _ (.inr h))
      fun h ↦ .done _ (.inl h)
  refine (entry_ens hR hI hp H ht (entry_at H hv hrsi ht)).bindR fun _ ⟨_, hN⟩ ↦
    (ens_next hR hF hI hp hO H ht hN).bindR fun st h ↦ ?_
  rcases h with ⟨_, hP⟩ | h | h
  · exact (pgSlot_cell hR hI hp H hP).bindR fromCell
  · exact fromCell st h
  · exact .done _ (.inr h)

/-! ## `RowPre` at the exit -/

/-- The frame's bounds: `R` at least 8, the frame's 2800 bytes from it not wrapping. -/
theorem frame_num (H : PPre X) : 8 ≤ X.c.R.toNat ∧ X.c.R.toNat + 2800 ≤ 2 ^ 64 := by
  have hT1 := H.on.rt.1.1
  rw [H.mid.rsp] at hT1
  have hnw : NoWrap (X.c.R - 8#64) 2808 := H.frame.noWrap
  unfold NoWrap at hnw
  rw [ProverX64V3Clmul.KeccakGkr.toNat_sub_of_le (S := 8) (by omega)] at hnw
  omega

theorem toNat_R (H : PPre X) {o : Nat} (ho : o < 2800) :
    (X.c.R + BitVec.ofNat 64 o).toNat = X.c.R.toNat + o := by
  have := frame_num H
  exact ProverX64V3Clmul.KeccakGkr.toNat_add_of_lt (by omega)

theorem inR_iff (H : PPre X) {o n : Nat} (h : o + n ≤ 2800) (hn : 0 < n) {p : BitVec 64} :
    InRange (X.c.R + BitVec.ofNat 64 o) n p ↔
      X.c.R.toNat + o ≤ p.toNat ∧ p.toNat < X.c.R.toNat + o + n := by
  rw [ProverX64V3Clmul.Runtime.inRange_iff (by rw [toNat_R H (by omega)]; have := frame_num H; omega),
    toNat_R H (by omega)]

theorem inSlot_iff (H : PPre X) {p : BitVec 64} :
    InRange (X.c.R - 8#64) 8 p ↔ X.c.R.toNat - 8 ≤ p.toNat ∧ p.toNat < X.c.R.toNat := by
  have := frame_num H
  have e8 : (X.c.R - 8#64).toNat = X.c.R.toNat - 8 :=
    ProverX64V3Clmul.KeccakGkr.toNat_sub_of_le (S := 8) (by omega)
  rw [ProverX64V3Clmul.Runtime.inRange_iff (by omega), e8]
  omega

/-- **A frame byte the piece did not write** (none of the return slot, `32(%rsp)`'s 16 bytes,
`2048(%rsp)`'s 24) holds at the exit what it held at the entry. -/
theorem exit_keep (H : PPre X) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k X.m 8 (Out (pctx X)) NoH exit (PX X) g st) {p : BitVec 64}
    (h1 : X.c.R.toNat ≤ p.toNat + 8) (h2 : p.toNat < X.c.R.toNat + 2800)
    (hn0 : X.c.R.toNat ≤ p.toNat)
    (hn1 : ¬ (X.c.R.toNat + 32 ≤ p.toNat ∧ p.toNat < X.c.R.toNat + 48))
    (hn2 : ¬ (X.c.R.toNat + 2048 ≤ p.toNat ∧ p.toNat < X.c.R.toNat + 2072)) :
    st.data.dmem.get? p = X.m.dmem.get? p := by
  have hg : Gh X g := hA.p.1
  have hN := frame_num H
  have e8 : (X.c.R - 8#64).toNat = X.c.R.toNat - 8 :=
    ProverX64V3Clmul.KeccakGkr.toNat_sub_of_le (S := 8) (by omega)
  obtain ⟨i, hi, hpi⟩ := addr_of_range (b := X.c.R - 8#64) (n := 2808) (a := p) (by omega)
    (by omega)
  have hreg := regions_eq (k := k) (B := exit) (rest := []) rfl hg (d := st.data)
  refine hA.frame p fun h ↦ ?_
  rcases h with ⟨q, hq, b, sz, hb, hq1, hq2⟩ | h | h | h
  · rw [hreg] at hb
    simp only [exit, mkCut, dirtyRs, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl <;>
      simp only [List.map_nil, List.getElem?_cons_zero, List.getElem?_cons_succ,
        Option.some.injEq, Prod.mk.injEq] at hb <;> obtain ⟨rfl, rfl⟩ := hb <;>
      dsimp only at hq1 hq2
    · omega
    · omega
    · omega
    · have hap : Apart (X.c.R - 8#64) 2808 X.c.sa 272 := H.frame.seg _ List.mem_cons_self
      unfold Apart at hap
      rw [e8] at hap
      omega
  · exact h
  · rw [hpi] at h
    exact FrameAddress.out_frame (hframe H) i hi h
  · have hm : (X.m.dmem.get? (X.c.R - 8#64 + BitVec.ofNat 64 i)).isSome := H.frame.mapped i hi
    rw [← hpi] at hm
    unfold Unm at h
    rw [Option.isNone_iff_eq_none] at h
    rw [h] at hm
    cases hm

/-- A word of the frame at `R + o` the piece did not write: kept from the entry. -/
theorem exit_word (H : PPre X) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k X.m 8 (Out (pctx X)) NoH exit (PX X) g st) {o n v : Nat}
    (hw : WordAt X.m.dmem (X.c.R + BitVec.ofNat 64 o) n v) (hon : o + n ≤ 2800)
    (hd : o + n ≤ 32 ∨ (48 ≤ o ∧ o + n ≤ 2048) ∨ 2072 ≤ o) :
    WordAt st.data.dmem (X.c.R + BitVec.ofNat 64 o) n v := by
  refine WordAt.of_agree hw fun i hi ↦ ?_
  have hN := frame_num H
  have e : (X.c.R + BitVec.ofNat 64 o + BitVec.ofNat 64 i).toNat = X.c.R.toNat + o + i := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, toNat_R H (by omega), Nat.add_assoc]
  exact exit_keep H hA (by omega) (by omega) (by omega) (by omega) (by omega)

/-- **`RowPre` at the exit**: `put(c, v)` done, RBX `c + 1`. -/
theorem rowPre_of {ks : Nat × Nat} (H : PPre X) (ht : X.t = X.ac) (hnb : X.s.seg.nbump = 2)
    (hfit : CountsFit 1 X.s) (hks : CntsAt X.c ks X.m) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k X.m 8 (Out (pctx X)) NoH exit (PX X) g st) :
    RowPre X.c X.isXor X.ac ks (X.s.put X.t X.v) st.data := by
  obtain ⟨hg, hdf, σ2, h2, tb2, hs, -⟩ := hA.p
  have M := H.mid
  have hN := frame_num H
  have hc : X.t < 2 ^ 28 := ht ▸ M.acLt
  have hkp := ProverAsm.Model.Segments.SegMem.keeps_put X.s X.t X.v
  have hw : ∀ {o n v : Nat}, WordAt X.m.dmem (X.c.R + BitVec.ofNat 64 o) n v → o + n ≤ 2800 →
      (o + n ≤ 32 ∨ (48 ≤ o ∧ o + n ≤ 2048) ∨ 2072 ≤ o) →
      WordAt st.data.dmem (X.c.R + BitVec.ofNat 64 o) n v := fun h h1 h2 ↦ exit_word H hA h h1 h2
  have hseg : WordAt st.data.dmem X.c.R 8 X.c.sa.toNat := by
    have h0 : WordAt X.m.dmem (X.c.R + BitVec.ofNat 64 0) 8 X.c.sa.toNat := by
      rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]; exact M.segW
    have := hw h0 (by decide) (by decide)
    rwa [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at this
  -- The piece's writes: the callees' stack, the return slot, its frame ranges, off the rows.
  have hW : ∀ p, WP X putFr p → scratchRet X.c.m0 (X.c.S + 8) p ∨
      (InRange (frameReg X.c.R).1 (frameReg X.c.R).2 p ∧ ¬ rowsArea X.c.R p) := by
    intro p hp
    have hnr : ∀ (o n : Nat), 0 < n → o + n ≤ 1152 ∨ 1456 ≤ o → o + n ≤ 2800 →
        InRange (X.c.R + BitVec.ofNat 64 o) n p → ¬ rowsArea X.c.R p := fun o n hn ho hon hin hr ↦ by
      have h1 := (inR_iff H hon hn).1 hin
      have h2 := (inR_iff H (o := 1152) (n := 304) (by decide) (by decide)).1 (rowsArea_wide hr)
      omega
    rcases hp with h | h | ⟨q, hq, hin⟩
    · refine .inl ?_
      unfold scratchRet at h ⊢
      rwa [M.entry.1, ← M.rsp]
    · refine .inr ⟨slot_frame H h, fun hr ↦ ?_⟩
      have h1 := (inSlot_iff H).1 h
      have h2 := (inR_iff H (o := 1152) (n := 304) (by decide) (by decide)).1 (rowsArea_wide hr)
      omega
    · refine .inr ⟨putFr_in H q hq p hin, ?_⟩
      simp only [putFr, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      · exact hnr 32 16 (by decide) (by decide) (by decide) hin
      · exact hnr 2048 24 (by decide) (by decide) (by decide) hin
  refine ⟨Mid.of_step M H.step H.rows H.on H.frame H.lk H.rowsOff hs hW
      (fun p h ↦ WP_ro H (putFr_in H) h) hkp.1 hkp.2
      (cut_rsp (B := exit) (rest := []) rfl rfl hA hg) hdf
      ((hA.m.regs .r15 _ rfl).trans (hA.fixed.regs .r15)) (fun p hp hfw ↦ ?_)
      (hw M.acW (by decide) (by decide)) (hw M.acW48 (by decide) (by decide))
      (hw M.tag (by decide) (by decide)) hseg (hw M.pendW (by decide) (by decide))
      (hw M.fixW (by decide) (by decide)), ?_,
    ⟨hw hks.a (by decide) (by decide), hw hks.b (by decide) (by decide), hks.aLt, hks.bLt⟩,
    by rw [ProverAsm.Model.Segments.SegMem.put_nbump]; exact hnb,
    fun j ↦ by rw [ProverAsm.Model.Segments.SegMem.put_count]; exact hfit j⟩
  · -- A frame byte outside what the handler writes: not the piece's.
    have hF : X.c.R.toNat - 8 ≤ p.toNat ∧ p.toNat < X.c.R.toNat - 8 + 2808 := by
      have e8 : (X.c.R - 8#64).toNat = X.c.R.toNat - 8 :=
        ProverX64V3Clmul.KeccakGkr.toNat_sub_of_le (S := 8) (by omega)
      have hp' : InRange (X.c.R - 8#64) 2808 p := hp
      have hnw : NoWrap (X.c.R - 8#64) 2808 := H.frame.noWrap
      have := (ProverX64V3Clmul.Runtime.inRange_iff hnw).1 hp'
      rw [e8] at this
      exact this
    have hfw' : ∀ q ∈ [((24 : Nat), (24 : Nat)), (2048, 32)],
        ¬ InRange (X.c.R + BitVec.ofNat 64 q.1) q.2 p := fun q hq hin ↦ hfw (.inr ⟨q, by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
          rcases hq with rfl | rfl <;> simp, hin⟩)
    refine exit_keep H hA (by omega) (by omega) ?_ ?_ ?_
    · by_contra hlt
      exact hfw (.inl ((inSlot_iff H).2 ⟨by omega, by omega⟩))
    · intro h
      exact hfw' (24, 24) (by simp) ((inR_iff H (by decide) (by decide)).2 ⟨by omega, by omega⟩)
    · intro h
      exact hfw' (2048, 32) (by simp) ((inR_iff H (by decide) (by decide)).2 ⟨by omega, by omega⟩)
  · -- RBX `c + 1`.
    have hrbx := hA.m.regs .rbx ac1 rfl
    show (st.data.regs.get64 .rbx).toNat = _
    rw [hrbx, show ac1 = ac1' from rfl, add1_eval (c := X.t) hg.t (by omega), FrameAddress.toNat_ofNat_lt (by omega), ht]

/-- **`put`'s contract** (9167 → 9257). -/
theorem put_spec (hR : ρ.Ok) (hF : ρ.Full) {c : OpCtx} (hI : HIn ρ c.toHCtx) (hp : Placed code k) {isXor : Bool} (hO : OverE ρ c.rt c.S)
    (hG : GrowOneE ρ ProverAsm.Statement.RawVec.eventGrowOneSym 32 8
      c.rt c.S) (hSp : SpreadE ρ c.rt c.S) : PutSpec ρ k c isXor := by
  intro ac ks s v m Hop hsr hroom hpre
  obtain ⟨σ1, h1, tb1, H⟩ := exists_ppre (t := ac) (v := v) hpre.toMid
  exact (put_run (X := ⟨c, isXor, ac, ac, s, v, m, σ1, h1, tb1⟩) hR hF (hI.of_segStep Hop.toPieceCore H.step hsr hroom) hp hO hG hSp H rfl hpre.val
    hpre.rsi).monoR fun _ h ↦ h.imp (fun ⟨_, hA⟩ ↦ ⟨hA.pc, rowPre_of H rfl hpre.nbump hpre.fit hpre.cnts hA⟩) id

end

#guard_axioms put_spec

end ProverX64V3Clmul.Execute.SegWalk.Arith.Put
