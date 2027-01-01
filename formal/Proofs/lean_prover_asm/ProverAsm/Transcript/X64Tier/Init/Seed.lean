module

public import ProverAsm.Transcript.X64Tier.Init.Kit
public import ProverAsm.Transcript.X64Tier.Init.Walks
public import Elf.X64.Sym.Cfg.Frame

/-!
# `ProverState::new` inlined into `cpu::prove_execution`: from the start to `duplex`'s return

`seed_step`: from `InitPre` at directive 2950 the walk `w0` writes the seed's lanes into the state at `480(%rsp)` and
calls `duplex`; its contract on raw lanes (`DuplexRawSpec`) returns at 2982 with that state the specification's initial
sponge (`Mid`).
-/

namespace ProverAsm.Transcript.X64Tier.Init

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Contract.Transcript
open ProverAsm.Statement.Commit.X64 (frameAt)
open ProverAsm.Statement.Transcript ProverAsm.Statement.TranscriptTier
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.KeccakHash
open ProverX64V3Clmul.Prove.CpuProveExecution (code)

public section

/-- **After `duplex`**: what the start keeps, the state at `480(%rsp)` the initial sponge, the spilled words. -/
structure Mid (S : Nat) (iv pi : Digest256) (m d : MachineData) : Prop where
  df : d.df = false
  rsp : rspOf d = rspOf m
  saved : Saved m d
  fs : FsAt d.dmem (frameAt m 480) (seeded iv pi)
  words : ∀ w ∈ initWords pi m, ∀ i < 8, d.dmem.get? (frameAt m (w.1 + i)) = some (byteOf w.2 i)
  same : SameOutside m.dmem d.dmem fun p ↦ scratch m S p ∨ InRegions (initFrame m) p

/-- The ghosts at the start: the fixed ones, the bases of the IV and of the public input, their lanes. -/
@[expose] def g0 (iv pi : Digest256) (m : MachineData) (j : Nat) : BitVec 64 :=
  if j < 18 then fixedG m 8 j else
  match j with
  | 18 => ivAddr m
  | 19 => reg m .r9
  | 20 => iv[0].toBitVec
  | 21 => iv[1].toBitVec
  | 22 => iv[2].toBitVec
  | 23 => iv[3].toBitVec
  | 24 => pi[0].toBitVec
  | 25 => pi[1].toBitVec
  | 26 => pi[2].toBitVec
  | 27 => pi[3].toBitVec
  | _ => 0

theorem g0_reg (iv pi : Digest256) (m : MachineData) (r : Reg64) : g0 iv pi m r.idx = reg m r := by
  unfold g0
  rw [ite_eq_left (by cases r <;> decide)]
  exact fixedG_reg m 8 r

/-- A lane of a digest's list. -/
theorem toList_getD (d : Digest256) {t : Nat} (ht : t < 4) : d.toList.getD t 0 = d[t] := by
  simp [ht]

/-- The seed's words are the walk's values. -/
theorem seed_eval [Kraken.Labels] {iv pi : Digest256} {m : MachineData} {env : Env}
    (hv : ∀ j, (Sym.var j).eval env = g0 iv pi m j) : ∀ t < 26,
    (seedS t).eval env = ((seedWords iv pi).getD t 0).toBitVec := by
  intro t ht
  unfold seedS
  by_cases h8 : t < 8
  · rw [ite_eq_left h8, hv]
    interval_cases t <;> simp [g0, seedWords]
  · rw [ite_eq_right h8, seedWords, List.getD_eq_getElem?_getD,
      List.getElem?_append_right (by simp; omega), List.getElem?_replicate]
    split <;> rfl

section
variable [Host] {k : Nat} {S : Nat} {iv pi : Digest256} {m : MachineData}

theorem c0_regions (k : Nat) (iv pi : Digest256) (m : MachineData) : (c0.envAt k (g0 iv pi m) m).regions =
    [(Fragment.fragBase m, 2896), (ivAddr m, 32), (reg m .r9, 48)] := rfl

/-- The start's regions: the frame, apart from the two read-only ones. -/
theorem c0_wf (h : InitPre S iv pi m) (hS : 8 ≤ S) : (c0.envAt k (g0 iv pi m) m).WFRo := by
  have h1 := h.stack.1
  have hfb := Fragment.fragBase_toNat (m := m) (by omega)
  have hsub := Fragment.sub_toNat h1
  have hnw := h.noWrap
  have hiv : (ivAddr m, digestSize) ∈ initReads m := by simp [initReads]
  have hpi : (reg m .r9, 48) ∈ initReads m := by simp [initReads]
  have n1 := h.readsNoWrap _ hiv
  have n2 := h.readsNoWrap _ hpi
  have a1 := h.readsApart _ hiv
  have a2 := h.readsApart _ hpi
  have hd : digestSize = 32 := rfl
  unfold NoWrap at hnw n1 n2
  unfold Apart at a1 a2
  simp only [hsub] at n1 n2 a1 a2
  refine ⟨fun r b n hr => ?_, fun r b n hr => ?_, fun r r' b b' n n' hro hne hr hr' => ?_⟩
  · rw [c0_regions] at hr
    match r, hr with
    | 0, hr => cases hr; rw [hfb]; omega
    | 1, hr => cases hr; omega
    | 2, hr => cases hr; omega
    | _ + 3, hr => cases hr
  · rw [c0_regions] at hr
    match r, hr with
    | 0, hr => cases hr; exact frame_mapped h.stack hS h.frame
    | 1, hr =>
      cases hr
      have := BytesAt.mapped h.iv
      rwa [NativeProver.Transcript.length_digestBytes] at this
    | 2, hr =>
      cases hr
      have := BytesAt.mapped h.pi
      rwa [piBytes, length_words] at this
    | _ + 3, hr => cases hr
  · have hro : r ∉ [1, 2] := hro
    rw [c0_regions] at hr hr'
    match r, r', hr, hr' with
    | 0, 0, _, _ => exact absurd rfl hne
    | 0, 1, hr, hr' => cases hr; cases hr'; rw [hfb]; omega
    | 0, 2, hr, hr' => cases hr; cases hr'; rw [hfb]; omega
    | 0, _ + 3, _, hr' => cases hr'
    | 1, _, _, _ => exact absurd (by simp) hro
    | 2, _, _, _ => exact absurd (by simp) hro
    | _ + 3, _, hr, _ => cases hr

/-- The start's state is the cut's. -/
theorem c0_match (h : InitPre S iv pi m) : Match (c0.envAt k (g0 iv pi m) m) c0.S m := by
  have hb0 : (c0.envAt k (g0 iv pi m) m).base 0 = Fragment.fragBase m := rfl
  have hb1 : (c0.envAt k (g0 iv pi m) m).base 1 = ivAddr m := rfl
  have hb2 : (c0.envAt k (g0 iv pi m) m).base 2 = reg m .r9 := rfl
  have hiv : ∀ t < 4, ∀ i < 8, m.dmem.get? (ivAddr m + BitVec.ofNat 64 (8 * t + i)) =
      some (byteOf (iv.toList.getD t 0).toBitVec i) := fun t ht i hi =>
    word_of_table (ws := iv.toList) h.iv (by simpa using ht) hi
  have hpi : ∀ t < 6, ∀ i < 8, m.dmem.get? (reg m .r9 + BitVec.ofNat 64 (8 * t + i)) =
      some (byteOf ((piWords pi).getD t 0).toBitVec i) := fun t ht i hi => word_of_table h.pi ht hi
  refine Cut2.match_of (fun q hq => ?_) (fun w hw i hi => ?_) (fun q hq => by simp [c0] at hq)
    (fun q hq => by simp [c0] at hq) (fun q hq => by simp [c0] at hq) (fun q hq => by simp [c0] at hq)
  · simp only [c0, savedR, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · show rspOf m = Fragment.fragBase m + BitVec.ofInt 64 8
      exact (BitVec.sub_add_cancel _ _).symm
    · show reg m .rbp = ivAddr m + BitVec.ofInt 64 (-184)
      unfold ivAddr
      bv_omega
    · show reg m .r9 = reg m .r9 + BitVec.ofInt 64 0
      exact (BitVec.add_zero _).symm
    all_goals exact (g0_reg iv pi m _).symm
  · simp only [c0, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (hiv 0 (by decide) i hi).trans (by rw [toList_getD iv (by decide)]; rfl)
    · exact (hiv 1 (by decide) i hi).trans (by rw [toList_getD iv (by decide)]; rfl)
    · exact (hiv 2 (by decide) i hi).trans (by rw [toList_getD iv (by decide)]; rfl)
    · exact (hiv 3 (by decide) i hi).trans (by rw [toList_getD iv (by decide)]; rfl)
    · exact hpi 0 (by decide) i hi
    · exact hpi 1 (by decide) i hi
    · exact hpi 2 (by decide) i hi
    · exact hpi 3 (by decide) i hi
    · exact hpi 4 (by decide) i hi
    · exact hpi 5 (by decide) i hi

/-- A byte `w0` writes is the return slot's or a frame slot's. -/
theorem lim0_addr {a : BitVec 64} (h8 : 8 ≤ (rspOf m).toNat) (ha : InLim (c0.envAt k (g0 iv pi m) m) lim0 a) :
    ((rspOf m).toNat - 8 ≤ a.toNat ∧ a.toNat < (rspOf m).toNat) ∨ ∃ s ∈ initSlots,
      (rspOf m).toNat + s.1 ≤ a.toNat ∧ a.toNat < (rspOf m).toNat + s.1 + s.2 := by
  obtain ⟨q, hq, h1, h2⟩ := lim_addr (m := m) rfl h8 (by decide) ha
  have hall : ∀ q ∈ lim0, (q.2.1 = 0 ∧ q.2.2 = 8) ∨
      ∃ s ∈ initSlots, s.1 + 8 ≤ q.2.1 ∧ q.2.2 ≤ s.1 + s.2 + 8 := by decide
  rcases hall q hq with ⟨h3, h4⟩ | ⟨s, hs, h3, h4⟩
  · exact .inl (by omega)
  · exact .inr ⟨s, hs, by omega, by omega⟩

/-- **From the start to `duplex`'s return.** -/
theorem seed_step (hp : Placed code k) (hD : DuplexRawSpec) (hS : duplexStack + 8 ≤ S) (h : InitPre S iv pi m) :
    Eventually (step1 Host.exe) (fun st ↦ st.pc = Host.addrOf (k + 2982) ∧ Mid S iv pi m st.data)
      ⟨m, Host.addrOf (k + 2950)⟩ := by
  have hDS : duplexStack = 296 := rfl
  have h1 := h.stack.1
  have h2 := h.stack.2.1
  have hnw := h.noWrap
  have hwf := c0_wf (k := k) h (by omega)
  have hv : ∀ j, (Sym.var j).eval (c0.envAt k (g0 iv pi m) m) = g0 iv pi m j := fun _ => rfl
  have h0 : (c0.envAt k (g0 iv pi m) m).regions[0]? = some (Fragment.fragBase m, 2896) := rfl
  refine walk_then hp w0 hwf ⟨rfl, trivial⟩ (st := ⟨m, Host.addrOf (k + 2950)⟩) rfl (c0_match h)
    ⟨fun st1 ⟨hm, _, hpc⟩ => ?_, trivial⟩
  obtain ⟨rdi, rsi, rsp, rbp, rsv⟩ := w0_regs
  have hsl : ∀ {o : Nat}, o < 2888 → (frameAt m o).toNat = (rspOf m).toNat + o := fun ho => slotN hnw ho
  have hptr : ∀ o : Nat, 8 ≤ o → (Sym.ptr 0 (o : Int)).eval (c0.envAt k (g0 iv pi m) m) = frameAt m (o - 8) :=
    fun o ho => by
      show Fragment.fragBase m + BitVec.ofInt 64 (o : Int) = _
      rw [BitVec.ofInt_natCast]
      exact frag_at m ho
  have hrdi : reg st1.data .rdi = frameAt m 1344 := (hm.regs _ _ rdi).trans (hptr 1352 (by decide))
  have hrsi : reg st1.data .rsi = frameAt m 480 := (hm.regs _ _ rsi).trans (hptr 488 (by decide))
  have hrsp : rspOf st1.data = Fragment.fragBase m := (hm.regs _ _ rsp).trans (BitVec.add_zero _)
  have hfb := Fragment.fragBase_toNat (m := m) (by omega)
  have hk1 : Kept m.dmem st1.data.dmem := hm.kept_ro hwf
  have hs1 : SameOutside m.dmem st1.data.dmem (InLim (c0.envAt k (g0 iv pi m) m) lim0) :=
    hm.sameOutside_within hwf w0_writes
  have hframe : Mapped st1.data.dmem (Fragment.fragBase m) 2896 := fun i hi =>
    hk1 _ (frame_mapped h.stack (by omega) h.frame i hi)
  have hslot : ∀ o n, o + n ≤ 2888 → Mapped st1.data.dmem (frameAt m o) n := fun o n hon i hi => by
    have := hframe (o + i + 8) (by omega)
    rwa [frag_at m (by omega), show o + i + 8 - 8 = o + i by omega, ← frame_add] at this
  -- the seed's state
  have hraw : RawFsAt st1.data.dmem (frameAt m 480) none (seedInput iv pi) 0 := by
    refine rawFs_seed (fun i hi => ?_) ?_ fun t ht i hi => ?_
    · rw [frame_add]
      exact slot_written h0 hm (by decide) w0_seed.1 i hi
    · rw [frame_add]
      exact hslot 488 24 (by decide)
    · rw [frame_add, show 480 + (32 + (8 * t + i)) = 512 + 8 * t + i by omega, ← seed_eval hv t ht]
      exact slot_written h0 hm (by omega) (w0_seed.2 t ht) i hi
  have hbase : (rspOf st1.data - BitVec.ofNat 64 duplexStack).toNat = (rspOf m).toNat - 304 := by
    rw [hrsp, Fragment.sub_toNat (by rw [hfb]; omega), hfb]; omega
  have hrcM : (Statement.TranscriptTier.rcAddr, rcSize) ∈ initReads m := by simp [initReads]
  have hpre : DuplexRawPre none (seedInput iv pi) 0 st1.data := by
    refine ⟨hm.df.trans h.df, ⟨by rw [hrsp, hfb]; omega, by rw [hrsp, hfb]; omega, fun i hi => ?_⟩, ?_, hrsi ▸ hraw,
      by rw [hrdi]; exact hslot 1344 24 (by decide), ?_⟩
    · refine hk1 _ ?_
      have := h.stack.2.2 (S - 304 + i) (by omega)
      rwa [show rspOf m - BitVec.ofNat 64 S + BitVec.ofNat 64 (S - 304 + i) =
        rspOf st1.data - BitVec.ofNat 64 duplexStack + BitVec.ofNat 64 i from BitVec.eq_of_toNat_eq (by
          rw [toNat_add_ofNat _ _ (by rw [Fragment.sub_toNat h1]; omega), Fragment.sub_toNat h1,
            toNat_add_ofNat _ _ (by rw [hbase]; omega), hbase]; omega)] at this
    · refine BytesAt.keep h.rc hs1 fun i hi hl => ?_
      have hi' : i < rcSize := length_rc ▸ hi
      have hoff := reads_off h hrcM hi'
      simp only at hoff
      generalize Statement.TranscriptTier.rcAddr + BitVec.ofNat 64 i = a at hoff hl
      unfold NoWrap at hnw
      rcases lim0_addr (by omega) hl with hl | ⟨s, hs, hl⟩
      · exact hoff ⟨by omega, by omega⟩
      · have hall : ∀ s ∈ initSlots, s.1 + s.2 ≤ 2888 := by decide
        have := hall s hs
        exact hoff ⟨by omega, by omega⟩
    · have n3 := h.readsNoWrap _ hrcM
      have a3 := h.readsApart _ hrcM
      have hsub := Fragment.sub_toNat h1
      have e1 := hsl (o := 480) (by decide)
      have e2 := hsl (o := 1344) (by decide)
      have hRS : rcSize = 192 := rfl
      have hSS : stateSize = 240 := rfl
      have hXS : scalarSize = 24 := rfl
      unfold NoWrap at hnw n3
      unfold Apart at a3
      show Statement.TranscriptTier.Disjoint [(rspOf st1.data - BitVec.ofNat 64 duplexStack, duplexStack + 8),
        (Statement.TranscriptTier.rcAddr, rcSize), (reg st1.data .rsi, stateSize), (reg st1.data .rdi, scalarSize)]
      rw [hrsi, hrdi]
      generalize Statement.TranscriptTier.rcAddr = rc at n3 a3 ⊢
      refine disjoint4_iff.mpr ⟨⟨?_, n3, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        (first | unfold NoWrap | unfold Apart) <;> simp only [hsub] at a3 <;> omega
  refine call_leaf hpc (hD none (seedInput iv pi) 0) hpre fun st2 hpc2 hsp2 hq => .done _ ⟨hpc2, ?_⟩
  obtain ⟨-, hfs2, hso, hsv, hdf2⟩ := hq
  rw [hrsi] at hfs2
  rw [hrsi, hrdi] at hso
  -- what `duplex` writes: its stack, the state, the challenge
  have hduplex : ∀ a, InRange (frameAt m 480) stateSize a ∨ InRange (frameAt m 1344) scalarSize a ∨
      scratch st1.data duplexStack a → ((rspOf m).toNat ≤ a.toNat + 304 ∧ a.toNat + 8 < (rspOf m).toNat) ∨
        ((rspOf m).toNat + 480 ≤ a.toNat ∧ a.toNat < (rspOf m).toNat + 720) ∨
        ((rspOf m).toNat + 1344 ≤ a.toNat ∧ a.toNat < (rspOf m).toNat + 1368) :=
    fun a ha => duplex_addr hnw hrsp (by omega) ha
  refine ⟨hdf2, hsp2.trans (by rw [hrsp]; exact BitVec.sub_add_cancel _ _), ⟨fun r hr => ?_, hk1.trans hsv.2⟩, hfs2,
    fun w hw i hi => ?_, (hs1.trans hso).mono fun a ha => ?_⟩
  · refine (hsv.1 r hr).trans ?_
    have hkeep : ∀ r : Reg64, (r, Sym.var r.idx) ∈ savedR → st1.data.regs.get64 r = m.regs.get64 r := fun r hq =>
      (hm.regs _ _ (rsv _ hq)).trans (g0_reg iv pi m r)
    match r, hr with
    | .rbx, _ => exact hkeep .rbx (by simp [savedR])
    | .r12, _ => exact hkeep .r12 (by simp [savedR])
    | .r13, _ => exact hkeep .r13 (by simp [savedR])
    | .r14, _ => exact hkeep .r14 (by simp [savedR])
    | .r15, _ => exact hkeep .r15 (by simp [savedR])
    | .rbp, _ =>
      refine (hm.regs _ _ rbp).trans ?_
      show m.regs.get64 .rbp + 184#64 + BitVec.ofInt 64 (-184) = m.regs.get64 .rbp
      rw [BitVec.add_assoc, show 184#64 + BitVec.ofInt 64 (-184) = 0#64 by decide, BitVec.add_zero]
  · -- the spilled words
    have hwS : ∃ s ∈ slotS, s.1 = w.1 ∧ s.2.eval (c0.envAt k (g0 iv pi m) m) = w.2 := by
      have hr8 : g0 iv pi m 8 = reg m .r8 := g0_reg iv pi m .r8
      simp only [initWords, List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨(896, .var 8), by decide, rfl, hr8⟩
      · exact ⟨(904, .var 27), by decide, rfl, rfl⟩
      · exact ⟨(912, .var 24), by decide, rfl, rfl⟩
      · exact ⟨(1336, .var 25), by decide, rfl, rfl⟩
      · exact ⟨(128, .var 26), by decide, rfl, rfl⟩
      · exact ⟨(112, .ptr 0 1352), by decide, rfl, hptr 1352 (by decide)⟩
      · exact ⟨(144, .ptr 0 488), by decide, rfl, hptr 488 (by decide)⟩
    obtain ⟨⟨o, v⟩, hs, ho, hval⟩ := hwS
    simp only at ho hval
    subst ho
    have hall : ∀ s ∈ slotS, s.1 + 8 ≤ 2888 ∧ (s.1 + 8 ≤ 480 ∨ 720 ≤ s.1 ∧ s.1 + 8 ≤ 1344) := by decide
    obtain ⟨hle, hoff⟩ := hall _ hs
    simp only at hle hoff
    rw [hso _ fun ha => ?_, slot_written h0 hm hle (w0_slots _ hs) i hi, hval]
    have := hsl (o := w.1 + i) (by omega)
    have := hduplex _ ha
    omega
  · rcases ha with ha | ha
    · rcases lim0_addr (by omega) ha with ha | ⟨s, hs, ha⟩
      · exact .inl ((scratch_iff h1).mpr (by omega))
      · exact .inr (inFrame hnw hs ha.1 ha.2)
    · rcases hduplex a ha with ha | ha | ha
      · exact .inl ((scratch_iff h1).mpr (by omega))
      · exact .inr (inFrame hnw (o := 480) (n := 240) (by decide) (by omega) (by omega))
      · exact .inr (inFrame hnw (o := 1336) (n := 32) (by decide) (by omega) (by omega))

end

end

end ProverAsm.Transcript.X64Tier.Init
