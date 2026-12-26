module

public import ProverX64V3Clmul.Trace.Append.Joins

/-!
# The link after a table's dispatch, but its pool (x86-64)

A table's dispatch, from its entry (memory `dE`, the runtime at `σL`) to its end (memory `d`, the
runtime at `σd`), writes only the frame and the stack below it, the runtime's bytes and the unmapped,
the table's chunks' header and old buffer, `IN_TASK` and, with two threads, the pool's memory; the
runtime owns or hands out only such bytes (`DMove`). `LinkNP.of_move` carries the link before the
table (`Link`) across it: the link after the table but its pool (`LinkNP`), given the frame's words
the later tables read and the workers' array.
-/

namespace ProverX64V3Clmul.Trace.Append

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Runtime ProverX64V3Clmul.Trace
open ProverX64V3Clmul.Execute.RowSetAppend ProverAsm.Statement.TranscriptTier ProverAsm.Statement.RawVec

@[expose] public section

theorem AGhost.FreshN.succ {A : AGhost} {n : Nat} {m0 : MachineData} {q : BitVec 64}
    (h : A.FreshN n m0 q) : A.FreshN (n + 1) m0 q := by
  rcases h with h | ⟨t, ht, h⟩
  · exact .inl h
  · exact .inr ⟨t, by omega, h⟩

theorem hdr_wr {hb q : BitVec 64} (h : hdr hb q) : InRange hb 32 q := by
  unfold hdr InRange at *
  omega

section
variable [Kraken.Labels]

/-- **What table `tb`'s dispatch may write**, from its entry memory `dE`, the runtime at `σL`: the
frame and the stack below it, the runtime's bytes and the unmapped, the table's chunks' header and
old buffer, `IN_TASK`, with two threads the pool's memory. -/
def DW (S : Nat) (A : AGhost) (tb : Tbl) (σL : RtState) (dE : DataMem) (q : BitVec 64) : Prop :=
  low A.F S q ∨ σL.own q ∨ (dE.get? q).isNone ∨ hdr (A.sf + BitVec.ofNat 64 tb.H) q ∨
    InRegions ((A.g tb).hc0.block 24) q ∨ InRange A.it 1 q ∨ (2 ≤ A.T ∧ PoolMem A.p A.wp A.T dE q)

/-- **Table `tb`'s dispatch**, from its entry (memory `dE`, the runtime at `σL`) to its end (memory
`d`, the runtime at `σd`): data memory kept, memory changed only in `DW`; the runtime owning only
bytes it owned, unmapped ones or the old buffer's, every block live at the entry but the old buffer
still live, a block live since made of such bytes; the frame and the stack below it neither the
runtime's nor in a live block; the threads the same. -/
structure DMove (S : Nat) (A : AGhost) (tb : Tbl) (σL : RtState) (dE : DataMem) (σd : RtState)
    (d : DataMem) : Prop where
  kept : Kept dE d
  same : SameOutside dE d (DW S A tb σL dE)
  own : ∀ q, σd.own q → σL.own q ∨ (dE.get? q).isNone ∨ InRegions ((A.g tb).hc0.block 24) q
  live : ∀ b ∈ σL.live, b ∉ (A.g tb).hc0.block 24 → b ∈ σd.live
  grow : ∀ b ∈ σd.live, b ∉ σL.live → ∀ q, InRange b.1 b.2 q →
    σL.own q ∨ (dE.get? q).isNone ∨ InRegions ((A.g tb).hc0.block 24) q
  low : ∀ q, low A.F S q → ¬ σd.own q ∧ ¬ InLive σd q
  thr : SameThreads σL σd

theorem LineOff.succ {S n : Nat} {A : AGhost} {m0 : MachineData} {q : BitVec 64} (h : LineOff S n A m0 q) :
    LineOff S (n + 1) A m0 q :=
  ⟨h.1, h.2.1, fun t ht ↦ h.2.2.1 t (by omega), h.2.2.2⟩

namespace AppendPre

variable {rt : Runtime} {S Sw Sd : Nat} {A : AGhost} {m0 : MachineData}
  (hpre : AppendPre rt S Sw Sd A m0)
include hpre

/-- The table's chunks' header is a byte the table's dispatch keeps. -/
theorem hdr_kd (tb : Tbl) {q : BitVec 64} (hq : hdr (A.sf + BitVec.ofNat 64 tb.H) q) : A.Kd tb q :=
  (hpre.thyp tb).zKeep q ((hpre.rtab tb).zHdr q hq)

/-- The saved registers' words are in the frame through the return address. -/
theorem upper_232 {q : BitVec 64} (hq : upper A.F q) : InRange (A.F - 8#64) 232 q := by
  obtain ⟨eF, hF, hlo, -⟩ := hpre.pro.nums
  have := upper_nums hF hq
  exact (Runtime.inRange_iff (by omega)).mpr (by omega)

/-- **The link after table `tb`, but its pool**, from the link before it at the dispatch's entry
`dE` (the runtime at `σL`) and the dispatch's move (`DMove`) to its end `d` (the runtime at `σd`),
given the workers' array, the parts, their end and their count at `d`. -/
theorem linkNP_of_move (tb : Tbl) {σL σd : RtState} {dE d : DataMem}
    (hl : Link rt S tb.idx A m0 σL dE) (hm : DMove S A tb σL dE σd d)
    (hwk : 2 ≤ A.T → ProverAsm.Runtime.Woken A.T A.wp A.σ0.thr m0.dmem d)
    (ha0 : 2 ≤ A.T → ∀ q, InRange A.wp workerBytes q → d.get? q = m0.dmem.get? q)
    (hwpp : tb.idx + 1 ≤ Tbl.kec.idx → WordAt d (slot A.F 88) 8 A.Q0.pp.toNat)
    (hwlast : tb.idx + 1 ≤ Tbl.kec.idx → WordAt d (slot A.F 128) 8 (A.Q0.ent A.Q0.P).toNat)
    (hwP : WordAt d (slot A.F 152) 8 A.Q0.P) :
    LinkNP rt S (tb.idx + 1) A m0 σd d := by
  obtain ⟨eF, hF224, hlo, hrsp0⟩ := hpre.pro.nums
  have hFF : FrameFit S A.F := (hpre.thyp .xor).frame
  have hKX : ∀ t q, (A.g t).K q → A.Kd .xor q := fun t q hq ↦ ⟨t, Nat.zero_le _, hq⟩
  have hKlow : ∀ t q, (A.g t).K q → ¬ low A.F S q := fun t q hq ↦ (hpre.thyp .xor).keepLow q (hKX t q hq)
  have hKdE : ∀ t q, (A.g t).K q → (dE.get? q).isSome := fun t q hq ↦
    hl.kept q ((hpre.thyp .xor).keepMapped q (hKX t q hq))
  have hpm : 2 ≤ A.T → ∀ q, PoolMem A.p A.wp A.T dE q → A.PoolX m0.dmem q := fun h2 q h ↦
    (poolR_of_woken (hl.woken h2) (hl.arr0 h2) h).toX
  have hnone : ∀ {q : BitVec 64}, (dE.get? q).isSome → (dE.get? q).isNone → False := fun h1 h2 ↦ by
    rw [Option.isNone_iff_eq_none] at h2; rw [h2] at h1; cases h1
  -- The old buffer is live at the entry; its bytes are the table's kept ones.
  have hbuf : ∀ q, InRegions ((A.g tb).hc0.block 24) q → InLive σL q := fun q ⟨b, hb, hin⟩ ↦
    by obtain ⟨t, ht, hbt⟩ := A.of_mem_Bd ((hpre.rtab tb).bBuf b hb); exact ⟨b, hl.bLive t ht b hbt, hin⟩
  have hbufK : ∀ q, InRegions ((A.g tb).hc0.block 24) q → ∃ t, tb.idx ≤ t.idx ∧ (A.g t).K q :=
    fun q h ↦ hpre.hc0_kd tb h
  -- A byte neither the runtime's at the entry, unmapped, nor the old buffer's, stays off the runtime
  -- and, if in no live block at the entry, in none at the end.
  have hoff : ∀ q, ¬ σL.own q → (dE.get? q).isSome → ¬ InRegions ((A.g tb).hc0.block 24) q →
      ¬ σd.own q ∧ (¬ InLive σL q → ¬ InLive σd q) := fun q h1 h2 h3 ↦ by
    refine ⟨fun ho ↦ ?_, fun hn ⟨b, hb, hin⟩ ↦ ?_⟩
    · rcases hm.own q ho with h | h | h
      · exact h1 h
      · exact hnone h2 h
      · exact h3 h
    · by_cases hbL : b ∈ σL.live
      · exact hn ⟨b, hbL, hin⟩
      · rcases hm.grow b hb hbL q hin with h | h | h
        · exact h1 h
        · exact hnone h2 h
        · exact h3 h
  -- A byte none of `DW`'s is unchanged.
  have hnDW : ∀ q, ¬ low A.F S q → ¬ σL.own q → (dE.get? q).isSome →
      ¬ hdr (A.sf + BitVec.ofNat 64 tb.H) q → ¬ InRegions ((A.g tb).hc0.block 24) q → ¬ InRange A.it 1 q →
      (2 ≤ A.T → ¬ A.PoolX m0.dmem q) → d.get? q = dE.get? q :=
    fun q h1 h2 h3 h4 h5 h6 h7 ↦ hm.same q fun h ↦ by
      rcases h with h | h | h | h | h | h | ⟨h2', h⟩
      · exact h1 h
      · exact h2 h
      · exact hnone h3 h
      · exact h4 h
      · exact h5 h
      · exact h6 h
      · exact h7 h2' (hpm h2' q h)
  -- A byte the table keeps or its later tables keep, off `DW` but `IN_TASK`, the pool and the frame.
  have hKt : ∀ t q, (A.g t).K q → ¬ InRange (A.F - 8#64) 232 q := fun t q hq ↦ (hpre.k_off (hKX t q hq)).1
  -- The saved registers' words.
  have hupm : ∀ q, upper A.F q → (dE.get? q).isSome := fun q hq ↦ by
    have := upper_nums hF224 hq
    exact hl.kept q (hpre.pro.mapped (by omega) this.2)
  have hupd : ∀ q, upper A.F q → d.get? q = dE.get? q := fun q hq ↦ by
    have hn := upper_nums hF224 hq
    have hfr := hl.frame q (.inr hq)
    refine hnDW q (fun h ↦ by have := low_nums hFF h; omega) hfr.1 (hupm q hq)
      (fun h ↦ by obtain ⟨t, -, hK⟩ := hpre.hdr_kd tb h; exact hKt t q hK (hpre.upper_232 hq))
      (fun h ↦ hfr.2 (hbuf q h)) (hpre.upper_not_it hq)
      fun h2 hp ↦ hpre.x_frame h2 hp (.inr hq)
  -- The low frame, in the entry's stack.
  have hlowS : ∀ q, low A.F S q → ProverAsm.Runtime.scratch m0 (S + 224) q := fun q hq ↦ by
    have := low_nums hFF hq
    rw [KeccakGkr.scratch_iff (by omega)]
    omega
  refine ⟨fun q hq ↦ hm.kept q (hl.kept q hq), fun t ht q hq ↦ ?_, fun t ht q hq ho ↦ ?_,
    fun t ht q hq ↦ ?_, fun t ht b hb ↦ ?_, fun q hq ↦ ?_,
    ⟨hm.thr.1.trans hl.thr.1, hm.thr.2.trans hl.thr.2⟩, hwk, ha0,
    hl.saved.of_agree fun q hq ↦ hupd q hq, hwpp, hwlast, hwP, fun h2 ↦ ?_, fun q hq ↦ ?_,
    fun q ho ↦ ?_, fun b hb hk ↦ hm.live b (hl.liveKeep b hb hk) (hk.2.1 tb), fun b hb hn q hq ↦ ?_⟩
  · -- fp
    have hK := hpre.fpK t q hq
    refine (hnDW q (hKlow t q hK) (hl.own t (by omega) q hK) (hKdE t q hK)
      (fun h ↦ hpre.fpWr tb t q (by omega) hq (.inl (hdr_wr h)))
      (fun h ↦ hpre.fpWr tb t q (by omega) hq (.inr (.inl h))) (hpre.fpIt t q hq)
      fun h2 hp ↦ hpre.fpPool h2 t q hq hp).trans (hl.fp t (by omega) q hq)
  · -- own
    rcases hm.own q ho with h | h | h
    · exact hl.own t (by omega) q hq h
    · exact hnone (hKdE t q hq) h
    · exact hpre.kBuf tb t q (by omega) hq h
  · -- zLive
    obtain ⟨t', ht', hK⟩ := (hpre.thyp t).zKeep q ⟨t, le_rfl, hq⟩
    exact (hoff q (hl.own t' (by omega) q hK) (hKdE t' q hK) (hpre.kBuf tb t' q (by omega) hK)).2
      (hl.zLive t (by omega) q hq)
  · -- bLive
    refine hm.live b (hl.bLive t (by omega) b hb) fun hb0 ↦ ?_
    obtain ⟨hpos, hk⟩ := (hpre.thyp t).bKeep b (A.mem_Bd le_rfl hb)
    obtain ⟨t', ht', hK⟩ := hk 0 hpos
    refine hpre.kBuf tb t' _ (by omega) hK ⟨b, hb0, ?_⟩
    simp only [InRange, BitVec.add_zero, BitVec.sub_self, BitVec.toNat_ofNat]
    omega
  · -- frame
    rcases hq with hq | hq
    · exact hm.low q hq
    · have hfr := hl.frame q (.inr hq)
      have h := hoff q hfr.1 (hupm q hq) fun h ↦ hfr.2 (hbuf q h)
      exact ⟨h.1, h.2 hfr.2⟩
  · -- scratch
    obtain ⟨lines, hts, hlo', hfr'⟩ := hl.scratch h2
    -- A scratch's bytes are none of `DW`'s.
    have hsc : ∀ i < A.T, ∀ q, InScratch (scratchCell (A.tbs i) A.off) (lines i) q →
        ¬ low A.F S q ∧ ¬ InRange A.it 1 q ∧ ¬ A.PoolX m0.dmem q ∧
          ¬ hdr (A.sf + BitVec.ofNat 64 tb.H) q ∧ ¬ InRegions ((A.g tb).hc0.block 24) q := fun i hi q hq ↦ by
      obtain ⟨h1, -, h3, h4, h5, -⟩ := hlo' i hi q hq
      refine ⟨h1, h5, h4, fun h ↦ ?_, fun h ↦ ?_⟩
      · obtain ⟨t, ht, hK⟩ := hpre.hdr_kd tb h; exact h3 t ht hK
      · obtain ⟨t, ht, hK⟩ := hbufK q h; exact h3 t ht hK
    refine ⟨lines, fun i hi ↦ ⟨(hts i hi).1.of_sameOutside hm.kept hm.same fun j hj hmj ↦ ?_,
      fun hpos ↦ hm.live _ ((hts i hi).2.1 hpos) fun hb0 ↦ ?_, (hts i hi).2.2.1, fun q hq ↦ ?_,
      (congrFun hm.thr.1 i).trans (hts i hi).2.2.2.2.1, fun q hq ↦ ?_, fun q hq b hb hin ↦ ?_⟩,
      fun i hi q hq ↦ (hlo' i hi q hq).succ, fun i hi q hq ↦ (hfr' i hi q hq).succ⟩
    · have hin : InScratch (scratchCell (A.tbs i) A.off) (lines i) (scratchCell (A.tbs i) A.off +
          BitVec.ofNat 64 j) := .inl (inRange_off0 hj (by simp only [scratchCellBytes]; omega))
      obtain ⟨a1, a2, a3, a4, a5⟩ := hsc i hi _ hin
      rintro (h | h | h | h | h | h | ⟨-, h⟩)
      · exact a1 h
      · exact ((hts i hi).2.2.2.1 _ (inRange_off0 hj (by simp only [scratchCellBytes]; omega))).1 h
      · exact hnone hmj h
      · exact a4 h
      · exact a5 h
      · exact a2 h
      · exact a3 (hpm h2 _ h)
    · -- The lines' block is none of the old buffer's: its first byte is not kept.
      have hin : InRange (lineBlock (lines i)).1 (lineBlock (lines i)).2 (lineBlock (lines i)).1 := by
        simp only [InRange, BitVec.sub_self, BitVec.toNat_ofNat, lineBlock, lineBytes]
        omega
      exact (hsc i hi _ (.inr hin)).2.2.2.2 ⟨_, hb0, hin⟩
    · -- Not the runtime's; apart from the GOT and off the lines, as at `d` (`lines` unchanged).
      refine ⟨fun ho ↦ ?_, ((hts i hi).2.2.2.1 q hq).2⟩
      obtain ⟨-, -, -, -, a5⟩ := hsc i hi q (.inl hq)
      have hcm : (dE.get? q).isSome := by
        have := (hts i hi).1.2.2.2.2.2.2.2.2.1 _ hq
        rwa [addr_of_sub' _ q] at this
      rcases hm.own q ho with h | h | h
      · exact ((hts i hi).2.2.2.1 q hq).1 h
      · exact hnone hcm h
      · exact a5 h
    · -- The thread's words: in no live block, so none of the old buffer's.
      obtain ⟨w1, w2, w3⟩ := (hts i hi).2.2.2.2.2.1 q hq
      refine ⟨hm.kept q w1, (hoff q w2 w1 fun h ↦ ?_).1, w3⟩
      obtain ⟨b, hb, hin⟩ := hbuf q h
      exact (hts i hi).2.2.2.2.2.2 q (.inr hq) b hb hin
    · -- In no block live at `d`.
      have hq0 : (dE.get? q).isSome ∧ ¬ σL.own q := by
        rcases hq with hq | hq
        · have := (hts i hi).1.2.2.2.2.2.2.2.2.1 _ hq
          rw [addr_of_sub' _ q] at this
          exact ⟨this, ((hts i hi).2.2.2.1 q hq).1⟩
        · exact ⟨((hts i hi).2.2.2.2.2.1 q hq).1, ((hts i hi).2.2.2.2.2.1 q hq).2.1⟩
      have hnl : ¬ InLive σL q := fun ⟨b', hb', hin'⟩ ↦ (hts i hi).2.2.2.2.2.2 q hq b' hb' hin'
      exact (hoff q hq0.2 hq0.1 fun h ↦ hnl (hbuf q h)).2 hnl ⟨b, hb, hin⟩
  · -- same
    refine (hnDW q ?_ ?_ ?_ ?_ ?_ ?_ ?_).trans (hl.same q hq)
    · exact fun h ↦ hq (.inr (.inr (.inl (hlowS q h))))
    · intro h
      rcases hl.ownSub q h with (h | h | ⟨h2, i, hi, h⟩) | ⟨t, -, h⟩
      · exact hq (.inl h)
      · exact hq (.inr (.inl h))
      · exact hq (.inr (.inr (.inr (.inl (.inr (.inr ⟨h2, i, hi, .inr h⟩))))))
      · exact hq (.inr (.inr (.inr (.inl (.inl ⟨t, .inr (.inl h)⟩)))))
    · cases e : dE.get? q with
      | some _ => rfl
      | none => exact absurd (.inr (.inl (kept_isNone hl.kept (by rw [e]; rfl)))) hq
    · exact fun h ↦ hq (.inr (.inr (.inr (.inl (.inl ⟨tb, .inl (hdr_wr h)⟩)))))
    · exact fun h ↦ hq (.inr (.inr (.inr (.inl (.inl ⟨tb, .inr (.inl h)⟩)))))
    · exact fun h ↦ hq (.inr (.inr (.inr (.inr h))))
    · exact fun h2 h ↦ hq (.inr (.inr (.inr (.inl (.inr (.inl ⟨h2, h⟩))))))
  · -- ownSub
    rcases hm.own q ho with h | h | h
    · exact (hl.ownSub q h).succ
    · exact .inl (.inr (.inl (kept_isNone hl.kept h)))
    · exact .inr ⟨tb, by omega, h⟩
  · -- liveNew
    by_cases hbL : b ∈ σL.live
    · exact (hl.liveNew b hbL hn q hq).succ
    · rcases hm.grow b hb hbL q hq with h | h | h
      · exact (hl.ownSub q h).succ
      · exact .inl (.inr (.inl (kept_isNone hl.kept h)))
      · exact .inr ⟨tb, by omega, h⟩

end AppendPre

end

section
variable [Host]

/-- **A table's dispatch's move**, from what it leaves (`DState`, the dispatch's entry `mE` with the
same bytes mapped as `dS`, the memory the dispatch starts from, the runtime at its entry `σL`, at the
copy's end memory `dC` and runtime `σ`) and the writes from `dC` to `d` (`W`: the frame and the stack
below it, `IN_TASK`, with two threads the pool's memory, the runtime's memory and the unmapped), the
workers' array as at the start, to the runtime at `σd` (`σ`'s live blocks, owning only what `σ` owned
or the unmapped: `XOR`'s `__tls_get_addr`). -/
theorem dmove_of_dstate {tb : Tbl} {rt : Runtime} {S : Nat} {A : AGhost} {mE : MachineData} {dS : DataMem}
    {σL σT σ : RtState} {K Z Kr : BitVec 64 → Prop} {B : List (BitVec 64 × Nat)} {Q : Parts}
    {start : Nat} {tls : BitVec 64} {c0 : Nat} {cp0 : Nat → BitVec 64} {hv hc : VecHdr}
    {cp : Nat → BitVec 64} {dp : BitVec 64} {dT dC d d' : DataMem}
    (hs : DState tb rt S mE σL dS A.F K Z Kr B Q start tls A.sf c0 cp0 (A.g tb).hc0 σT hv dT σ hc cp
      dp dC d')
    (hS : ∀ q, (dS.get? q).isSome ↔ (mE.dmem.get? q).isSome)
    (hpk : Kept dC d) {W : BitVec 64 → Prop} (hpw : SameOutside dC d W)
    (hW : ∀ q, W q → low A.F S q ∨ InRange A.it 1 q ∨ (2 ≤ A.T ∧ PoolMem A.p A.wp A.T dC q) ∨ σ.own q ∨
      (dC.get? q).isNone)
    (hpa : 2 ≤ A.T → ∀ q, InRange A.wp (workerBytes * A.T) q → dC.get? q = dS.get? q) {σd : RtState}
    (hσ : σd.live = σ.live ∧ ∀ q, σd.own q → σ.own q ∨ (dC.get? q).isNone)
    (hth : SameThreads σ σd) :
    DMove S A tb σL dS σd d := by
  have hl := hs.loop
  have ha := hs.ast
  have hnone : ∀ {q : BitVec 64}, (dS.get? q).isSome → (dS.get? q).isNone → False := fun h1 h2 ↦ by
    rw [Option.isNone_iff_eq_none] at h2; rw [h2] at h1; cases h1
  -- A byte unmapped at the entry is unmapped at the start.
  have hnS : ∀ {q : BitVec 64}, (mE.dmem.get? q).isNone → (dS.get? q).isNone := fun {q} h ↦ by
    cases e : dS.get? q with
    | none => rfl
    | some v =>
      have := (hS q).mp (by rw [e]; rfl)
      rw [Option.isNone_iff_eq_none] at h; rw [h] at this; cases this
  -- The runtime's bytes at the copy's end: its own at the entry, unmapped or the old buffer.
  have hownC : ∀ q, σ.own q ∨ (dC.get? q).isNone →
      σL.own q ∨ (dS.get? q).isNone ∨ InRegions ((A.g tb).hc0.block 24) q := fun q h ↦ by
    rcases h with h | h
    · rcases ha.ownR q h with h | h | h
      · rcases hl.ownL q h with h | h
        · exact .inl h
        · exact .inr (.inl (hnS h))
      · exact .inr (.inl (hnS h))
      · exact .inr (.inr h)
    · exact .inr (.inl (hnS (kept_isNone ha.rs.kept h)))
  refine ⟨fun q hq ↦ hpk q (ha.rs.kept q ((hS q).mp hq)), fun q hq ↦ ?_, fun q ho ↦ ?_, fun b hb hn ↦ ?_,
    fun b hb hbL q hq ↦ ?_, fun q hq ↦ ⟨fun ho ↦ ?_, fun hl' ↦ (ha.rs.lowOk q hq).2.2
      ((inLive_congr hσ.1).mp hl')⟩,
    ⟨(hth.1.trans ha.thr.1).trans hl.thr.1, (hth.2.trans ha.thr.2).trans hl.thr.2⟩⟩
  · -- Memory: the publication's, the resize's and the tasks' writes are `DW`'s.
    have hm : (dS.get? q).isSome := by
      cases e : dS.get? q with
      | some _ => rfl
      | none => exact absurd (.inr (.inr (.inl (by rw [e]; rfl)))) hq
    have h1 : d.get? q = dC.get? q := hpw q fun hw ↦ by
      rcases hW q hw with h | h | ⟨h2, h⟩ | h | h
      · exact hq (.inl h)
      · exact hq (.inr (.inr (.inr (.inr (.inr (.inl h))))))
      · exact hq (.inr (.inr (.inr (.inr (.inr (.inr ⟨h2, (poolMem_congr (hpa h2) q).mp h⟩))))))
      · rcases hownC q (.inl h) with h | h | h
        · exact hq (.inr (.inl h))
        · exact hnone hm h
        · exact hq (.inr (.inr (.inr (.inr (.inl h)))))
      · rcases hownC q (.inr h) with h | h | h
        · exact hq (.inr (.inl h))
        · exact hnone hm h
        · exact hq (.inr (.inr (.inr (.inr (.inl h)))))
    have h2 : dC.get? q = dT.get? q := ha.same q fun h ↦ by
      rcases h with h | h | h | h | h
      · exact hq (.inl h)
      · exact hq (.inr (.inr (.inr (.inl h))))
      · rcases hl.ownL q h with h | h
        · exact hq (.inr (.inl h))
        · exact hnone hm (hnS h)
      · exact hnone hm (hnS h)
      · exact hq (.inr (.inr (.inr (.inr (.inl h)))))
    exact h1.trans (h2.trans (hl.same q fun h ↦ by
      rcases h with h | h | h
      · exact hq (.inl h)
      · exact hq (.inr (.inl h))
      · exact hnone hm (hnS h)))
  · rcases hσ.2 q ho with h | h
    · exact hownC q (.inl h)
    · exact hownC q (.inr h)
  · rw [hσ.1]; exact ha.blk b (hl.liveL b hb) hn
  · rw [hσ.1] at hb
    by_cases hbT : b ∈ σT.live
    · rcases hl.growL b hbT hbL q hq with h | h
      · exact .inl h
      · exact .inr (.inl (hnS h))
    · rcases ha.growR b hb hbT q hq with h | h | h
      · rcases hl.ownL q h with h | h
        · exact .inl h
        · exact .inr (.inl (hnS h))
      · exact .inr (.inl (hnS h))
      · exact .inr (.inr h)
  · rcases hσ.2 q ho with h | h
    · exact (ha.rs.lowOk q hq).2.1 h
    · exact isSome_not_isNone (ha.rs.lowOk q hq).1 h

end

end

end ProverX64V3Clmul.Trace.Append
