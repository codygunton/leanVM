module

public import ProverX64V3Clmul.Ntt.Transform.HiLoop
public import ProverX64V3Clmul.Ntt.Transform.HaEnd
import ProverAsm.Contract.Commit.BlockLog
import ProverAsm.Heavy

/-!
# `transform`'s `hand_over`, the inline loop: the state at 1414

- `inl_blocks`: the calls' effects are the sink's effects on the blocks in order (`runBlocks`).
- `Call.HandSet.inlined`: from 1356 to a stop, or to 1414 with `Call.EndAt`, the defer flag `0`. The memory at 1356
  differs from the entry's off the job's bytes. The job's laws carry this through all calls but the last
  (`runBlocks_rel`), and through the last call with what the loop leaves unstated (`SinkJob.Composes.step`).
-/

namespace ProverX64V3Clmul.Ntt.Transform

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Commit ProverAsm.Contract.Commit.TransformJobs

set_option Elab.async false

public section

section
variable [Host] {Stp StpS : MachineState → Prop} {k Ss : Nat} {c : Call} {it : BitVec 64} {ls : Nat → BitVec 64 × Nat} {σ : RtState}
  {Bad : BitVec 64 → Prop} {s : MachineData} {st : MachineState}

/-- The first rows of the first `n` blocks. -/
abbrev Call.firsts (c : Call) (n : Nat) : List Nat :=
  (List.range n).map fun i => c.a.firstRow + i * 2 ^ c.a.blockLog c.T

/-- **The calls' effects** after `t` tasks are the sink's effects on the first `t` blocks. -/
theorem inl_blocks (O : (c.inlCtx Ss σ ls s).Ok) (h : c.HandWin Ss s.dmem) (hp : Pre c) : ∀ t,
    t ≤ c.a.windowRows / 2 ^ c.a.blockLog c.T →
      (c.inlCtx Ss σ ls s).E t = runBlocks c.j c.blk (c.firsts t) s.dmem
  | 0, _ => by
    simp [HandOver.Ctx.E, Call.inlCtx, Call.firsts, runBlocks]
  | t + 1, ht => by
    have hr : (c.hoArgs Ss).rows ((c.inlCtx Ss σ ls s).E t) t = c.blk (c.a.firstRow + t * 2 ^ c.a.blockLog c.T) :=
      (O.rows_congr (O.E_win t) ht).trans (h.rows_eq hp ht)
    rw [ProverX64V3Clmul.Ntt.HandOver.E_succ (Nat.zero_le t), Call.firsts, List.range_succ, List.map_append,
      List.map_singleton, runBlocks_snoc, ← inl_blocks O h hp t (Nat.le_of_succ_le ht)]
    show c.j.eff (c.a.firstRow + t * 2 ^ c.a.blockLog c.T) ((c.hoArgs Ss).rows ((c.inlCtx Ss σ ls s).E t) t) _ = _
    rw [hr]

/-- **`hand_over`'s inline loop**, from directive 1356 to the state at 1414. -/
theorem Call.HandSet.inlined (hk : NativeRustcX64.Placed AdditiveNttF64Transform.code k) (hp : Pre c)
    (hP : TransformPreOnceTo StpS Bad Host.exe c.rt c.S Ss c.σ c.T c.pool c.wp c.cell c.sc c.a c.j c.J c.H c.m0)
    (hs : c.PubShared it) (hin : c.InlShared it) (hv : c.SinkOff it) (hSs : Ss + 624 ≤ c.S)
    (hsink : ProverAsm.Commit.X64.Keep.Sink.SinkSpecTo StpS c.rt Ss c.a.sink c.j c.J c.H) (hst : c.j.Steps) (hC : c.j.Composes c.J c.H)
    (hfr : ∀ q, InRange c.a.w (8 * (c.a.windowRows * c.a.numNtts)) q → ¬ c.j.Fresh q) {st0 : MachineState}
    (h : c.HandSet Ss it ls σ st0.data) (hpc : st0.pc = Host.addrOf (k + 1356)) :
    Eventually (step1 Host.exe) (fun st => StpS st ∨ st.pc = Host.addrOf (k + 1414) ∧
      WordAt st.data.dmem (c.fbase + BitVec.ofNat 64 8) 8 it.toNat ∧ ∃ σ' bs, c.EndAt it false bs ls σ' st.data)
      st0 := by
  refine (h.inline hk hp hP hs hin hv hSs hsink hst hC hfr hpc).mono fun st h' => h'.imp_right fun ⟨hpc', X⟩ => ?_
  have O := h.inlOk hp hP hs hin hv hSs hst hC hfr
  obtain ⟨⟨F, σ', A⟩, ersp, hsv, -, hkeep, hwr, hdf⟩ := id X
  obtain ⟨-, T, heap, -, -, -⟩ := O.exit_post (mm := st.data) A hkeep
  have hkeep : ∀ q, InRegions (c.hoArgs Ss).rs q → st.data.dmem.get? q = st0.data.dmem.get? q := fun q hq =>
    hkeep q (.inl hq)
  have S0 : SinkStart (siteParts Unit Ss c.a.sink c.j c.J (dispatchRo c.T) c.H c.a.firstRow (c.a.blockLog c.T) c.blk)
      c.S c.σ c.T c.pool c.wp c.cell c.sc c.m0 := .of_pre hP
  have L := h.late.core
  have hB : c.fbase.toNat + 632 ≤ 2 ^ 64 := hp.fr_nw
  obtain ⟨eH, hjb⟩ := jobByte_same S0.reads h.win.job
  have eH : c.H st0.data.dmem = c.H c.m0.dmem := eH
  have hjb : ∀ q, JobByte c.J c.H st0.data.dmem q ↔ JobByte c.J c.H c.m0.dmem q := hjb
  have gone : ∀ q, RtMem σ c.T ls st0.data.dmem q → c.RtGone q := fun q hq => L.gone_at hq
  -- a byte that the loop does not write
  have same : ∀ q, ¬ c.InlStk Ss q → ¬ JobByte c.J c.H c.m0.dmem q → ¬ c.RtGone q →
      st.data.dmem.get? q = st0.data.dmem.get? q := fun q h1 h2 h3 => hwr q fun hx => by
    rcases hx with hx | hx | hx | hx | hx | hx
    · exact h1 hx
    · exact h2 (.inl hx)
    · exact h2 ((hjb q).mp (.inr hx))
    · exact h3 (gone q (.inl hx))
    · exact h3 (gone q (.inr (.inl hx)))
    · exact h3 (gone q (.inr (.inr hx)))
  -- a byte of the frame above the call's slot
  have fr : ∀ i, 8 ≤ i → i < 632 → st.data.dmem.get? (c.fbase + BitVec.ofNat 64 i) =
      st0.data.dmem.get? (c.fbase + BitVec.ofNat 64 i) := fun i h8 hi => by
    have hq := hp.fr_stk (ProverX64V3Clmul.Runtime.inRange_add (a := c.fbase) (n := 632) (by decide) hi)
    refine same _ (fun hx => ?_) (S0.stk _ hq).2 (hp.stk_gone hs hq)
    have hx := (hp.inlStk_iff hSs).mp hx
    rw [po_add (by omega)] at hx
    omega
  have word : ∀ {o v : Nat}, 8 ≤ o ∧ o + 8 ≤ 632 → WordAt st0.data.dmem (c.fr o) 8 v →
      WordAt st.data.dmem (c.fr o) 8 v := fun {o v} ho hw => hw.of_agree fun i hi => by
      show st.data.dmem.get? (c.fbase + BitVec.ofNat 64 o + BitVec.ofNat 64 i) =
        st0.data.dmem.get? (c.fbase + BitVec.ofNat 64 o + BitVec.ofNat 64 i)
      rw [po_off]
      exact fr _ (by omega) (by omega)
  -- the pool's bytes
  have pool : 2 ≤ c.T → ∀ q, PoolBytes c.σ c.T c.pool c.wp c.cell c.sc.tbs c.m0.dmem q →
      (c.m0.dmem.get? q).isSome → st.data.dmem.get? q = st0.data.dmem.get? q := fun hT q hq hm => by
    obtain ⟨a1, a2, -, a4, -⟩ := hp.pool_off hq
    exact same q (fun hx => a1 (hp.inlStk_stk hSs hx)) (fun hx => hp.job_off hP hT (.inl hq) (.inl hx))
      (not_gone a2 hm a4)
  -- the bytes of the return address
  have top : c.fbase + BitVec.ofNat 64 624 = rspOf c.m0 := BitVec.sub_add_cancel _ _
  have ret : ∀ q, InRange (rspOf c.m0) 8 q → st.data.dmem.get? q = c.m0.dmem.get? q := fun q hq => by
    refine Eq.trans ?_ (h.ret q hq)
    rw [← top] at hq
    have h1 : (c.fbase + BitVec.ofNat 64 624).toNat = c.fbase.toNat + 624 := po_add (by omega)
    obtain ⟨i, hi, rfl⟩ := Fragment.off_of_inRange (show NoWrap (c.fbase + BitVec.ofNat 64 624) 8 by
      unfold NoWrap
      omega) hq
    rw [po_off]
    exact fr _ (by omega) (by omega)
  have hBf := ProverAsm.Contract.Commit.BlockLog.blockLog_of_pre hp.pre
  have hdv : 2 ^ c.a.blockLog c.T ∣ c.a.windowRows := Nat.dvd_of_mod_eq_zero hBf.2.1
  have hn : 0 < c.a.windowRows / 2 ^ c.a.blockLog c.T := by
    refine Nat.div_pos (Nat.le_of_dvd ?_ hdv) (Nat.two_pow_pos _)
    rw [h.whole]
    exact Nat.two_pow_pos _
  -- memory as the sink's effects on the entry's
  have rel : SinkRel c.j (fun q => ¬ JobByte c.J c.H st.data.dmem q ∧ c.EndW it q) st.data.dmem
      (runBlocks c.j c.blk (c.firsts (c.a.windowRows / 2 ^ c.a.blockLog c.T)) c.m0.dmem) := by
    have E := inl_blocks O h.win hp
    have A1 : SinkRel c.j F st.data.dmem ((c.inlCtx Ss σ ls st0.data).E (c.a.windowRows / 2 ^ c.a.blockLog c.T)) :=
      A.rel
    obtain ⟨-, inv, ready⟩ := hp.job_ready hC h.win.job
    generalize hN : c.a.windowRows / 2 ^ c.a.blockLog c.T = n at *
    obtain ⟨t, rfl⟩ : ∃ t, n = t + 1 := ⟨n - 1, by omega⟩
    have hd1 : 2 ^ c.a.blockLog c.T ∣ c.a.firstRow := O.dvdFirst
    have dvd : ∀ i, 2 ^ c.a.blockLog c.T ∣ c.a.firstRow + i * 2 ^ c.a.blockLog c.T := fun i =>
      Nat.dvd_add hd1 (Nat.dvd_mul_left _ _)
    have inj : ∀ i j, c.a.firstRow + i * 2 ^ c.a.blockLog c.T = c.a.firstRow + j * 2 ^ c.a.blockLog c.T → i = j :=
      fun i j e => Nat.eq_of_mul_eq_mul_right (Nat.two_pow_pos _) (Nat.add_left_cancel e)
    have snoc : c.firsts (t + 1) = c.firsts t ++ [c.a.firstRow + t * 2 ^ c.a.blockLog c.T] := by
      unfold Call.firsts
      rw [List.range_succ, List.map_append, List.map_singleton]
    obtain ⟨G, g1, g2, g3, g4⟩ := runBlocks_rel (k := c.a.blockLog c.T) (blk := c.blk) hC hst (c.firsts t)
      st0.data.dmem c.m0.dmem (fun q => st0.data.dmem.get? q ≠ c.m0.dmem.get? q)
      (List.Nodup.map_on (fun i _ j _ e => inj i j e) List.nodup_range)
      (fun b hb => by
        obtain ⟨i, -, rfl⟩ := List.mem_map.mp hb
        exact dvd i)
      (fun b hb => by
        obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hb
        exact ready i (Nat.lt_succ_of_lt (List.mem_range.mp hi)))
      inv (fun q hq => ⟨fun hx => hq (h.win.job q (.inl hx)), fun hx => hq (h.win.job q ((hjb q).mp (.inr hx)))⟩)
      ⟨c.m0.dmem, hC.refl _, fun q hq => (Classical.not_not.mp hq)⟩
    obtain ⟨b1, -, -⟩ := g4 _ (dvd t) (fun hx => by
      obtain ⟨i, hi, e⟩ := List.mem_map.mp hx
      have := inj i t e
      have := List.mem_range.mp hi
      omega) (ready t (Nat.lt_succ_self t))
    rw [E (t + 1) (Nat.le_refl _), snoc, runBlocks_snoc] at A1
    obtain ⟨d, e1, e2⟩ := hC.step G F _ _ _ _ st.data.dmem b1 g2
      (fun q hq => ⟨A.offJ q hq, fun ⟨b, hb, hx⟩ => A.offH q hq b hb hx⟩) g3 A1
    rw [snoc, runBlocks_snoc]
    refine ⟨d, e1, fun q hq => e2 q fun hx => hq ?_⟩
    rcases hx with ⟨hx, hnew⟩ | hx
    · refine ⟨?_, ?_⟩
      · rintro (hj | ⟨b, hb, hbq⟩)
        · exact (g2 q hx).1 hj
        · exact hnew ⟨b, hb, fun h0 => (g2 q hx).2 ⟨b, h0, hbq⟩, hbq⟩
      · refine Classical.byContradiction fun hn' => ?_
        have hne : st0.data.dmem.get? q ≠ c.m0.dmem.get? q := g1 q hx
        have hr : ¬ InRange (rspOf c.m0) 8 q := fun hr => hne (h.ret q hr)
        refine hne (L.mem q fun hl => ?_)
        by_cases hi : q = it
        · exact hn' (.inr (.inr (.inr hi)))
        · exact hn' ((hl.free hp hr hi).imp_right fun h => h.imp_right .inl)
    · refine ⟨fun hj => hj.elim (A.offJ q hx) fun ⟨b, hb, hbq⟩ => A.offH q hx b hb hbq, .inl ?_⟩
      rcases A.sub q hx with hx | ⟨hx, -⟩
      · refine .inl (hp.scr_of (hp.inlStk_stk hSs hx) fun hr => ?_)
        have hx := (hp.inlStk_iff hSs).mp hx
        rw [← top] at hr
        have hr : InRange (c.fbase + BitVec.ofNat 64 624) 8 q := hr
        rw [po_in (by decide) (by omega)] at hr
        omega
      · rcases gone q hx with hx | hx | ⟨i, hi, hx⟩
        · exact .inr (.inl hx)
        · exact .inr (.inr (.inl hx))
        · exact .inr (.inr (.inr (.inr (.inl ⟨i, hi, .inr hx⟩))))
  -- the runtime's record
  have R : c.LateRt (c.HandW it) σ' ls st.data.dmem := by
    refine ⟨A.rtAt, T.2.1, fun q hq => gone q (A.own q hq), L.lines,
      ⟨A.threads.1.trans L.threads.1, A.threads.2.trans L.threads.2⟩,
      fun b hb hne => A.keeps b (L.live b hb hne) fun i hi => L.old_ne hp hb hne hi, fun b hb hnb q hx => ?_,
      fun q hg hm => A.kept q (fun hx => hg (gone q hx)) (L.kept q hg hm),
      fun q h0 hu => A.hole q h0 (L.hole q h0 hu), fun q hq => ?_, fun hT => ?_,
      L.ids.of_same (fun hT q hq => pool hT q (.inl (.inl ⟨hT, .inr (.inl hq)⟩)) (hp.reads_some (.inl ⟨hT, .inr (.inl hq)⟩)))
        fun q hq => pool (by obtain ⟨_, h0, hi, _⟩ := hq; omega) q (c.idMem_poolBytes hq) (hp.ids_off hq).2.2.1⟩
    · by_cases hl : b ∈ σ.live
      · exact L.fresh b hl hnb q hx
      · exact gone q (A.newMem b hb hl q hx)
    · refine (same q (fun hx => hq ?_) (fun hx => hq (.inr (.inl hx))) fun hx => hq ?_).trans
        (L.mem q fun hx => hq (.inl hx))
      · exact .inl (.inl (.inr (.inr (.inl (hp.inlStk_stk hSs hx)))))
      · exact .inl (.inl (.inr (.inr (.inr (.inl hx)))))
    · refine (L.woken hT).trans (Woken.of_kept fun q hq => ?_)
      have hr : DispatchReads c.pool c.wp c.T c.cell c.m0.dmem q := .inl ⟨hT, .inr (.inl hq)⟩
      exact pool hT q (.inl hr) (hp.reads_some hr)
  refine ⟨hpc', word (o := 8) (by decide) h.itw, σ', _, ersp, hdf, ?_, R, fun hT => ?_, fun b hb hn' => ?_, heap,
    fun q ⟨b, hb, hx⟩ => ?_, ⟨List.Perm.refl _, hBf.2.1⟩, rel, fun hlt => absurd h.whole (Nat.ne_of_lt hlt), ret,
    fun y hy => word ?_ (h.saved y hy), word (by decide) h.res, ?_⟩
  · have hb : reg st.data .rbp = reg st0.data .rbp := hsv .rbp List.mem_cons_self
    rw [hb]
    exact h.flag
  · refine (h.late.words hT).keep fun q hq => ?_
    have hr : DispatchReads c.pool c.wp c.T c.cell c.m0.dmem q := .inl ⟨hT, .inl hq⟩
    exact pool hT q (.inl hr) (hp.reads_some hr)
  · by_cases hl : b ∈ σ.live
    · exact .inr ((h.late.new b hl hn').resolve_left List.not_mem_nil)
    · exact A.newInH b hb hl
  · rcases A.heapOld b hb with h0 | h0 | ⟨i, hi, e, hne⟩
    · have h0 : b ∈ c.H st0.data.dmem := h0
      rw [eH] at h0
      exact .inl ⟨b, h0, hx⟩
    · exact .inr (S0.src q (gone q (A.newMem b (A.heapLive b hb) h0 q hx)))
    · exact absurd e (hne i hi)
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  · obtain ⟨p3, p4⟩ := h.plan
    refine ⟨p3, h.noDefer, fun y hy => word ?_ (p4 y hy),
      fun r hr l hl j hj => ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl | rfl | rfl | rfl <;> simp
    · have hj : j < (codewordAt c.a.N c.a.start c.a.lane (c.a.firstRow + r) l).toBytes.length := hj
      refine Eq.trans (hkeep _ ⟨winRegion c.a.w c.a.numNtts c.a.windowRows, by
        simp [ProverX64V3Clmul.Ntt.HandOver.HoArgs.rs, Call.hoArgs], ?_⟩) (h.win.rows r hr l hl j hj)
      have hj8 : j < 8 := by rwa [ProverAsm.Commit.X64.Keep.length_toBytes] at hj
      have hlt : 8 * (r * c.a.numNtts + l) + j < 8 * (c.a.windowRows * c.a.numNtts) := by
        have := Nat.mul_le_mul_right c.a.numNtts (Nat.succ_le_of_lt hr)
        rw [Nat.succ_mul] at this
        omega
      show InRange c.a.w (8 * (c.a.windowRows * c.a.numNtts))
        (c.a.w + BitVec.ofNat 64 (8 * (r * c.a.numNtts + l)) + BitVec.ofNat 64 j)
      rw [po_off]
      exact ProverAsm.Runtime.inRange_ofLt hlt

end

end

#guard_axioms Call.HandSet.inlined

end ProverX64V3Clmul.Ntt.Transform
