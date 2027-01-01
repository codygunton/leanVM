module

public import ProverAsm.Layout.X64.Build.Disp.End
public import ProverAsm.Runtime.X64.LoneAlloc

/-!
# A job of the build that the fragment runs itself (x86-64)

On the path without a dispatch the fragment calls a job's trampoline, with all tasks as one claim. `PastLAt.loneRoom`:
what
`ClaimRunAlloc.lone` asks of the caller at the trampoline's entry. `PastLAt.lone_bytes`: the bytes of the job for that
claim, from `JobByte`. `PastLAt.lone`: at the trampoline's return `PastL` holds, at the lines that the claim left.
-/

namespace ProverAsm.Layout.X64.Build.Disp

open NativeRustcX64 NativeRustcX64.Sym
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Layout
open ProverAsm.Statement.Build.X64

public section

variable [Kraken.Labels] {rt₀ rt : Runtime} {S : Nat} {σ0 σ : RtState} {T : Nat} {cold : Option Nat} {pool wp cell tb
    : BitVec 64}
    {sc : Scratches} {a : BuildArgs}
  {m0 s e : MachineData} {l : Nat → BitVec 64 × Nat} {fr : List (BitVec 64 × Nat)} {Ex : BitVec 64 → Prop}
      {q : BitVec 64}

/-- The build has a thread. -/
theorem one_le (h : BuildPreAt cold rt₀ S σ0 T pool wp cell tb sc proveBuildLoc a m0) : 0 < T := by
  exact h.2.2.2.2.1.pos

/-- **At a trampoline's entry** the fragment has given only the return address's row. -/
theorem _root_.ProverAsm.Layout.X64.Build.PastLAt.entered (h : BuildPreAt cold rt₀ S σ0 T pool wp cell tb sc
    proveBuildLoc
    a m0)
    (hS8 : 8 ≤ S)
    (P : PastLAt cold rt S σ0 T pool wp cell sc a (tb + addrOf inTaskDtpoffLabel) m0 l fr Ex σ s)
        (hk : Kept s.dmem e.dmem)
    (hs : SameOutside s.dmem e.dmem (InRange (rspOf m0 - 8#64) 8)) :
    PastLAt cold rt S σ0 T pool wp cell sc a (tb + addrOf inTaskDtpoffLabel) m0 l fr Ex σ e :=
  P.write h (fun _ hq ↦ hq) P.tab hk hs fun q hq ↦ by
    have hf : Fragment.InFrag m0 2888 q := by
      have h8 := h.frame.1
      have h2 : (rspOf m0).toNat + 2888 ≤ 2 ^ 64 := h.frame.2.1
      have e1 : (rspOf m0 - 8#64).toNat = (rspOf m0).toNat - 8 := Fragment.sub_toNat (n := 8) h8
      rw [Sym.inRange_iff (by rw [e1]; omega), e1] at hq
      exact h.frame.inFrag_iff.2 (by omega)
    obtain ⟨h1, h2, h3⟩ := P.inFrag h hS8 hf
    exact ⟨h1, h2, h3, .inl hf⟩

/-- A byte of the stack that the caller gives the trampoline. -/
theorem lone_stk (h : BuildPreAt cold rt₀ S σ0 T pool wp cell tb sc proveBuildLoc a m0) {Sc : Nat} (hSc : Sc + 768 ≤ S)
    (hsp : rspOf e = rspOf m0 - 8#64) (hq : LoneStk Sc e q) :
    (rspOf m0).toNat - S ≤ q.toNat ∧ q.toNat < (rspOf m0).toNat + 8 := by
  have h1 := h.rtPre.1.1
  have e1 : (rspOf m0 - 8#64).toNat = (rspOf m0).toNat - 8 := Fragment.sub_toNat (n := 8) (by omega)
  unfold LoneStk at hq
  rw [hsp, e1] at hq
  omega

/-- **What the fragment has at a trampoline's entry**, with `Sc` bytes of stack for the claim. -/
theorem _root_.ProverAsm.Layout.X64.Build.PastLAt.loneRoom (h : BuildPreAt cold rt₀ S σ0 T pool wp cell tb sc
    proveBuildLoc a m0)
    (P : PastLAt cold rt S σ0 T pool wp cell sc a (tb + addrOf inTaskDtpoffLabel) m0 l fr Ex σ e) {Sc : Nat}
    (hSc : Sc + 768 ≤ S)
    (hsp : rspOf e = rspOf m0 - 8#64) : LoneRoom rt Sc sc.tbs sc.off cell σ l e := by
  have hS8 : 8 ≤ S := by omega
  have h0 := one_le h
  have h1 := h.rtPre.1.1
  have h2 : (rspOf m0).toNat + 2888 ≤ 2 ^ 64 := h.frame.2.1
  have e1 : (rspOf m0 - 8#64).toNat = (rspOf m0).toNat - 8 := Fragment.sub_toNat (n := 8) (by omega)
  have one : ∀ {q}, OffRt σ T sc.tbs sc.off l q → OffRt σ 1 sc.tbs sc.off l q := fun hx ↦
    ⟨hx.1, hx.2.1, fun i hi ↦ hx.2.2 i (by omega)⟩
  refine ⟨P.rt.1, fun i hi ↦ ?_, fun i hi ↦ P.rt.2.2.1.cellsGot i (by omega), by rw [hsp, e1]; omega,
      by rw [hsp, e1]; omega,
      fun q hq ↦ ?_,
    fun q hq ↦ ?_⟩
  · obtain ⟨t1, t2, t3, t4, t5, t6, t7⟩ := P.tls i (by omega)
    exact ⟨t1, t2, fun j hj ↦ t3 j (by omega), t4, t5, fun q hq ↦ ⟨(t6 q hq).1, (t6 q hq).2.1, fun j hj ↦
        (t6 q hq).2.2 j (by omega)⟩, t7⟩
  · have hq := lone_stk h hSc hsp hq
    by_cases hf : (rspOf m0).toNat ≤ q.toNat
    · have hj := JobByte.frame h hS8 P (q := q) ((frame_iff h).2 (by omega))
      exact ⟨one hj.off, hj.mapped⟩
    · have hs : scratchRet m0 S q := by
        unfold scratchRet
        rw [Sym.inRange_iff (by rw [Fragment.sub_toNat h1]; omega), Fragment.sub_toNat h1]
        omega
      obtain ⟨m1, m2⟩ := stack_firm h hs
      have hl : ¬ LooseF σ0 T sc fr m0 q := fun hx ↦ m2 (loose_mono P.sub hx)
      exact ⟨one (P.offRt hl (gotApart_byte (a := q) (n := 1) (fun x hx i hi hin ↦ h.rtPre.2.2.2.2.2 x hx i hi
          (BarFix.one hin ▸ hs))
        (by unfold InRange; simp)) fun hr ↦ h.frame.stackScratch hs hr), P.kept q hl m1⟩
  · obtain ⟨_, _, ht0, ht8, ht16, -, -⟩ := P.rt.2.2.1.topo
    have hid := P.rt.2.2.1.worker
    have hpm := P.rt.2.2.1.mapped
    have hnp := P.rt.2.2.1.noPanic
    have hq' : InRange (addrOf topologyLabel) topoBytes q ∨ InRange (addrOf poolLabel) poolStaticBytes q ∨
        InRange cell 8 q ∨
        InRange (addrOf globalPanicCountLabel) 8 q := by
      rcases hq with (hq | hq | hq) | hq
      · exact .inl hq
      · exact .inr (.inl hq)
      · exact .inr (.inr (.inl hq))
      · exact .inr (.inr (.inr hq))
    have hx := pool_byte h (.inl (.inr hq'))
    have hm : (e.dmem.get? q).isSome := by
      rcases hq' with hq | hq | hq | hq
      · obtain ⟨i, hi, rfl⟩ := inRange_eq hq
        have hi : i < 20 := hi
        by_cases h8 : i < 8
        · exact ht0.1 i h8
        by_cases h16 : i < 16
        · have := ht8.1 (i - 8) (by omega)
          rwa [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, add_ofNat_add, show 8 + (i - 8) = i by
              omega] at this
        · have := ht16.1 (i - 16) (by omega)
          rwa [show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, add_ofNat_add, show 16 + (i - 16) = i by
              omega] at this
      · exact BarFix.mapped hpm hq
      · exact BarFix.mapped hid.1 hq
      · exact BarFix.mapped hnp.1 hq
    have hl : ¬ LooseF σ0 T sc fr m0 q := fun hl ↦ by
      have hm0 : (m0.dmem.get? q).isSome := pool_isSome h (.inl (.inr hq'))
      exact (pool_firm h (.inl (.inr hq')) hm0).1 (loose_mono P.sub hl)
    refine ⟨fun hs ↦ ?_, one (P.offRt hl hx.2.2.2.2.1 hx.2.2.2.2.2.1), hm⟩
    have hs := lone_stk h hSc hsp hs
    by_cases hf : (rspOf m0).toNat ≤ q.toNat
    · exact hx.2.2.1 (h.frame.inFrag_iff.2 (by omega))
    · refine hx.2.1 ?_
      unfold scratchRet
      rw [Sym.inRange_iff (by rw [Fragment.sub_toNat h1]; omega), Fragment.sub_toNat h1]
      omega

/-- **The bytes of a job for the claim that the fragment runs itself**, from what a dispatch of it needs (`JobByte`). -/
theorem _root_.ProverAsm.Layout.X64.Build.PastLAt.lone_bytes (h : BuildPreAt cold rt₀ S σ0 T pool wp cell tb sc
    proveBuildLoc a
    m0)
    (P : PastLAt cold rt S σ0 T pool wp cell sc a (tb + addrOf inTaskDtpoffLabel) m0 l fr Ex σ e) {Sc : Nat}
    (hSc : Sc + 768 ≤ S)
    (hsp : rspOf e = rspOf m0 - 8#64) {stop : MachineState → Prop} {job : Job} {J Wr : BitVec 64 → Prop}
    {R W : Claim → BitVec 64 → Prop}
    (hJ : ∀ q, J q → JobByte S σ0 T pool wp cell sc m0 l σ e q)
    (hR : ∀ c q, ClaimOf 1 job.tasks c → R c q → J q ∨ CallGot q) (hW : ∀ c q, ClaimOf 1 job.tasks c → W c q → J q ∧
    Wr q)
    (hWr : ∀ q, Wr q → LooseF σ0 T sc fr m0 q) : ClaimBytes (loneDisp rt Sc sc.tbs sc.off job cell σ l e stop) J R W :=
    by
  have h0 := one_le h
  have h1 := h.rtPre.1.1
  have e1 : (rspOf m0 - 8#64).toNat = (rspOf m0).toNat - 8 := Fragment.sub_toNat (n := 8) (by omega)
  refine (P.loneRoom h hSc hsp).bytes (fun q hq ↦ ?_) hR fun c q hc hq ↦ ?_
  · have hj := hJ q hq
    refine ⟨?_, fun hx ↦ hj.pool (.inl (.inr (.inr (.inr (.inl hx))))), ⟨hj.off.1, hj.off.2.1, fun i hi ↦
        hj.off.2.2 i (by omega)⟩, hj.mapped⟩
    by_cases hs : LoneStk Sc e q
    · have := lone_stk h hSc hsp hs
      have := hj.stack
      refine .inr ?_
      rw [hsp, e1]
      omega
    · exact .inl hs
  · obtain ⟨hq, hw⟩ := hW c q hc hq
    have hj := hJ q hq
    have hl := loose_mono P.sub (hWr q hw)
    refine ⟨hq, fun hs ↦ ?_, fun hx ↦ hj.pool (.inl (.inr ?_))⟩
    · have h3 := lone_stk h hSc hsp hs
      have h4 := hj.stack
      exact (frame_firm h (by omega) (.inl (h.frame.inFrag_iff.2 (by omega)))).2 hl
    · rcases hx with (hx | hx | hx) | hx
      · exact .inl hx
      · exact .inr (.inl hx)
      · exact .inr (.inr (.inl hx))
      · exact .inr (.inr (.inr hx))

/-- **At the trampoline's return**: the runtime at `σ1` with the workers' lines `l1`, every byte that a job may use and
that the claim does not write as at its entry. -/
theorem _root_.ProverAsm.Layout.X64.Build.PastLAt.lone (h : BuildPreAt cold rt₀ S σ0 T pool wp cell tb sc proveBuildLoc
    a
    m0)
    (P : PastLAt cold rt S σ0 T pool wp cell sc a (tb + addrOf inTaskDtpoffLabel) m0 l fr Ex σ e) {Sc : Nat}
    (hSc : Sc + 768 ≤ S)
    (hsp : rspOf e = rspOf m0 - 8#64) {stop : MachineState → Prop} {job : Job} {W : Claim → BitVec 64 → Prop}
    {Q : Claim → List (BitVec 64 × Nat) →
    DataMem → Prop}
    {c : Claim} (hc : c.worker < T) {st : MachineState} (F : LoneEnd (loneDisp rt Sc sc.tbs sc.off job cell σ l e stop)
    T W Q
    c e st)
    (hW : ∀ q, W c q → LooseF σ0 T sc fr m0 q) :
    ∃ σ1 l1, PastLAt cold rt S σ0 T pool wp cell sc a (tb + addrOf inTaskDtpoffLabel) m0 l1 fr Ex σ1 st.data ∧
      (∀ b ∈ σ.live, (∀ i < T, b ≠ lineBlock (l i)) → b ∈ σ1.live ∧ ∀ i < T, b ≠ lineBlock (l1 i)) ∧
      ∀ q, JobByte S σ0 T pool wp cell sc m0 l σ e q → (st.data.dmem.get? q).isSome ∧
          (¬ W c q → st.data.dmem.get? q = e.dmem.get? q) := by
  have hS8 : 8 ≤ S := by omega
  have h1 := h.rtPre.1.1
  have h2 : (rspOf m0).toNat + 2888 ≤ 2 ^ 64 := h.frame.2.1
  have e1 : (rspOf m0 - 8#64).toNat = (rspOf m0).toNat - 8 := Fragment.sub_toNat (n := 8) (by omega)
  obtain ⟨bs, σ1, l1, -, ⟨g1, g2, g3, g4, g5, g6, g7⟩, -, hhole, hkept⟩ := F.run
  -- What the runtime had is loose.
  have rl : ∀ {q}, RtMem σ T l e.dmem q → LooseF σ0 T sc fr m0 q := fun {q} hx ↦ by
    rcases hx with hx | hx | ⟨i, hi, hx⟩
    · exact P.own q hx
    · exact P.none hx
    · exact P.lines i hi q hx
  have rl1 : ∀ {q}, RtMem σ 1 l e.dmem q → LooseF σ0 T sc fr m0 q := fun {q} hx ↦
    rl (hx.imp_right fun hx ↦ hx.imp_right fun ⟨i, hi, hx⟩ ↦ ⟨i, by omega, hx⟩)
  -- A byte off the stack and the cells that is not loose.
  have hstk : ∀ {q}, scratchRet e Sc q → scratchRet m0 S q := fun {q} hq ↦ by
    unfold scratchRet at hq ⊢
    rw [hsp] at hq
    have e2 : (rspOf m0 - 8#64 - BitVec.ofNat 64 Sc).toNat = (rspOf m0).toNat - 8 - Sc :=
        by rw [Fragment.sub_toNat (by omega), e1]
    rw [Sym.inRange_iff (by rw [e2]; omega), e2] at hq
    rw [Sym.inRange_iff (by rw [Fragment.sub_toNat h1]; omega), Fragment.sub_toNat h1]
    omega
  have hsame : ∀ {q}, ¬ W c q → ¬ RtMem σ T l e.dmem q → ¬ scratchRet m0 S q →
      (∀ i < T, ¬ InRange (scratchCell (sc.tbs i) sc.off) scratchCellBytes q)
    →
      st.data.dmem.get? q = e.dmem.get? q := fun {q} n1 n2 n3 n4 ↦ F.same q (by
    rintro (hx | hx | hx | hx)
    · exact n1 hx
    · exact n3 (hstk hx)
    · exact n4 _ hc hx
    · exact n2 (hx.imp_right fun hx ↦ hx.imp_right fun ⟨i, hi, hx⟩ ↦ ⟨i, Nat.lt_of_lt_of_le hi (one_le h), hx⟩))
  have firm : ∀ {q}, ¬ LooseF σ0 T sc fr m0 q → ¬ scratchRet m0 S q →
      (∀ i < T, ¬ InRange (scratchCell (sc.tbs i) sc.off) scratchCellBytes q) →
      st.data.dmem.get? q = e.dmem.get? q := fun hn ↦ hsame (fun hx ↦ hn (hW _ hx)) fun hx ↦ hn (rl hx)
  have pb : ∀ {q}, PoolBytes σ0 T pool wp cell sc.tbs m0.dmem q → (m0.dmem.get? q).isSome → st.data.dmem.get? q =
      e.dmem.get? q := fun hq hm ↦ by
    have hb := pool_byte h hq
    exact firm (fun hx ↦ (pool_firm h hq hm).1 (loose_mono P.sub hx)) hb.2.1 fun i hi hx ↦
      hb.2.2.2.2.2.1 ⟨_, List.mem_flatMap.2 ⟨i, List.mem_range.2 hi, List.mem_cons_self⟩, hx⟩
  have pm : ∀ {q}, 2 ≤ T → PoolBytes σ0 T pool wp cell sc.tbs m0.dmem q → st.data.dmem.get? q = e.dmem.get? q :=
      fun hT hq ↦ pb hq
    (pool_mapped h hT hq)
  refine ⟨σ1, l1, .of_parts h P.sub P.tab g1 (fun b hb n1 n2 ↦ g4 b (P.live b hb n1 n2) fun i hi ↦ P.live_ne h hb n1 n2
      hi) (fun q hq ↦ rl (g5 q hq))
      (fun i hi q hq ↦ rl (g3 i hi q hq)) (fun b hb hn q hq ↦ ?_) ⟨g7.1.trans P.threads.1, g7.2.trans P.threads.2⟩
        (fun q hh hu ↦ hhole q hh (P.hole q hh hu))
      (fun q hn hm ↦ hkept q (fun hx ↦ hn (rl hx)) (P.kept q hn hm)) (fun hT ↦ (P.since hT).trans ?_) g2
      (fun hT ↦ (P.idle hT).of_agree fun i hi ↦ pm hT (.inl (.inl ⟨hT, .inl (inR _ hi)⟩))) (fun q hq hm ↦ ?_)
          (fun q hq ↦ ?_), fun b hb hn ↦
        ⟨g4 b hb hn, fun i hi he ↦ ?_⟩, fun q hj ↦ ?_⟩
  · by_cases hb1 : b ∈ σ.live
    · exact P.new b hb1 hn q hq
    · exact rl (g6 b hb hb1 q hq)
  · exact .of_agree (fun q hn hm ↦ hkept q (fun hx ↦ hn (.inl hx)) hm) (fun q hq ↦ .inl (g5 q hq)) (fun i hi q hq ↦
      .inl (g3 i hi q hq)) g7
      (h.2.2.2.2.1.pre hT).pool.2.2.2.2.2.2.2.2.2.2.1 (fun q hq ↦ pm hT (.inl (.inl ⟨hT, hq.elim
        (fun hq ↦ .inl (BarFix.sub hq (show poolWorkers + 8 ≤ poolBytes by decide) (by decide))) fun hq ↦
            .inr (.inl hq)⟩))) fun q ⟨i, _, hi, hx⟩ ↦ pm hT (.inr (.inl ⟨i, hi, .inr (by
              rw [← (h.2.2.2.2.1.tls i hi).2.2.2.2.1, ← P.threads.1]; exact hx)⟩))
  · have hb : PoolBytes σ0 T pool wp cell sc.tbs m0.dmem q := .inl (.inr hq)
    have hx := pool_byte h hb
    have hf := pool_firm h hb hm
    rw [pb hb hm]
    refine P.same q ?_
    rintro (hy | hy | hy | ⟨r, hr, hy⟩ | hy)
    · exact static_dispatch h hq hm hy
    · exact hx.2.2.1 hy
    · exact hx.2.2.2.1 hy
    · exact hx.2.2.2.2.2.2 ⟨r, P.sub r hr, hy⟩
    · exact hf.2 (P.tab q hy)
  · obtain ⟨n1, n2, n3, n4, n5⟩ := off_dispatch h (it := tb + addrOf inTaskDtpoffLabel) (fun hx ↦ hq
      (hx.elim .inl fun hx ↦ .inr (hx.elim .inl fun hx ↦ .inr (.inl hx))))
    refine (firm (fun hx ↦ ?_) n3 fun i hi hx ↦ hq (.inl (.inr (.inr (.inr (.inr (.inl ⟨i, hi, .inl hx⟩))))))).trans
        (P.same q hq)
    rcases hx with (hx | hx | ⟨i, hi, hx⟩) | hx
    · exact n2 hx
    · exact unm_none hx n1
    · exact hq (.inl (.inr (.inr (.inr (.inr (.inl ⟨i, hi, .inr hx⟩))))))
    · exact hq (.inr (.inr (.inr (.inl hx))))
  · obtain ⟨hla, hld, hlm⟩ := P.rt.1.2.1
    have hbm := hlm b hb
    have h0 : InRange b.1 b.2 b.1 := by
      unfold InRange
      rw [BitVec.sub_self]
      exact hbm.2.2.2.2.1
    rcases g3 i hi b.1 (he ▸ h0) with hx | hx | ⟨j, hj, hx⟩
    · have := hla b hb _ h0
      rw [BarFix.at_off] at this
      exact this hx
    · exact unm_none hx (BarFix.mapped hbm.1 h0)
    · exact live_not_both ⟨hla, hld, hlm⟩ hb ((P.tls j hj).2.1 (line_pos hx)) (hn j hj) h0 hx
  · have hr : ¬ RtMem σ T l e.dmem q := by
      rintro (hx | hx | ⟨i, hi, hx⟩)
      · exact hj.off.1 hx
      · exact unm_none hx hj.mapped
      · exact hj.off.2.2 i hi (.inr hx)
    refine ⟨hkept q hr hj.mapped, fun hw ↦ F.same q ?_⟩
    rintro (hx | hx | hx | hx)
    · exact hw hx
    · have h3 : scratchRet e Sc q := hx
      unfold scratchRet at h3
      rw [hsp] at h3
      have e2 : (rspOf m0 - 8#64 - BitVec.ofNat 64 Sc).toNat = (rspOf m0).toNat - 8 - Sc :=
          by rw [Fragment.sub_toNat (by omega), e1]
      rw [Sym.inRange_iff (by rw [e2]; omega), e2] at h3
      exact hj.stack (by omega)
    · exact hj.off.2.2 _ hc (.inl hx)
    · exact hr (hx.imp_right fun hx ↦ hx.imp_right fun ⟨i, hi, hx⟩ ↦ ⟨i, Nat.lt_of_lt_of_le hi (one_le h), hx⟩)

end

#guard_axioms ProverAsm.Layout.X64.Build.PastLAt.loneRoom
#guard_axioms ProverAsm.Layout.X64.Build.PastLAt.lone_bytes
#guard_axioms ProverAsm.Layout.X64.Build.PastLAt.lone

end ProverAsm.Layout.X64.Build.Disp
