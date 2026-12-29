module

public import ProverX64V3Clmul.Pool.SegRun.Inline
public import ProverX64V3Clmul.Pool.SegRun.Once
public import ProverAsm.Runtime.X64.OnceLone
import ProverAsm.Runtime.SharedRt
import ProverAsm.Heavy

/-!
# The segments' claim on the caller's thread, from its confined walk (x86-64)

`cell_inline`: with one thread the segment worker runs all segments as one claim, alone. Its confined walk (`ClaimRunOnce`), the premise of the dispatch
(`cell_runs`), is a run of the program (`OnceGo.lone`) that ends as `seg_inline` asks (`InlOut`), with the same end `CellOut` as the dispatch: one claim, the
scratches' lines as they were.
-/

namespace ProverX64V3Clmul.Pool.SegRun

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Runtime
open ProverAsm.Runtime.Topo ProverAsm.Runtime.Hrk
open ProverX64V3Clmul.Pool.FinishCall

public section

variable [Host] {F : SiteG} {rt : Runtime} {k ko n N0 : Nat} {J Rd Wr : BitVec 64 → Prop} {W : Claim → BitVec 64 → Prop} {O : OnceCell}
  {Q : Claim → List (BitVec 64 × Nat) → DataMem → Prop} {N : Claim → Nat} {ids : Prop}

/-- **The one claim, alone.** `hn0`: there is a segment. `hhu`: no byte of the hole is data memory. `hew`: the GOT slot of `__errno_location` does not wrap
around. `hnw`, `hnj`: if the claim reads its worker's number, the word does not wrap around and is none of the job's bytes. `hrun`: the claim's confined walk,
and what the job shows of its bytes and of the cell. -/
theorem cell_inline (L : LoneLib rt (F.tbs 0)) (hop : NativeRustcX64.Placed ProverX64V3Clmul.Isa.OnceCall.code ko) (h : F.PassCtx rt) (hT : F.T = 1)
    (hj : F.JobPreWide (cellJob n J Rd Wr W O)) (hn0 : 0 < n) (hhu : HoleUnmapped F.d) (hew : NoWrap (gotAddr "__errno_location") 8)
    (hem : ∀ q, InRange (gotAddr "__errno_location") 8 q → (F.d.get? q).isSome ∧ ¬ F.σ.own q ∧ ¬ stk F.R F.S q ∧ ¬ InRange F.it 1 q ∧ ¬ InRange O.a 4 q)
    (hnw : ids → NoWrap (F.tbs 0 + addrOf workerIdDtpoffLabel) 8) (hcw : F.cell = F.tbs 0 + addrOf workerIdDtpoffLabel)
    (hnj : ids → ∀ q, Num (F.tbs 0) q → ¬ J q)
    {stop : MachineState → Prop} (hrun : ∀ m, InlIn F k n m → ClaimRunOnce O rt F.Sd F.T F.tbs ids (F.jobOf (cellJob n J Rd Wr W O)) F.cell J (fun _ ↦ Rd) W Q N stop m.dmem ∧
      OnceUse F.T n J O (fun _ ↦ Rd) W Q m.dmem) {m : MachineData} (I : InlIn F k n m) :
    Eventually (step1 Host.exe) (fun st ↦ stop st ∨ InlOut F rt (cellJob n J Rd Wr W O) (CellOut F n O Q) m st) ⟨m, Kraken.label! segTrampoline⟩ := by
  obtain ⟨hwalk, hU⟩ := hrun m I
  have hF := h.stack.frame
  have hsd := h.stack.sd
  have hlo := hF.lo
  have hhi := hF.hi
  have hal := h.stack.align
  let c : Claim := ⟨0, n, 0⟩
  have hc : ClaimOf F.T n c := ⟨hn0, Nat.le_refl _, by show 0 < F.T; omega⟩
  have N : F.Near m.dmem := I.near h
  have hrspN : (rspOf m).toNat = F.R.toNat - 8 := by rw [I.rsp]; bv_omega
  -- the claim's stack
  have hstk : ∀ {q}, scratchRet m F.Sd q → stk F.R F.S q ∧ q.toNat < F.R.toNat := fun {q} hq ↦ by
    have hq' : scratchRet m (F.Sd + drainFrame) q := by
      unfold scratchRet InRange at *
      rw [I.rsp] at *
      bv_omega
    exact ⟨h.drain_stk I.rsp hq', h.drain_below I.rsp hq'⟩
  have near : ∀ {q}, (F.d.get? q).isSome → (m.dmem.get? q).isSome := fun hq ↦ N.kept _ hq
  have hJ : ∀ {q}, J q → (m.dmem.get? q).isSome ∧ OffRt F.σ F.T F.tbs F.off F.lines q ∧ ¬ scratchRet m F.Sd q := fun {q} hq ↦ by
    rcases hj.at_ q hq with hin | hS
    · obtain ⟨o, ho, rfl⟩ := range_exists hin
      rw [ProverAsm.Runtime.add_ofNat_add_ofNat]
      obtain ⟨e, hs⟩ := h.frame_byte (o := 24 + o) (by omega)
      exact ⟨near (h.stk_off hs).1, (h.stk_off hs).2, fun hx ↦ by have := (hstk hx).2; omega⟩
    · exact ⟨near hS.m, hS.off, fun hx ↦ hS.stk (hstk hx).1⟩
  have hWJ : ∀ {q}, W c q ∨ O.A q → J q := fun hq ↦ (hj.wrJ _ (hj.wr c _ hq)).1
  have hrt := N.rtAt h
  have htl := N.tls h
  have hnum : ∀ {q}, Num (F.tbs 0) q → (m.dmem.get? q).isSome ∧ ¬ F.σ.own q ∧ ¬ stk F.R F.S q := fun {q} hq ↦
    have hS := h.stat (q := q) (.inr (by rw [hcw]; exact hq))
    ⟨near hS.m, hS.off.1, hS.stk⟩
  have hso : StackOk m F.Sd := ⟨by omega, by omega, fun i hi ↦ near (h.stk_off (hstk (by
    unfold scratchRet
    exact inRange_add hi)).1).1⟩
  have hgs : GotSeen m F.Sd := ⟨fun l hl ↦ ⟨(hrt.2.2.1 l hl).1, (hrt.2.2.1 l hl).2.1⟩, fun q hq ↦ (h.stk_off (hstk hq).1).2.2.1⟩
  have hcellw : WordAt m.dmem F.cell 8 0 := N.word (fun i hi ↦ h.stat (.inr (inRange_add hi))) h.cellW
  have hcp : ClaimPre F.Sd (F.jobOf (cellJob n J Rd Wr W O)) F.cell (fun _ ↦ True) J (fun _ _ ↦ True) c m := by
    refine ⟨I.rdi, ?_, ?_, hso, ?_, fun p hp hx ↦ (hJ hx).2.2 hp, hcellw, trivial, trivial, I.df⟩
    · rw [I.rsi]; rfl
    · rw [I.rdx, BitVec.toNat_ofNat]
      have : n < 2 ^ 55 := hj.tasks
      exact Nat.mod_eq_of_lt (by omega)
    · omega
  have hgo := hwalk c hc m hcp hgs (fun hi ↦ ⟨by rw [← hcw]; exact hcellw, hnw hi, fun q hq hs ↦ (hnum hq).2.2 (hstk hs).1, hnj hi⟩)
    (fun q hq ↦ (hJ hq).1) (near_hole h N hhu) fun _ _ ↦ rfl
  have h0 : OnceLonePre O rt F.Sd F.σ (RdNum ids (F.tbs 0) Rd) (W c) m := by
    refine ⟨⟨hso, hrt.1, hrt.2.1, fun q hq ↦ (h.stk_off (hstk hq).1).2.1, hrt.2.2, fun l hl i hi hs ↦ ?_⟩, fun p hp ↦ ?_, fun l hl i hi hp ↦ ?_, fun q hq ha ↦ ?_,
      hU.word, hU.noWrap, hU.read, near_hole h N hhu, ⟨hew, fun q hq ↦ ?_⟩, hU.entry.imp_right fun ⟨h1, h2⟩ ↦ ⟨h1, fun b hb ↦ ⟨fun l hl i hi hin ↦ ?_, fun q hq ↦ ?_⟩⟩,
      fun q hq ↦ have h' := hJ (hU.other q hq); ⟨h'.1, h'.2.1.1⟩, hU.valueOff⟩
    · exact (hgs.2 _ hs) l hl i hi (BarFix.self _)
    · rcases hp with (hp | ⟨-, hp⟩) | hp | hp
      · have := hJ (hj.rd p hp); exact ⟨this.1, this.2.1.1⟩
      · exact ⟨(hnum hp).1, (hnum hp).2.1⟩
      · have := hJ (hWJ (.inl hp)); exact ⟨this.1, this.2.1.1⟩
      · have := hJ (hWJ (.inr hp)); exact ⟨this.1, this.2.1.1⟩
    · exact (hJ (hWJ hp)).2.1.2.1 l hl i hi (BarFix.self _)
    · rcases hq with (hq | ⟨-, hq⟩) | hq | hq
      · exact hU.off c q hc (.inl hq) ha
      · exact (hj.wrJ q (hj.wr c q (.inr ha))).2.2.1 (.inr (by rw [hcw]; exact hq))
      · exact hU.off c q hc (.inr hq) ha
      · exact (hJ (hWJ (.inr ha))).2.2 hq
    · obtain ⟨e1, e2, e3, e4, e5⟩ := hem q hq
      exact ⟨near e1, e2, fun hs ↦ e3 (hstk hs).1, e5⟩
    · exact (h2 _ ⟨b, hb, hin⟩).2.1 l hl i hi (BarFix.self _)
    · obtain ⟨e1, e2, e3⟩ := h2 q ⟨b, hb, hq⟩
      have e4 := hJ e1
      refine ⟨⟨e4.1, e4.2.1.1⟩, fun hx ↦ hx.elim (e3 c hc).2 fun hx ↦ hnj hx.1 q hx.2 e1, (e3 c hc).1, e4.2.2⟩
  obtain ⟨s1, s2⟩ := h0.start (k := ko)
  refine (OnceGo.lone L hop h0 _ _ _ _ _ _ s1 s2 hgo).monoR fun st h1 ↦ h1.imp_right fun ⟨σ', bs, pub, md, hH, hcell, hmd, hend⟩ ↦ ?_
  obtain ⟨p1, p2, p3, p4, p5⟩ := hend
  have hB := hH.body
  have hz : ∀ {q}, (m.dmem.get? q).isSome → ¬ F.σ.own q → ¬ Zone F.σ [] m q := fun h1 h2 hz ↦
    hz.elim h2 fun hz ↦ hz.elim (isNone_absurd h1) fun ⟨_, hb, _⟩ ↦ absurd hb List.not_mem_nil
  have hzr : ∀ {q}, Zone F.σ [] m q → RtMem F.σ F.T F.lines m.dmem q := fun hz ↦
    hz.elim .inl fun hz ↦ .inr (hz.imp_right fun ⟨_, hb, _⟩ ↦ absurd hb List.not_mem_nil)
  have hlive : ∀ {b}, b ∈ F.σ.live → b ∈ σ'.live := fun hb ↦ hH.live.mem_iff.mpr (List.mem_append_right _ (List.mem_append_right _ hb))
  -- a block of the claim's was not live at its entry
  have fresh : ∀ {b}, b ∈ bs ∨ b ∈ pub → b ∈ σ'.live ∧ b ∉ F.σ.live := fun {b} hb ↦ by
    have hb' : b ∈ bs ++ pub := List.mem_append.mpr hb
    have hl : b ∈ σ'.live := hH.live.mem_iff.mpr (by rw [← List.append_assoc]; exact List.mem_append_left _ hb')
    refine ⟨hl, fun hb0 ↦ ?_⟩
    have hp : ((bs ++ pub) ++ F.σ.live).Pairwise fun b b' ↦ Apart b.1 b.2 b'.1 b'.2 := by
      rw [List.append_assoc]
      exact (hH.live.pairwise_iff fun {_ _} h ↦ Or.symm h).mp hB.at_.2.1.2.1
    have ha := (List.pairwise_append.mp hp).2.2 b hb' b hb0
    have hpos := (hB.at_.2.1.2.2 b hl).2.2.2.2.1
    unfold Apart at ha
    omega
  have off : ∀ {b}, b ∈ bs → b ∉ pub := fun {b} hb hb' ↦ by
    have hl : b ∈ σ'.live := hH.live.mem_iff.mpr (List.mem_append_left _ hb)
    have hp := (hH.live.pairwise_iff fun {_ _} h ↦ Or.symm h).mp hB.at_.2.1.2.1
    have ha := (List.pairwise_append.mp hp).2.2 b hb b (List.mem_append_left _ hb')
    have hpos := (hB.at_.2.1.2.2 b hl).2.2.2.2.1
    omega
  have notLine : ∀ {b}, b ∉ F.σ.live → ∀ w < F.T, b ∉ lineTok (F.lines w) := fun hb w hw hx ↦ by
    obtain ⟨rfl, hpos⟩ := mem_lineTok.1 hx
    exact hb ((htl w hw).2.1 hpos)
  have offW : ∀ {q}, (m.dmem.get? q).isSome → ¬ F.σ.own q → (∀ w < F.T, InRange (scratchCell (F.tbs w) F.off) scratchCellBytes q → False) ∨
      ¬ J q → ¬ scratchRet m F.Sd q → ¬ J q → st.data.dmem.get? q = m.dmem.get? q := fun h1 h2 _ h4 h5 ↦
    hB.same _ fun hx ↦ hx.elim (hz h1 h2) fun hx ↦ hx.elim (fun hx ↦ h5 (hWJ hx)) h4
  have hstep : RtStep rt F.T F.tbs F.off F.σ F.lines σ' F.lines m st.data := by
    refine ⟨hB.at_, fun i hi ↦ ?_, fun i hi p hp ↦ .inr (.inr ⟨i, hi, hp⟩), fun b hb _ ↦ hlive hb, fun p hp ↦ hzr (hB.own p hp),
      fun b hb hn p hp ↦ hzr (((hB.new b hb).resolve_left hn) p hp), hB.thr⟩
    obtain ⟨t1, t2, t3, t4, t5, t6, t7⟩ := htl i hi
    have cellB : ∀ {q}, InRange (scratchCell (F.tbs i) F.off) scratchCellBytes q → (m.dmem.get? q).isSome := fun hq ↦ BarFix.mapped t1.2.2.2.2.2.2.2.2.1 hq
    refine ⟨scratchAt_keep t1 (fun q hq ↦ ?_) fun q hq ↦ ?_, fun hp ↦ hlive (t2 hp), t3, fun p hp ↦ ⟨fun ho ↦ hz (cellB hp) (t4 p hp).1 (hB.own p ho), (t4 p hp).2⟩,
      (congrFun hB.thr.1 i).trans t5, fun p hp ↦ ⟨hB.kept p (hz (t6 p hp).1 (t6 p hp).2.1) (t6 p hp).1, fun ho ↦ hz (t6 p hp).1 (t6 p hp).2.1 (hB.own p ho), (t6 p hp).2.2⟩,
      fun p hp b hb hin ↦ ?_⟩
    · refine offW (cellB hq) (t4 q hq).1 (.inr fun hx ↦ (hJ hx).2.1.2.2 i hi (.inl hq)) (fun hs ↦ (h.stk_off (hstk hs).1).2.2.2 i hi (.inl hq))
        fun hx ↦ (hJ hx).2.1.2.2 i hi (.inl hq)
    · have hl := t2 (linePos hq)
      exact live_mapped hB.at_.2.1 (hlive hl) hq
    · refine (hB.new b hb).elim (fun hb ↦ t7 p hp b hb hin) fun hn ↦ ?_
      rcases hp with hp' | hp'
      · exact hz (cellB hp') (t4 p hp').1 (hn p hin)
      · exact hz (t6 p hp').1 (t6 p hp').2.1 (hn p hin)
  have hnewl : ∀ b ∈ σ'.live, b ∉ F.σ.live → b ∈ bs ∨ b ∈ pub := fun b hb hn ↦ by
    rcases List.mem_append.mp (hH.live.mem_iff.mp hb) with hb | hb
    · exact .inl hb
    · exact .inr ((List.mem_append.mp hb).resolve_right hn)
  refine
    { pc := p1
      rsp := p2
      rbx := p3 .rbx rfl
      df := p4
      step := ⟨σ', F.lines, hstep, fun p hp hm ↦ hB.kept p (fun hx ↦ hp (hzr hx)) hm, ?_⟩
      same := fun q hq ↦ hB.same q fun hx ↦ hq ?_ }
  swap
  · rcases hx with hx | hx | hx
    · exact .inr (.inr (.inr (hzr hx)))
    · exact .inl (hj.wr c q hx)
    · refine .inr (.inl ?_)
      unfold scratchRet InRange at *
      rw [I.rsp] at *
      bv_omega
  -- the job's end, for the value's new blocks `new`
  have fin : ∀ new, (∀ b, b ∈ new ↔ b ∈ pub) → ((new = [] ∧ (WordAt m.dmem O.a 4 3 ∧ WordAt st.data.dmem O.a 4 3 ∧
        (∀ q, O.V q → st.data.dmem.get? q = m.dmem.get? q) ∨ ∃ hs, O.Built hs st.data.dmem ∧ O.Built hs m.dmem)) ∨
      WordAt m.dmem O.a 4 3 ∧ O.Built new st.data.dmem) → CellOut F n O Q m st.data.dmem σ' F.lines := fun new hnew hv ↦ by
    refine ⟨[c], fun _ ↦ bs, new, ⟨rfl, hn0, Nat.le_refl _, hc.2.2, Nat.le_refl _⟩, fun x hx ↦ ?_, fun b hb ↦ ?_, fun x hx y hy hne ↦ ?_, fun _ _ b hb h' ↦ off hb ((hnew b).1 h'), fun b hb hn ↦ ?_,
      fun p hp hh ↦ hB.hole p hp hh, fun _ _ ↦ rfl, hv⟩
    · rw [List.mem_singleton.mp hx]; exact p5
    · have hb' : b ∈ bs ∨ b ∈ pub := hb.imp (fun ⟨_, _, hb⟩ ↦ hb) (hnew b).1
      exact ⟨(fresh hb').1, notLine (fresh hb').2, .inl (fresh hb').2⟩
    · exact absurd ((List.mem_singleton.mp hx).trans (List.mem_singleton.mp hy).symm) hne
    · by_cases hl : b ∈ F.σ.live
      · exact .inr (hn.resolve_left fun h ↦ h hl)
      · refine .inl ?_
        rcases hnewl b hb hl with hb | hb
        · exact List.mem_append_left _ (List.mem_flatMap.mpr ⟨c, List.mem_singleton_self _, hb⟩)
        · exact List.mem_append_right _ ((hnew b).2 hb)
  have seen : ∀ {hs}, CellSeen O F.Sd F.σ (RdNum ids (F.tbs 0) Rd) (W c) m hs pub st.data → CellOut F n O Q m st.data.dmem σ' F.lines := fun {hs} hs' ↦ by
    rcases hs'.origin with ⟨rfl, ho⟩ | ⟨hw, ho⟩
    · exact fin [] (fun _ ↦ .rfl) (.inl ⟨rfl, .inr ⟨hs, hs'.built, ho⟩⟩)
    · exact fin hs (fun b ↦ (ho b).symm) (.inr ⟨hw, hs'.built⟩)
  cases md with
  | closed =>
    rcases hcell with hx | ⟨hs, hx⟩
    · obtain rfl := hx.pub
      exact fin [] (fun _ ↦ .rfl) (.inl ⟨rfl, .inl ⟨hx.start, hx.word, hx.value⟩⟩)
    · exact seen hx
  | seen hs => exact seen hcell
  | run o => exact absurd hmd (by simp [OnceMode.open?])

end

end ProverX64V3Clmul.Pool.SegRun

#guard_axioms ProverX64V3Clmul.Pool.SegRun.cell_inline
