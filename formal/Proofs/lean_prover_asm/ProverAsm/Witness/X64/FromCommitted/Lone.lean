module

public import ProverAsm.Witness.X64.FromCommitted.Site
public import ProverAsm.Runtime.X64.LoneAlloc
public import ProverX64V3Clmul.Mle.FillTab.Claims
import ProverAsm.Heavy

/-!
# `from_committed` runs its tasks itself

With one block, or one thread, the function calls the job's trampoline with all tasks (directives `323` to `330`). `AtTasks.lone_run`: from the
trampoline's entry `e` to its return, whose state is `Ran`'s.
-/

namespace ProverAsm.Witness.X64.FromCommitted

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.KeccakGkr
open ProverAsm.Witness.X64.Tramp.Fc (FcEnv)

@[expose] public section

/-- The claim of all tasks. -/
def Fn.all (c : Fn) : Claim := ⟨0, c.w, 0⟩

/-- **At the trampoline's entry**, called from directive `330`: `s` the state before, `S1` the stack of the claims. -/
structure Entered [Kraken.Labels] (c : Fn) (ext sv : BitVec 64) (s e : MachineData) : Prop where
  rsp : rspOf e = c.fr
  rdi : reg e .rdi = (c.env ext sv).data
  rsi : reg e .rsi = 0
  rdx : reg e .rdx = BitVec.ofNat 64 c.w
  r15 : e.regs.get64 .r15 = s.regs.get64 .r15
  df : e.df = false
  kept : Kept s.dmem e.dmem
  same : SameOutside s.dmem e.dmem (InRange c.fr 8)

end

public section

variable [Kraken.Labels] {c : Fn} {σ1 : RtState} {ext sv : BitVec 64} {s e : MachineData} {q : BitVec 64} {S1 : Nat}

/-- The bytes of the trampoline's stack, on the function's. -/
theorem Fn.Pre.lone_stk (hc : c.Pre) (hS : S1 + 984 ≤ c.S) (hsp : rspOf e = c.fr) (hq : LoneStk S1 e q) :
    scratchRet c.m c.S q ∧ q.toNat < c.fr.toNat + 16 := by
  have h1 := hc.2.2.1.1.1
  obtain ⟨f1, f2, -⟩ := hc.fr_nat (by omega)
  unfold LoneStk at hq
  rw [hsp] at hq
  exact ⟨(Fn.stk_iff hc.2.2.1.1 (by omega)).2.2.1.2 (by omega), hq.2⟩

/-- **What the function has at the trampoline's entry.** -/
theorem AtTasks.room (h : AtTasks c σ1 ext sv s) (hc : c.Pre) (hS : S1 + 984 ≤ c.S) (E : Entered c ext sv s e) :
    LoneRoom c.rt S1 c.sc.tbs c.sc.off c.cell σ1 c.sc.lines e := by
  have h1 := hc.2.2.1.1.1
  obtain ⟨f1, f2, f3⟩ := hc.fr_nat (by omega)
  have hP := h.past.rt.2.2.1
  have h0 : 0 < c.T := by
    obtain ⟨_, _, -, -, -, -, h0⟩ := hc.poolReady.1.1
    exact h0
  have low : ∀ {q}, InRange c.fr 8 q → scratchRet c.m c.S q := fun {q} hq ↦ by
    rw [Sym.inRange_iff (by omega)] at hq
    exact (Fn.stk_iff hc.2.2.1.1 (by omega)).2.2.1.2 (by omega)
  have one : ∀ {q}, OffRt σ1 c.T c.sc.tbs c.sc.off c.sc.lines q → OffRt σ1 1 c.sc.tbs c.sc.off c.sc.lines q := fun hx ↦
    ⟨hx.1, hx.2.1, fun i hi ↦ hx.2.2 i (by omega)⟩
  have stk : ∀ {q}, scratchRet c.m c.S q → OffRt σ1 c.T c.sc.tbs c.sc.off c.sc.lines q ∧ (s.dmem.get? q).isSome := fun {q} hs ↦ by
    have hn := hc.stk_disp hs
    obtain ⟨i, hi, e⟩ := Tramp.eq_add_of_inRange hs
    exact ⟨h.off hn fun l hl i hi hx ↦ hc.2.2.1.2.2.2.2.2 l hl i hi (by rw [Tramp.inRange_one.mp hx]; exact hs),
      h.past.kept _ (fun hx ↦ hn (rtMem_disp hx)) (by rw [e]; exact hc.2.2.1.1.2.2 i hi)⟩
  have hrt := h.past.rt.1
  refine ⟨⟨c.rt.inv_frame σ1 _ _ hrt.1 fun p hp ↦ E.same p fun hx ↦ (stk (low hx)).1.1 hp, ProverX64V3Clmul.Runtime.LiveApart.of_kept hrt.2.1 E.kept,
      ProverX64V3Clmul.Runtime.GotSlots.of_sameOutside hrt.2.2 E.same fun l hl i hi hx ↦
        (stk (low hx)).1.2.1 l hl i hi (Tramp.inRange_one.mpr rfl)⟩, ?_, fun i hi ↦ hP.2.1 i (by omega), ?_, ?_, fun q hq ↦ ?_, fun q hq ↦ ?_⟩
  · have ht := ProverX64V3Clmul.Mle.FillTab.TlsScratch.of_sameOutside hP.1.2.2.2.1 E.kept E.same fun i hi q hq hw ↦
      (stk (low hw)).1.2.2 i hi (.inl hq)
    intro i hi
    obtain ⟨t1, t2, t3, t4, t5, t6, t7⟩ := ht i (by omega)
    exact ⟨t1, t2, fun j hj ↦ t3 j (by omega), t4, t5, fun q hq ↦ ⟨(t6 q hq).1, (t6 q hq).2.1, fun j hj ↦ (t6 q hq).2.2 j (by omega)⟩, t7⟩
  · rw [E.rsp]; omega
  · rw [E.rsp]; omega
  · obtain ⟨k1, k2⟩ := stk (hc.lone_stk hS E.rsp hq).1
    exact ⟨one k1, E.kept q k2⟩
  · have hr : DispatchReads c.pool c.wp c.T c.cell c.m.dmem q := by
      rcases hq with (hq | hq | hq) | hq
      · exact .inr (.inl hq)
      · exact .inr (.inr (.inl hq))
      · exact .inr (.inr (.inr (.inl hq)))
      · exact .inr (.inr (.inr (.inr hq)))
    obtain ⟨r1, r2, r3, r4, -⟩ := hc.reads (.inl hr)
    have hm := PoolReady.reads_mapped hc.poolReady (.inl hr)
    have hx : ¬ RtMem c.σ c.T c.sc.lines c.m.dmem q := fun hx ↦ hc.rt_pool hx (.inl hr)
    refine ⟨fun hs ↦ r1 (hc.lone_stk hS E.rsp hs).1, one ⟨fun ho ↦ hx (h.past.own ho), r3, fun i hi hy ↦ r4 ?_⟩, E.kept q (h.past.kept q hx hm)⟩
    rcases hy with hy | hy
    · exact ⟨_, List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, List.mem_cons_self⟩, hy⟩
    · exact ⟨_, List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, List.mem_cons_of_mem _ List.mem_cons_self⟩, hy⟩

end

public section

variable [Host] {c : Fn} {σ1 : RtState} {ext sv : BitVec 64} {s e : MachineData} {S1 S2 : Nat}

/-- **The step of the runtime that a job makes**, as one of the function's: `s` the state before the job, `st` after it, which has every byte that the
pool uses; the runtime's step is stated from a memory `d` with the bytes of `s`. -/
theorem AtTasks.dispatchRt (h : AtTasks c σ1 ext sv s) (hc : c.Pre) {σ2 : RtState} {l2 : Nat → BitVec 64 × Nat} {m st : MachineData}
    (hk : Kept s.dmem m.dmem) (hr : RtStep c.rt c.T c.sc.tbs c.sc.off σ1 c.sc.lines σ2 l2 m st)
    (hsame : ∀ q, PoolMem c.pool c.wp c.T s.dmem q ∨ PoolFixed c.T c.wp c.cell q → st.dmem.get? q = s.dmem.get? q)
    (hid : ∀ q, IdMem c.T c.sc.tbs q → st.dmem.get? q = s.dmem.get? q) :
    DispatchRt c.rt σ1 σ2 c.pool c.wp c.cell c.T c.sc [] l2 s st := by
  obtain ⟨g1, g2, g3, g4, g5, g6, g7⟩ := hr
  have hP := h.past.rt.2.2.1
  have hown : ∀ {q}, (m.dmem.get? q).isNone → (s.dmem.get? q).isNone := fun {q} hq ↦ by
    cases hd : s.dmem.get? q with
    | none => rfl
    | some v => exact absurd (hk q (by rw [hd]; rfl)) (fun hx ↦ some_none hx hq)
  have rt : ∀ {q}, RtMem σ1 c.T c.sc.lines m.dmem q → RtMem σ1 c.T c.sc.lines s.dmem q := fun hq ↦ hq.imp_right fun hq ↦ hq.imp_left hown
  -- a line shares no byte with what the pool uses
  have line : ∀ {b : BitVec 64 × Nat} {q}, InRange b.1 b.2 q → DispatchReads c.pool c.wp c.T c.cell c.m.dmem q ∨
      WorkerMem c.σ c.wp c.T c.sc.tbs c.m.dmem q → ∀ i < c.T, b ≠ lineBlock (c.sc.lines i) := fun hq hx i hi e ↦
    hc.rt_pool (.inr (.inr ⟨i, hi, e ▸ hq⟩)) hx
  have hready : PoolReady σ2 c.T c.pool c.wp c.cell { c.sc with lines := l2 } st.dmem := by
    refine PoolReady.carry (sc := c.sc) (lines' := l2) hP g7 g1.2.1 g1.2.2 g2 (fun b hb ⟨q, hq, hm⟩ ↦ g4 b hb (line hq (h.past.pool (.inl hm))))
      (fun i h0 hi ↦ ?_) (fun hT ↦ (hP.1.2.1 hT).words.keep fun q hq ↦ hsame q (.inl ⟨hT, .inl hq⟩)) (fun q hq ↦ hsame q (.inr hq))
      (fun hT ↦ Woken.of_kept fun q hq ↦ hsame q (.inl ⟨hT, .inr (.inl hq)⟩))
      fun hw ↦ hw.of_same (fun hT q hq ↦ hsame q (.inl ⟨hT, .inr (.inl hq)⟩)) hid
    have hl := ((hP.1.2.2.2.2.2.2.1 (by omega)).2.2.2 i h0 hi).1
    have hpos := (h.past.rt.1.2.1.2.2 _ hl).2.2.2.2.1
    have hin : InRange (σ1.thr i) threadBytes (σ1.thr i + BitVec.ofNat 64 0) := Tramp.Run.inRange_add hpos
    refine g4 _ hl (line hin (.inr (.inr ⟨by omega, .inl ⟨i, h0, hi, .inl ?_⟩⟩)))
    have e := congrFun h.past.rt.2.2.2.2.2.2.2.2 i
    rw [← e]; exact hin
  refine ⟨g1, fun b hb hn _ ↦ g4 b hb fun i hi e ↦ hn (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, e.symm⟩), hready, fun q hq ↦ .inl ?_,
    fun i hi q hq ↦ .inl (rt (g3 i hi q hq)), fun b hb hn q hq ↦ .inl (rt (g6 b hb hn q hq)), fun q hq ↦ ?_, g7⟩
  · exact (ProverX64V3Clmul.Runtime.poolMem_congr (fun q' hq' ↦ hsame q' (.inl ⟨hq.1, .inr (.inl hq')⟩)) q).mp hq
  · refine (rt (g5 q hq)).imp_right fun hx ↦ hx.imp_right fun ⟨i, hi, hx⟩ ↦ ⟨_, ?_, hx⟩
    exact List.mem_append_right _ (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩)

/-- **The tasks, run by the function itself**: from the trampoline's entry to its return. -/
theorem AtTasks.lone_run {Stp : MachineState → Prop} (h : AtTasks c σ1 ext sv s) (hc : c.Pre) (hw : 0 < c.w) (hS : S1 + 984 ≤ c.S) (h1 : S2 + 1500 ≤ S1)
    (h2 : Keccak.linearStack ≤ S2) (h3 : 680 ≤ S2) (E : Entered c ext sv s e) {vt : BitVec 64}
    (hrun : (c.env ext sv).Claims c.rt S1 1 c.sc.tbs vt c.cell Stp) (L : LoneLib c.rt (c.sc.tbs 0)) :
    Eventually (step1 Host.exe) (fun st ↦ Stp st ∨ st.pc = retOf e ∧ ∃ σ2 l2, Ran c σ1 σ2 l2 (S1 + 8) ext s st.data)
      ⟨e, (forEachJob fromCommittedTrampoline (c.env ext sv).data vt c.w).entry⟩ := by
  have h224 : 224 ≤ c.S := by omega
  obtain ⟨f1, f2, f3⟩ := hc.fr_nat h224
  have hlow := hc.2.2.1.1.1
  have R := h.room hc hS E
  have he := h.env_ok hc h224 hw h1 h2 h3
  have hinv := h.env_inv hc h224 hw E.kept E.same
  have jb := fun {q} (hq : (c.env ext sv).J q) ↦ h.job_byte hc h224 hw hq
  have h0 : 0 < c.T := by
    obtain ⟨_, _, -, -, -, -, h0⟩ := hc.poolReady.1.1
    exact h0
  have extJ : ∀ {q}, InRange ext (2560000 * c.w) q → (c.env ext sv).J q := fun hq ↦
    .inl ⟨_, List.mem_singleton_self _, by
      show InRange ext (8 * (25 * (12800 * c.w))) _
      rwa [show 8 * (25 * (12800 * c.w)) = 2560000 * c.w by omega]⟩
  have wExt : ∀ {cl q}, blocksW (bufsRanges (c.env ext sv).bufs) cl q → InRange ext (2560000 * c.w) q := fun {cl q} ⟨g, _, hg⟩ ↦ by
    obtain ⟨b, hb, hx⟩ := inRanges_bufs.mp hg
    have hnw := he.bufsOk.noWrap b hb
    simp only [FcEnv.bufs, List.mem_singleton] at hb
    subst hb
    have hx := Buf.inRange_of hnw hx
    have hx : InRange ext (8 * (25 * (12800 * c.w))) q := hx
    rwa [show 8 * (25 * (12800 * c.w)) = 2560000 * c.w by omega] at hx
  have rdJ : ∀ {q}, (c.env ext sv).Rd q → (c.env ext sv).J q := fun hq ↦ .inr hq
  have cellNo : ∀ {q}, (c.env ext sv).J q → ¬ InRange c.cell 8 q := fun hq hx ↦ (jb hq).2.1 (.inl (.inr (.inr (.inr (.inl hx)))))
  have hB := he.blocksOk hinv (cell := c.cell) fun i hi ↦
    ⟨fun hx ↦ cellNo (.inl ⟨_, List.mem_singleton_self _, hx⟩) (Tramp.Run.inRange_add hi), fun hx ↦ cellNo (rdJ hx) (Tramp.Run.inRange_add hi)⟩
  have stkE : ∀ {q}, scratchRet e S1 q → scratchRet c.m c.S q ∧ q.toNat < c.fr.toNat + 8 := fun {q} hq ↦ by
    have e1 : (c.fr - BitVec.ofNat 64 S1).toNat = c.fr.toNat - S1 := by
      rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
    unfold scratchRet at hq
    rw [E.rsp, Sym.inRange_iff (by rw [e1]; omega), e1] at hq
    exact ⟨(Fn.stk_iff hc.2.2.1.1 h224).2.2.1.2 (by omega), by omega⟩
  have jStk : ∀ {q}, (c.env ext sv).J q → ¬ scratchRet e S1 q := fun hq hs ↦ by
    have hs := stkE hs
    exact (jb hq).1.elim (fun h ↦ h hs.1) fun h ↦ by omega
  have eoff : ∀ {q}, (c.env ext sv).J q → e.dmem.get? q = s.dmem.get? q := fun {q} hq ↦ E.same q fun hx ↦ by
    rw [Sym.inRange_iff (by omega)] at hx
    refine (jb hq).1.elim (fun h ↦ h ((Fn.stk_iff hc.2.2.1.1 h224).2.2.1.2 (by omega))) fun h ↦ by omega
  have hbytes := R.bytes (stop := Stp) (job := forEachJob fromCommittedTrampoline (c.env ext sv).data vt c.w) (J :=
      (c.env ext sv).J)
    (R := fun _ ↦ (c.env ext sv).Rd) (W := blocksW (bufsRanges (c.env ext sv).bufs))
    (fun q hq ↦ by
      obtain ⟨j1, j2, j3, j4⟩ := jb hq
      refine ⟨?_, cellNo hq, ⟨j3.1, j3.2.1, fun i hi ↦ j3.2.2 i (by omega)⟩, E.kept q j4⟩
      by_cases hs : LoneStk S1 e q
      · have := hc.lone_stk hS E.rsp hs
        exact .inr (by rw [E.rsp]; exact j1.elim (fun h ↦ absurd this.1 h) fun h ↦ by omega)
      · exact .inl hs)
    (fun _ q _ hq ↦ .inl (rdJ hq))
    (fun cl q _ hq ↦ by
      have hx := wExt hq
      have hr := (h.block hc (Fn.ext_mem (sv := sv) hw) hx).2.2
      refine ⟨extJ hx, fun hs ↦ hc.stk_disp (hc.lone_stk hS E.rsp hs).1 (rtMem_disp hr), fun hy ↦ (jb (extJ hx)).2.1 (.inl (.inr ?_))⟩
      rcases hy with (hy | hy | hy) | hy
      · exact .inl hy
      · exact .inr (.inl hy)
      · exact .inr (.inr (.inl hy))
      · exact .inr (.inr (.inr hy)))
  have hcellE : WordAt e.dmem c.cell 8 0 := by
    refine h.past.rt.2.2.1.1.2.2.1.of_agree fun i hi ↦ E.same _ fun hx ↦ ?_
    have hr : DispatchReads c.pool c.wp c.T c.cell c.m.dmem (c.cell + BitVec.ofNat 64 i) := .inr (.inr (.inr (.inl (Tramp.Run.inRange_add hi))))
    refine (hc.reads (.inl hr)).1 ((Fn.stk_iff hc.2.2.1.1 h224).2.2.1.2 ?_)
    rw [Sym.inRange_iff (by omega)] at hx
    omega
  have hst : StackOk e S1 := by
    refine ⟨by rw [E.rsp]; omega, by rw [E.rsp]; omega, fun i hi ↦ ?_⟩
    have hs : scratchRet e S1 (rspOf e - BitVec.ofNat 64 S1 + BitVec.ofNat 64 i) := Tramp.Run.inRange_add hi
    refine (R.stk _ ?_).2
    have := stkE hs
    unfold scratchRet at hs
    rw [E.rsp] at hs ⊢
    have e1 : (c.fr - BitVec.ofNat 64 S1).toNat = c.fr.toNat - S1 := by
      rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
    rw [Sym.inRange_iff (by rw [e1]; omega), e1] at hs
    unfold LoneStk
    rw [E.rsp]
    omega
  have tlsE : TlsScratch σ1 c.T c.sc.tbs c.sc.off c.sc.lines e.dmem :=
    ProverX64V3Clmul.Mle.FillTab.TlsScratch.of_sameOutside h.past.rt.2.2.1.1.2.2.2.1 E.kept E.same fun i hi q hq hx ↦ by
      rw [Sym.inRange_iff (by omega)] at hx
      exact hc.stk_disp ((Fn.stk_iff hc.2.2.1.1 h224 (q := q)).2.2.1.2 (by omega)) (.inr (.inr (.inr (.inl ⟨i, hi, .inl hq⟩))))
  -- a byte that is no data memory is not in the return address's slot
  have holeE : ∀ {q}, (s.dmem.get? q).isNone → e.dmem.get? q = s.dmem.get? q := fun {q} hn ↦ E.same q fun hx ↦ by
    rw [Sym.inRange_iff (by omega)] at hx
    exact hc.stk_disp ((Fn.stk_iff hc.2.2.1.1 h224).2.2.1.2 (by omega)) (rtMem_disp (h.past.unm hn))
  have hw64 : c.w < 2 ^ 64 := by
    have := h.past.rt.1.2.1.2.2 _ (h.live ▸ List.mem_append_left _ (Fn.sv_mem (ext := ext) hw))
    have := this.2.1
    unfold NoWrap at this
    simp only at this
    omega
  refine (ClaimRunAlloc.lone (T := c.T) hrun L R hbytes (blocks_confined hB) (fun cl cl' _ _ ha q ⟨g, hg, hq⟩ ↦ ⟨fun ⟨g', hg', hq'⟩ ↦ ?_, hB.apart g q hq⟩)
    (fun cl d _ hag hm ↦ FcEnv.inv_of_agree hinv (fun q hq ↦ hag q (.inl hq)) hm)
    (fun q hq ↦ (congrArg Option.isNone (holeE (h.holeUnmapped hc q hq))).trans (h.holeUnmapped hc q hq)) hw ⟨E.rdi, ?_, ?_, hst, ?_, fun _ _ h ↦ h.elim, hcellE, trivial, trivial, E.df⟩
    h0 tlsE fun i hi _ q hq ↦ ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩).mono fun st F ↦ F.imp_right fun F ↦ ⟨F.pc, ?_⟩
  · simp only [List.mem_range'_1] at hg hg'
    exact hB.disjoint g g' q (by rcases ha with h | h <;> omega) hq hq'
  · rw [E.rsi]; rfl
  · rw [E.rdx, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hw64]; rfl
  · have hal : (rspOf c.m).toNat % 16 = 8 := hc.2.1
    rw [E.rsp]; omega
  · exact (h.block hc (Fn.ext_mem (sv := sv) hw) (wExt hx)).1.2.2 i hi (.inl hq)
  · exact hc.stk_disp (stkE hx).1 (.inr (.inr (.inr (.inl ⟨i, hi, .inl hq⟩))))
  -- the return
  obtain ⟨bs, σ2, l2, ⟨rfl, hval⟩, ⟨g1, g2, g3, g4, g5, g6, g7⟩, hnew, hhole, hkept⟩ := F.run
  have hown : ∀ {q}, (e.dmem.get? q).isNone → (s.dmem.get? q).isNone := fun {q} hq ↦ by
    cases hd : s.dmem.get? q with
    | none => rfl
    | some v => exact absurd (E.kept q (by rw [hd]; rfl)) (fun hx ↦ some_none hx hq)
  have rt : ∀ {q}, RtMem σ1 c.T c.sc.lines e.dmem q → RtMem σ1 c.T c.sc.lines s.dmem q := fun hq ↦ hq.imp_right fun hq ↦ hq.imp_left hown
  have hsame : SameOutside s.dmem st.data.dmem (fun q ↦ InRange ext (2560000 * c.w) q ∨ scratchRet e S1 q ∨
      InRange (scratchCell (c.sc.tbs 0) c.sc.off) scratchCellBytes q ∨ RtMem σ1 c.T c.sc.lines s.dmem q) := fun q hq ↦ by
    refine (F.same q fun hx ↦ hq ?_).trans (E.same q fun hx ↦ hq (.inr (.inl ?_)))
    · rcases hx with hx | hx | hx | hx
      · exact .inl (wExt hx)
      · exact .inr (.inl hx)
      · exact .inr (.inr (.inl hx))
      · exact .inr (.inr (.inr (rt (hx.imp_right fun hx ↦ hx.imp_right fun ⟨i, hi, hx⟩ ↦ ⟨i, Nat.lt_of_lt_of_le hi h0, hx⟩))))
    · unfold scratchRet
      rw [E.rsp]
      have e1 : (c.fr - BitVec.ofNat 64 S1).toNat = c.fr.toNat - S1 := by
        rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
      rw [Sym.inRange_iff (by omega)] at hx
      rw [Sym.inRange_iff (by rw [e1]; omega), e1]; omega
  have e8 : (c.fr + 8#64).toNat = c.fr.toNat + 8 := f3 (o := 8) (by decide)
  refine ⟨σ2, l2, h.dispatchRt hc E.kept ⟨g1, g2, g3, g4, g5, g6, g7⟩ (fun q hq ↦ hsame q fun hx ↦ ?_)
    (fun q hq ↦ hsame q fun hx ↦ ?_), hnew,
    fun q hq hm ↦ hkept q (fun hx ↦ hq (rt hx)) (E.kept q hm), fun q hq hn ↦ hhole q hq ?_, hsame.mono fun q hq ↦ ?_, fun q _ hq ↦ ?_,
    by rw [F.rsp, E.rsp, h.rsp], (F.regs .r15 rfl).trans E.r15, F.df⟩
  · -- the pool's bytes
    have hp := h.past.pool hq
    rcases hx with hx | hx | hx | hx
    · exact hc.rt_pool (h.block hc (Fn.ext_mem (sv := sv) hw) hx).2.2 hp
    · exact (hc.reads hp).1 (stkE hx).1
    · exact (hc.reads hp).2.2.2.1 ⟨_, List.mem_flatMap.mpr ⟨0, List.mem_range.mpr h0, List.mem_cons_self⟩, hx⟩
    · exact hc.rt_pool (h.past.rtMem hx) hp
  · -- a worker's `WORKER_ID`: a worker's byte (`WorkerMem`)
    obtain ⟨i, -, hi, hi'⟩ := hq
    have hp : DispatchReads c.pool c.wp c.T c.cell c.m.dmem q ∨ WorkerMem c.σ c.wp c.T c.sc.tbs c.m.dmem q :=
      .inr (.inl ⟨i, hi, .inr hi'⟩)
    rcases hx with hx | hx | hx | hx
    · exact hc.rt_pool (h.block hc (Fn.ext_mem (sv := sv) hw) hx).2.2 hp
    · exact (hc.reads hp).1 (stkE hx).1
    · exact (hc.reads hp).2.2.2.1 ⟨_, List.mem_flatMap.mpr ⟨0, List.mem_range.mpr h0, List.mem_cons_self⟩, hx⟩
    · exact hc.rt_pool (h.past.rtMem hx) hp
  · exact (congrArg Option.isNone (holeE hn)).trans hn
  · rcases hq with hq | hq | hq | hq
    · exact .inr (.inl ⟨hw, hq⟩)
    · refine .inl (.inl ?_)
      have e1 : (c.fr - BitVec.ofNat 64 S1).toNat = c.fr.toNat - S1 := by
        rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
      have e2 : (c.fr + 8#64 - BitVec.ofNat 64 (S1 + 8)).toNat = c.fr.toNat - S1 := by
        rw [BitVec.toNat_sub, BitVec.toNat_ofNat, e8]; omega
      unfold scratchRet at hq
      rw [E.rsp, Sym.inRange_iff (by rw [e1]; omega), e1] at hq
      unfold scratch
      rw [h.rsp, Sym.inRange_iff (by rw [e2]; omega), e2]
      omega
    · exact .inl (.inr (.inr (.inr (.inr (.inl ⟨0, h0, .inl hq⟩)))))
    · refine .inl ?_
      rcases hq with hq | hq | ⟨i, hi, hq⟩
      · exact .inr (.inl hq)
      · exact .inr (.inr (.inl hq))
      · exact .inr (.inr (.inr (.inr (.inl ⟨i, hi, .inr hq⟩))))
  · -- the extent's values
    have hcov := (bufs_cover (p := q) he.bufsOk (n := c.w) fun b hb ↦ by
      simp only [FcEnv.bufs, List.mem_singleton] at hb; subst hb; exact le_rfl).mpr ⟨_, List.mem_singleton_self _, by
        show InRange ext (8 * (25 * (12800 * c.w))) q
        rwa [show 8 * (25 * (12800 * c.w)) = 2560000 * c.w by omega]⟩
    have hW : blocksW (bufsRanges (c.env ext sv).bufs) ⟨0, c.w, 0⟩ q := by
      unfold blocksW
      rw [Nat.sub_zero, ← List.range_eq_range']
      exact hcov
    refine (hval q hW).trans ?_
    unfold FcEnv.eff
    rw [get?_blocksEff hB.ok]
    refine (ite_eq_left hW).trans ?_
    refine congrArg (fun f ↦ some (fromCommittedVal (2 ^ c.sh.nLog) c.w ext f q)) (decodeCommitted_congr _ hc.col_le _ _ fun p hp ↦ ?_)
    refine eoff (.inr (.inr ⟨(NativeRustcX64.reg c.m .r8, 200 * 2 ^ c.sh.nLog), List.mem_append_left _ (List.mem_singleton_self _), ?_⟩))
    rwa [show 200 * 2 ^ c.sh.nLog = 8 * (25 * 2 ^ c.sh.nLog) by omega]

#guard_axioms AtTasks.lone_run

end

end ProverAsm.Witness.X64.FromCommitted
