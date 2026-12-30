module

public import ProverX64V3Clmul.Ntt.BuiltRows.Kit
import ProverAsm.Heavy

/-!
# `built_rows`' two closures: the borrow

- `alive_run`: from `register`'s return to the borrow. The state byte is set to 0.
- `take_run`: from the borrow to the source with lines enough, to the resize, or to the call of `do_reserve_and_handle`.
-/

namespace ProverX64V3Clmul.Ntt.BuiltRows

open NativeRustcX64 NativeRustcX64.Sym
open ProverAsm.Runtime hiding Buf
open ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Commit
open ProverX64V3Clmul.Runtime ProverX64V3Clmul.Runtime.SegQuiet ProverX64V3Clmul.Runtime.SegAlloc
open ProverX64V3Clmul.Ntt.Transpose (ScratchF)
open ProverX64V3Clmul.Ntt.GatheredRun (regsOk toRun reserveSym keep_byte scratchF_congr lines_words reserve_at Bare
  lineTok_pos lineTok_zero live_apart wf3 apart_of)
open ProverX64V3Clmul.Ntt.Deep

set_option Elab.async false

@[expose] public section

/-- **At the call of `do_reserve_and_handle`**: `line` has fewer lines than the task needs. -/
structure AtReserve [Host] (k : Nat) (x : BrArgs) (m0 : MachineData) (i : Nat) (cell : BitVec 64)
    (line : BitVec 64 × Nat) (len : Nat) (st : MachineState) : Prop where
  pc : st.pc = Kraken.label! reserveSym
  ret : retOf st.data = Host.addrOf (k + x.v.n 268 247)
  rsp : rspOf st.data = fr m0 0
  df : st.data.df = false
  frame : Frame (bodyW x m0 i cell) m0 st.data.dmem
  scr : ScratchF st.data.dmem cell line (2 ^ 64 - 1) len
  short : 8 * len < x.words
  few : line.2 < x.need
  rdi : reg st.data .rdi = cell + 8#64
  rsi : reg st.data .rsi = BitVec.ofNat 64 len
  rdx : reg st.data .rdx = BitVec.ofNat 64 (x.need - len)
  rcx : reg st.data .rcx = 64#64
  r8 : reg st.data .r8 = 64#64
  rbx : reg st.data .rbx = BitVec.ofNat 64 (x.need - len)
  rbp : reg st.data .rbp = BitVec.ofNat 64 x.need
  r13 : reg st.data .r13 = BitVec.ofNat 64 len
  task : Task x i (reg st.data)

end

public section

section
variable [Host] {D : Disp} {x : BrArgs} {k ka kf kr N0 : Nat} {c : Claim} {m0 : MachineData} {γ : Ghost}
  {d : DataMem} {st s : MachineState} {i e : Nat} {line : BitVec 64 × Nat} {len : Nat} {sv : Reg64 → BitVec 64}
  {nc q : BitVec 64}

omit [Host] in
/-- A task's registers at a leaf of a walk that keeps them. -/
theorem Task.leaf [Kraken.Labels] {env : Env} {S : SState} {m m1 : MachineData} (h : Task x i (reg m))
    (hm : Match env S m1) (he : ∀ r, env.regs r = reg m r) {rs : List (Reg64 × Sym)} (hr : regsOk rs S = true)
    (hs : ∀ w ∈ keepRs, w ∈ rs) : Task x i (reg m1) := by
  have g : ∀ r, (r, Sym.reg r) ∈ keepRs → reg m1 r = reg m r := fun r hin =>
    (regs_get hm hr (hs _ hin)).trans (he r)
  exact ⟨(g .r12 (by simp [keepRs])).trans h.r12, (g .r14 (by simp [keepRs])).trans h.r14⟩

omit [Host] in
theorem Shape.words_le (h : x.Shape) : x.words ≤ 2 ^ 61 :=
  Nat.le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _))) h.fits

omit [Host] in
theorem Shape.words_pos (h : x.Shape) : 0 < x.words := Nat.mul_pos h.pos (Nat.two_pow_pos _)

/-- **From `register`'s return to the borrow**: the state byte is set to 0. -/
theorem alive_run (C : Cx D x k ka kf kr N0 c m0 γ st.data.dmem) (hpc : st.pc = Host.addrOf (k + x.v.n 257 236))
    (hrsp : rspOf st.data = fr m0 8) (h15 : reg st.data .r15 = cellOf D c)
    (hline : ScratchAt st.data.dmem (cellOf D c) line) :
    Eventually (step1Acc (Rd0 D x c m0 γ) (Wr0 D c m0 γ) Host.exe) (fun s => s.pc = Host.addrOf (k + x.v.n 90 89) ∧
      rspOf s.data = fr m0 8 ∧ reg s.data .r15 = cellOf D c ∧ s.data.df = st.data.df ∧
      (∀ r ∈ [Reg64.rbx, .r12, .r14, .rbp], reg s.data r = reg st.data r) ∧ Kept st.data.dmem s.data.dmem ∧
      SameOutside st.data.dmem s.data.dmem (InRange (cellOf D c) scratchCellBytes) ∧
      ScratchAt s.data.dmem (cellOf D c) line) st := by
  have hwf := C.wf2 0
  have hb1 : (wenv st.data [(fr m0 0, 168), (cellOf D c, scratchCellBytes)] [] (fun _ => 0) 0).regions[1]? =
      some (cellOf D c, scratchCellBytes) := rfl
  have hm : Match (wenv st.data [(fr m0 0, 168), (cellOf D c, scratchCellBytes)] [] (fun _ => 0) 0) sA st.data :=
    match_ofMachine_ro ⟨rfl, rfl, trivial⟩ ⟨hrsp.trans (fr_add m0 0 8).symm, h15.trans (ofInt_zero _), trivial⟩ trivial
      trivial trivial
  have lb : (wenv st.data [(fr m0 0, 168), (cellOf D c, scratchCellBytes)] [] (fun _ => 0) 0).load 1 0 8 =
      BitVec.ofNat 64 0 := ProverX64V3Clmul.Trace.eval_load (by
    show WordAt st.data.dmem (cellOf D c + BitVec.ofNat 64 0) 8 0
    rw [BitVec.add_zero]
    exact hline.1)
  obtain ⟨S0, hw, g1, g2, g3, g4⟩ := wA_ok x.v
  refine go C.at_.code hw hwf ⟨trivial, trivial, trivial⟩ (fun p hp q hq => rd_wr (C.rd2 p hp q hq))
    (fun r p hp _ q hq => C.rd2 p (List.mem_of_getElem? hp) q hq) hpc hm ⟨?_, ?_, trivial⟩
  · rintro s ⟨hm', -, hpc'⟩
    have hk : Kept st.data.dmem s.data.dmem := hm'.kept_ro hwf
    have hs : SameOutside st.data.dmem s.data.dmem (InRange (cellOf D c) scratchCellBytes) := fun q hq => by
      refine ProverX64V3Clmul.Trace.get?_of_unwritten hm' hwf g2 fun r hr b sz hb hin => hq ?_
      obtain rfl := List.mem_singleton.mp hr
      rw [hb1] at hb
      cases hb
      exact hin
    refine .done _ ⟨hpc', (regs_get hm' g1 List.mem_cons_self).trans (fr_add m0 0 8), (regs_get hm' g1 (r := .r15)
      (v := .ptr 1 0) (by simp)).trans (ofInt_zero _).symm, hm'.df, fun r hr => ?_, hk, hs,
      ProverX64V3Clmul.Ntt.Transpose.ScratchAt.setAlive hline hk (fun q hq => ?_) ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl
      · exact regs_get hm' g1 (r := .rbx) (v := .reg .rbx) (by simp)
      · exact regs_get hm' g1 (r := .r12) (v := .reg .r12) (by simp)
      · exact regs_get hm' g1 (r := .r14) (v := .reg .r14) (by simp)
      · exact regs_get hm' g1 (r := .rbp) (v := .reg .rbp) (by simp)
    · by_cases hin : InRange (cellOf D c) scratchCellBytes q
      · rw [← BarFix.at_off (cellOf D c) q]
        refine keep_byte hm' hb1 g3 hin ?_
        simp only [List.mem_cons, List.not_mem_nil, or_false]
        rintro ab rfl
        simp only
        intro h
        refine hq ?_
        show q = cellOf D c + 32#64
        rw [← BarFix.at_off (cellOf D c) q, show (q - cellOf D c).toNat = 32 by omega]
      · exact hs q hin
    · have e := hm'.mem 1 _ scratchCellBytes hb1 32 (by decide)
      unfold memByte at e
      rw [show findWrite 1 32 S0.mem = some (.lit 0, 0) from
        ProverX64V3Clmul.Runtime.wroteAt_get g4 0 (by decide)] at e
      refine e.trans ?_
      show some (Sym.byteOf (BitVec.ofNat 64 0) 0) = some 0
      decide
  · -- the cell in use: its borrow flag is not 0
    rintro s ⟨-, ⟨hc1, -⟩, -⟩
    exfalso
    simp only [SBool.eval, Sym.eval] at hc1
    rw [lb] at hc1
    exact absurd hc1 (by decide)

/-- **From the borrow** to the lines ready, or to the call of `do_reserve_and_handle`. -/
theorem take_run (C : Cx D x k ka kf kr N0 c m0 γ st.data.dmem) (hpc : st.pc = Host.addrOf (k + x.v.n 90 89))
    (hrsp : rspOf st.data = fr m0 8) (h15 : reg st.data .r15 = cellOf D c) (hdf : st.data.df = false)
    (hbx : reg st.data .rbx = BitVec.ofNat 64 i) (hT : Task x i (reg st.data))
    (hF : Frame (capW x m0 i (cellOf D c)) m0 st.data.dmem)
    (hblk : x.v.n (Frame [blkW x i] m0 st.data.dmem) (reg st.data .rbp = BitVec.ofNat 64 (x.part i).blk))
    (hline : ScratchAt st.data.dmem (cellOf D c) line) :
    Eventually (step1Acc (Rd0 D x c m0 γ) (Wr0 D c m0 γ) Host.exe) (fun s => Kept st.data.dmem s.data.dmem ∧
      SameOutside st.data.dmem s.data.dmem
        (fun q => InRange (fr m0 0) 168 q ∨ InRange (cellOf D c) scratchCellBytes q) ∧
      ∃ len, Ready k x m0 i (cellOf D c) line len s ∨ AtReserve k x m0 i (cellOf D c) line len s) st := by
  obtain ⟨len, hS⟩ := ScratchF.of_scratchAt hline
  obtain ⟨E, hE⟩ : ∃ E, E = wenv st.data [(fr m0 0, 168), (cellOf D c, scratchCellBytes)] [] (fun _ => 0)
    (Host.addrOf (k + x.v.n 268 247)).toBitVec := ⟨_, rfl⟩
  have hwf : E.WFRo := hE ▸ C.wf2 _
  have hb0 : E.regions[0]? = some (fr m0 0, 168) := by rw [hE]; rfl
  have hb1 : E.regions[1]? = some (cellOf D c, scratchCellBytes) := by rw [hE]; rfl
  have hE0 : E.mem0 = st.data.dmem := by rw [hE]; rfl
  have hn : x.words < 2 ^ 64 := Nat.lt_of_le_of_lt (Shape.words_le C.at_.shape) (by decide)
  have fl : ∀ {o : Nat} {v : BitVec 64}, (o, v) ∈ capW x m0 i (cellOf D c) → E.load 0 o 8 = v := fun h => by
    rw [hE]
    exact hF.load rfl h
  have hn' : E.load 0 24 8 = BitVec.ofNat 64 x.words := fl (by simp [capW])
  have hl : E.load 1 24 8 = BitVec.ofNat 64 len := by
    rw [hE]
    exact ProverX64V3Clmul.Trace.eval_load hS.2.2.2.1.1
  have hc : E.load 1 8 8 = BitVec.ofNat 64 line.2 := by
    rw [hE]
    exact ProverX64V3Clmul.Trace.eval_load hS.2.1
  have hle : len ≤ line.2 := hS.2.2.2.1.2
  have hnw : line.1.toNat + 64 * line.2 ≤ 2 ^ 64 := hS.2.2.2.2.2.2.1
  have hcap : line.2 < 2 ^ 64 := by omega
  have hlen : 8 * len < 2 ^ 64 := by omega
  have hm : Match E sB st.data := by
    rw [hE]
    refine match_ofMachine_ro ⟨rfl, rfl, trivial⟩ ⟨hrsp.trans (fr_add m0 0 8).symm, h15.trans (ofInt_zero _), trivial⟩
      trivial trivial ⟨?_, ?_, trivial⟩
    · exact (hF.load rfl (o := 16) (v := cellOf D c) (by simp [capW, headW])).trans (ofInt_zero _)
    · exact hF.load rfl (o := 32) (v := cellOf D c + 8#64) (by simp [capW, headW])
  have hcf := cEnoughV_eval hn' hn hl hlen
  -- the slots that the code writes, and their values
  have hslot : ∀ w ∈ takeWs x.v, ∃ u : Nat × BitVec 64, u ∈ [(x.v.n 80 40, BitVec.ofNat 64 i), blkW x i] ∧
      w.1 = u.1 ∧ w.2.eval E = u.2 := by
    intro w hw
    have e1 : (Sym.reg .rbx).eval E = BitVec.ofNat 64 i := by rw [hE]; exact hbx
    have e2 : (Sym.reg .rbp).eval E = reg st.data .rbp := by rw [hE]; rfl
    generalize hv : x.v = v at hw hblk
    cases v
    · simp only [takeWs, Arm.n, List.mem_cons, List.not_mem_nil, or_false] at hw
      subst hw
      exact ⟨_, List.mem_cons_self, rfl, e1⟩
    · simp only [takeWs, Arm.n, List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl
      · exact ⟨_, List.mem_cons_self, rfl, e1⟩
      · refine ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, ?_, e2.trans hblk⟩
        rw [blkW, hv]
        rfl
  -- what a leaf leaves in memory
  have mem : ∀ {S : SState} {s : MachineState}, Match E S s.data → takenOk (takeWs x.v) S = true →
      Kept st.data.dmem s.data.dmem ∧ SameOutside st.data.dmem s.data.dmem (fun q => InRange (fr m0 0) 168 q ∨
        InRange (cellOf D c) scratchCellBytes q) ∧ Frame (bodyW x m0 i (cellOf D c)) m0 s.data.dmem ∧
        ScratchF s.data.dmem (cellOf D c) line (2 ^ 64 - 1) len := by
    intro S s hm' ok
    simp only [takenOk, Bool.and_eq_true] at ok
    obtain ⟨⟨⟨⟨o1, o2⟩, o3⟩, o4⟩, o5⟩ := ok
    have hk : Kept st.data.dmem s.data.dmem := by
      have h := hm'.kept_ro hwf
      rwa [hE0] at h
    have two : ∀ u ∈ [(x.v.n 80 40, BitVec.ofNat 64 i), blkW x i], 40 ≤ u.1 ∧ u.1 + 8 ≤ 160 := fun u hu => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
      rcases hu with rfl | rfl <;> simp only [blkW] <;> generalize x.v = v <;> cases v <;> simp [Arm.n]
    have wrote : ∀ w ∈ takeWs x.v, WordAt s.data.dmem (fr m0 w.1) 8 (w.2.eval E).toNat := fun w hw => by
      obtain ⟨u, hu, e, -⟩ := hslot w hw
      have h := ProverX64V3Clmul.Trace.wordAt_of_bytesAt
        (hm'.bytesAt_write hb0 (by have := two u hu; omega)
          (ProverX64V3Clmul.Runtime.wroteAt_get (List.all_eq_true.mp o1 w hw)))
      rwa [fr_add, Nat.zero_add] at h
    have keep : ∀ o, 8 ≤ o → o < 168 → (∀ w ∈ takeWs x.v, ¬ (w.1 ≤ o ∧ o < w.1 + 8)) →
        s.data.dmem.get? (fr m0 o) = st.data.dmem.get? (fr m0 o) := fun o h1 h2 h3 => by
      have h := keep_byte hm' hb0 o3 h2 fun ab hab => by
        rcases List.mem_cons.mp hab with rfl | hab
        · simp only
          omega
        obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hab
        exact h3 w hw
      rwa [fr_add, Nat.zero_add, hE0] at h
    -- a word that the code does not write
    have old : ∀ w : Nat × BitVec 64, 8 ≤ w.1 → w.1 + 8 ≤ 160 → WordAt st.data.dmem (fr m0 w.1) 8 w.2.toNat →
        (∀ u ∈ takeWs x.v, u.1 + 8 ≤ w.1 ∨ w.1 + 8 ≤ u.1) → WordAt s.data.dmem (fr m0 w.1) 8 w.2.toNat :=
      fun w h1 h2 h3 h4 => h3.of_agree fun j hj => by
        rw [fr_add]
        exact keep _ (by omega) (by omega) fun u hu => by have := h4 u hu; omega
    refine ⟨hk, fun q hq => ?_, ⟨fun w hw => ?_, fun j hj => ?_⟩, ?_⟩
    · have h := ProverX64V3Clmul.Trace.get?_of_unwritten (q := q) hm' hwf o2 fun r hr b sz hb hin => hq ?_
      · rwa [hE0] at h
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl
        · rw [hb0] at hb
          cases hb
          exact .inl hin
        · rw [hb1] at hb
          cases hb
          exact .inr hin
    · have hat := bodyW_at hw
      rcases List.mem_cons.mp hw with rfl | hw
      · have hin : (x.v.n 80 40, Sym.reg .rbx) ∈ takeWs x.v := by cases x.v <;> simp [takeWs, Arm.n]
        have h := wrote _ hin
        rwa [show (Sym.reg .rbx).eval E = BitVec.ofNat 64 i by rw [hE]; exact hbx] at h
      rcases List.mem_cons.mp hw with rfl | hw
      · generalize hv : x.v = v at hblk
        cases v
        · refine old _ hat.1 hat.2 (Frame.words (ws := [blkW x i]) hblk _ List.mem_cons_self) fun u hu => ?_
          rw [hv] at hu
          simp only [takeWs, Arm.n, List.mem_cons, List.not_mem_nil, or_false] at hu
          subst hu
          simp [blkW, hv, Arm.n]
        · have h := wrote (80, .reg .rbp) (by rw [hv]; simp [takeWs, Arm.n])
          have e : ((80, Sym.reg .rbp) : Nat × Sym).2.eval E = BitVec.ofNat 64 (x.part i).blk := by
            rw [hE]
            exact hblk
          rw [e] at h
          rw [blkW, hv]
          exact h
      · refine old w hat.1 hat.2 (hF.words w hw) fun u hu => ?_
        simp only [capW, headW, proW, List.mem_cons, List.not_mem_nil, or_false] at hw
        clear hat hF hslot wrote keep o1 o3 hblk
        generalize x.v = v at hw hu
        cases v <;> simp only [takeWs, Arm.n, List.mem_cons, List.not_mem_nil, or_false] at hw hu
        · subst hu
          rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
            simp
        · rcases hu with rfl | rfl <;>
            rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
              simp
    · have h := keep (160 + j) (by omega) (by omega) fun w hw => by
        obtain ⟨u, hu, e, -⟩ := hslot w hw
        have := two u hu
        omega
      rw [← fr_add, fr_top] at h
      exact h.trans (hF.ret j hj)
    · refine hS.setFlag hk (R := fun q => s.data.dmem.get? q ≠ st.data.dmem.get? q)
        (fun q hq => Classical.not_not.mp hq) (fun j h8 hj hne => hne ?_)
        (ProverX64V3Clmul.Ntt.Transpose.wordAt_m1 (hm'.bytesAt_write hb1 (o := 0) (by decide)
          (ProverX64V3Clmul.Runtime.wroteAt_get o5)))
      have h := keep_byte hm' hb1 o4 hj (by
        simp only [List.mem_cons, List.not_mem_nil, or_false]
        rintro ab rfl
        simp only
        omega)
      rwa [hE0] at h
  have task : ∀ {S : SState} {s : MachineState} {rs : List (Reg64 × Sym)}, Match E S s.data →
      regsOk rs S = true → (∀ w ∈ keepRs, w ∈ rs) → Task x i (reg s.data) := fun {S s rs} hm' hr hsub => by
    refine hT.leaf hm' (fun r => ?_) hr hsub
    rw [hE]
    rfl
  have rsp8 : ∀ {S : SState} {s : MachineState} {rs : List (Reg64 × Sym)}, Match E S s.data →
      regsOk ((.rsp, .ptr 0 8) :: rs) S = true → rspOf s.data = fr m0 8 := fun hm' hr => by
    refine (regs_get hm' hr List.mem_cons_self).trans ?_
    rw [hE]
    exact fr_add m0 0 8
  obtain ⟨S0, S1, S2, S3, hw, ⟨f1, f2⟩, ⟨r1, r2⟩, p1, p2⟩ := wB_ok x.v
  subst hE
  refine go C.at_.code hw hwf ⟨trivial, trivial, rfl, trivial, trivial⟩ (fun p hp q hq => rd_wr (C.rd2 p hp q hq))
    (fun r p hp _ q hq => C.rd2 p (List.mem_of_getElem? hp) q hq) hpc hm ⟨?_, ?_, ?_, ?_, trivial⟩
  · -- the source
    rintro s ⟨hm', ⟨h1, -⟩, hpc'⟩
    obtain ⟨a1, a2, a3, a4⟩ := mem hm' f1
    rw [hcf] at h1
    exact .done _ ⟨a1, a2, len, .inl ⟨rsp8 hm' f2, hm'.df.trans hdf, a3, a4,
      task hm' f2 fun w hw => by simp only [List.mem_cons]; exact .inr (.inr (.inr (.inr hw))),
      .inl ⟨hpc', of_decide_eq_true h1, (regs_get hm' f2 (r := x.v.wr) (v := needV) (by simp)).trans hn',
        (regs_get hm' f2 (r := .rbp) (v := len8V) (by simp)).trans (len8V_eval hl),
        (regs_get hm' f2 (r := .r15) (v := .ptr 1 0) (by simp)).trans (ofInt_zero _).symm⟩⟩⟩
  · -- no line to add
    rintro s ⟨-, ⟨h1, h2, -⟩, -⟩
    exfalso
    rw [hcf] at h2
    have h2 := of_decide_eq_false h2
    rw [cNoneV_eval hn' hn hl (by omega)] at h1
    exact Bool.false_ne_true h1
  · -- the call
    rintro s ⟨hm', ⟨h1, -, h2, -⟩, hpc'⟩
    obtain ⟨a1, a2, a3, a4⟩ := mem hm' r1
    rw [hcf] at h2
    have h2 := of_decide_eq_false h2
    rw [cRoomV_eval hn' hn hl hc hcap hle (by omega)] at h1
    have h1 := of_decide_eq_true h1
    have hadd := addV_eval hn' hn hl (by omega)
    exact .done _ ⟨a1, a2, len, .inr ⟨hpc'.1, hpc'.2,
      (regs_get hm' r2 (r := .rsp) (v := .ptr 0 0) (by simp)).trans (ofInt_zero _).symm, hm'.df.trans hdf, a3, a4,
      by omega, h1, (regs_get hm' r2 (r := .rdi) (v := .load 0 32 8) (by simp)).trans (fl (by simp [capW, headW])),
      (regs_get hm' r2 (r := .rsi) (v := lenV) (by simp)).trans hl,
      (regs_get hm' r2 (r := .rdx) (v := addV) (by simp)).trans hadd,
      regs_get hm' r2 (r := .rcx) (v := .lit 64) (by simp), regs_get hm' r2 (r := .r8) (v := .lit 64) (by simp),
      (regs_get hm' r2 (r := .rbx) (v := addV) (by simp)).trans hadd,
      (regs_get hm' r2 (r := .rbp) (v := linesV) (by simp)).trans (linesV_eval hn' hn),
      (regs_get hm' r2 (r := .r13) (v := lenV) (by simp)).trans hl,
      task hm' r2 fun w hw => by
        simp only [List.mem_cons]
        exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr hw))))))))⟩⟩
  · -- the resize
    rintro s ⟨hm', ⟨h1, -, h2, -⟩, hpc'⟩
    obtain ⟨a1, a2, a3, a4⟩ := mem hm' p1
    rw [hcf] at h2
    have h2 := of_decide_eq_false h2
    rw [cRoomV_eval hn' hn hl hc hcap hle (by omega)] at h1
    have h1 := of_decide_eq_false h1
    exact .done _ ⟨a1, a2, len, .inl ⟨rsp8 hm' p2, hm'.df.trans hdf, a3, a4, task hm' p2 fun w hw => by
        simp only [List.mem_cons]
        exact .inr (.inr (.inr (.inr (.inr hw)))),
      .inr ⟨.inr ⟨hpc', (regs_get hm' p2 (r := .r15) (v := lenV) (by simp)).trans hl⟩, by omega,
        by unfold BrArgs.need; omega,
        (regs_get hm' p2 (r := .rbx) (v := addV) (by simp)).trans (addV_eval hn' hn hl (by omega)),
        (regs_get hm' p2 (r := .rbp) (v := linesV) (by simp)).trans (linesV_eval hn' hn),
        (regs_get hm' p2 (r := .r13) (v := lenV) (by simp)).trans hl⟩⟩⟩

end

end

#guard_axioms alive_run
#guard_axioms take_run

end ProverX64V3Clmul.Ntt.BuiltRows
