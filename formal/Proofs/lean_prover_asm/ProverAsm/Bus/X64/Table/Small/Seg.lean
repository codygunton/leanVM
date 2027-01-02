module

public import ProverAsm.Bus.X64.Table.Small.SegChk
public import ProverAsm.Bus.X64.Table.Small.Heap
public import ProverAsm.Bus.X64.Table.Jobs.FoldMem
public import ProverAsm.Bus.X64.Table.Small.GrpLoop
import ProverAsm.Heavy

/-!
# `message_small` from stretch to stretch

`Pt`: the function's state, its frame words `ws` by offset and its live blocks. `PSt.toS` is the use of the check `goS`, and `Pt.to` the same for control code. `Pt.did` takes the state
along a stretch, `Pt.call` along a call of the library.
-/

namespace ProverAsm.Bus.X64.Table.Small

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.Commit (off)
open ProverAsm.Statement.Commit.X64 (InRegions)
open ProverX64V3Clmul.Whir.Slots
open ProverX64V3Clmul.KeccakGkr.RowsSums (Term den limb limbN)
open ProverAsm.Bus.X64.Table.Fold
open ProverX64V3Clmul.Bus.TableSumcheckMessageSmall (code)

@[expose] public section

/-- The frame's base, with the word that a call pushes. -/
def fB (m0 : MachineData) : BitVec 64 := rspOf m0 - 1440#64

/-- The frame's word at `o`. -/
def fw (m0 d : MachineData) (o : Nat) : BitVec 64 := word d.dmem (fB m0 + BitVec.ofNat 64 o)

/-- **The function's state**: RSP `sp` bytes above the base, and the frame's words `ws`. -/
structure Pt [Kraken.Labels] (rt : Runtime) (S : Nat) (σ0 : RtState) (m0 : MachineData) (Q : BitVec 64) (σ : RtState) (bs : List (BitVec 64 × Nat)) (sp : Nat) (ws : List (Nat × BitVec 64))
    (d : MachineData) : Prop where
  run : Run rt S σ0 m0 Q σ bs d
  rsp : rspOf d = fB m0 + BitVec.ofNat 64 sp
  wds : ∀ q ∈ ws, fw m0 d q.1 = q.2

/-- The words at the offsets `os` are apart from the ranges `L`, and above the word that a call pushes. -/
def offsOk (L : List (Nat × Nat)) (os : List Nat) : Bool := os.all fun o ↦ decide (o + 8 ≤ 1448) && L.all fun l ↦ decide (o + 8 ≤ l.1) || decide (l.2 ≤ o)

/-- An environment at the state `d`: what a symbolic value of control code is made of. -/
structure Ev [Kraken.Labels] (m0 d : MachineData) (env : Env) : Prop where
  reg : ∀ r, env.regs r = d.regs.get64 r
  ptr : ∀ o : Nat, (Sym.ptr 0 (o : Int)).eval env = fB m0 + BitVec.ofNat 64 o
  load : ∀ o, o + 8 ≤ 1448 → env.load 0 o 8 = fw m0 d o

end

public section

section
variable [Host] {x : Cx} {p : Ph} {bs : List (BitVec 64 × Nat)} {k i : Nat} {b : Nat → BitVec 64} {tab tab' : Tab} {st : MachineState}

/-- **A stretch by its check.** -/
theorem _root_.ProverX64V3Clmul.Whir.Slots.PSt.toS (hp : Placed code k) (hr : Rgs x p bs) (h : Good x) (s : PSt p bs k i st.data [] b tab st) {cs : List Nat} {stop : Stop} {r : Nat}
    {ch : List Reg64} {regs : List (Reg64 × Sym)} {mem : List (Nat × Sym)} {bad : List (SBool × Bool)} (hc : goS p cs i stop r ch regs mem bad tab tab' = true)
    (hbad : ∀ q ∈ bad, q.1.eval (p.envR bs st.data k r) ≠ q.2) {L : List (Nat × Nat)} (hl : ∀ q ∈ p.lim, q.1 = 0 → q.2 ∈ L) {W : BitVec 64 → Prop}
    (hW : ∀ q ∈ p.lim, 0 < q.1 → ∀ a n, bs[q.1]? = some (a, n) → ∀ u, a.toNat + q.2.1 ≤ u.toNat → u.toNat < a.toNat + q.2.2 → W u) {R : MachineState → Prop}
    (cont : ∀ st', Did x st'.pc ch L W st st' → stop.Ok (p.envR bs st.data k r) k st' → (∀ q ∈ regs, reg st'.data q.1 = q.2.eval (p.envR bs st.data k r)) →
      (∀ q ∈ mem, p.at bs st'.data (.mem 0 q.1) = q.2.eval (p.envR bs st.data k r)) → (∀ e ∈ tab', p.at bs st'.data e.1 = den b e.2) → (p.env bs st'.data).WFRo →
      Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  simp only [goS, Bool.and_eq_true] at hc
  obtain ⟨hst, hc⟩ := hc
  split at hc
  · rename_i lv hw
    rw [List.all_eq_true] at hc
    refine s.walkR lift1 hp in_true r hst hw (allOf_of_forall fun lf hlf ↦ ?_) (allOf_of_forall fun lf hlf st' ⟨hm, hcs, hpc⟩ ↦ ?_)
    · have := (Bool.and_eq_true _ _ ▸ hc lf hlf).1
      cases hs : lf.stop <;> rw [hs] at this <;> first | trivial | (simp only [retIs, beq_iff_eq] at this; rw [this]; rfl)
    · have := (Bool.and_eq_true _ _ ▸ hc lf hlf).2
      simp only [Bool.and_eq_true, Bool.or_eq_true, List.any_eq_true, decide_eq_true_eq, List.all_eq_true] at this
      rcases this with ⟨c, h1, c', h2, rfl⟩ | ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩
      · exact absurd (mem_of_allOf hcs h1) (hbad c h2)
      · obtain ⟨t, h6, h7⟩ := any_some h6
        rw [h1] at hpc
        exact cont st' (didR hr h s hst hm h2 h3 hl hW) hpc (fun q hq ↦ hm.regs _ _ (h4 q hq)) (fun q hq ↦ sym_eqR s.wf hm (h5 q hq))
          (sameT_den h7 (v := fun g ↦ p.at bs st'.data g) (tab_eqR s hm h6)) (wf_next s.wf hm)
  · cases hc

end

section
variable [Kraken.Labels] {rt : Runtime} {S Sr : Nat} {σ0 σ σ' : RtState} {m0 : MachineData} {Q : BitVec 64} {bs bs' : List (BitVec 64 × Nat)} {d : MachineData} {sp sp' : Nat}
  {ws ws' : List (Nat × BitVec 64)} {st st' : MachineState}

theorem Entry.fbN (E : Entry rt S σ0 m0 Q) : (fB m0).toNat = (rspOf m0).toNat - 1440 ∧ 1440 ≤ (rspOf m0).toNat ∧ (rspOf m0).toNat + 8 ≤ 2 ^ 64 := by
  have h1 := E.rspB; have h2 := E.room
  exact ⟨ProverX64V3Clmul.KeccakGkr.toNat_sub_of_le (S := 1440) (by omega), by omega, h1.2⟩

theorem Entry.fAt (E : Entry rt S σ0 m0 Q) {o : Nat} (ho : o < 1448) : (fB m0 + BitVec.ofNat 64 o).toNat = (rspOf m0).toNat - 1440 + o := by
  have := E.fbN
  rw [ProverX64V3Clmul.KeccakGkr.toNat_add_of_lt (by omega), this.1]

theorem Entry.fScr (E : Entry rt S σ0 m0 Q) {a : BitVec 64} (h1 : (rspOf m0).toNat - 1440 ≤ a.toNat) (h2 : a.toNat < (rspOf m0).toNat + 8) : scratchRet m0 S a := by
  have := E.rspB; have := E.room
  exact (ProverX64V3Clmul.KeccakGkr.scratchRet_iff E.rspB.1 E.rspB.2).2 (by omega)

/-- A block is off the function's stack. -/
theorem Run.offStack (E : Entry rt S σ0 m0 Q) (h : Run rt S σ0 m0 Q σ bs d) {a : BitVec 64} (ha : InRange Q 48 a ∨ InRegions bs a) : ¬ scratchRet m0 S a :=
  ha.elim (fun ha ↦ (E.res a ha).2) fun ha hs ↦ h.new a ha (E.stack hs)

/-- **A stretch leaves the words that it does not write.** -/
theorem fw_did (E : Entry rt S σ0 m0 Q) (h : Run rt S σ0 m0 Q σ bs st.data) {d0 : DataMem} {pc : Int64} {ch : List Reg64} {L : List (Nat × Nat)} {W : BitVec 64 → Prop}
    (D : Did (cx S σ0 m0 Q bs d0) pc ch L W st st') (hW : ∀ a, W a → InRange Q 48 a ∨ InRegions bs a) {o : Nat} (ho : o + 8 ≤ 1448) (hL : ∀ l ∈ L, o + 8 ≤ l.1 ∨ l.2 ≤ o) :
    fw m0 st'.data o = fw m0 st.data o := word_congr fun i hi ↦ D.same _ fun hn ↦ by
  have hB := E.fbN
  have e := E.fAt (o := o + i) (by omega)
  rw [BitVec.ofNat_add, ← BitVec.add_assoc] at e
  rcases hn with hn | ⟨l, hl, h1, h2⟩
  · exact h.offStack E (hW _ hn) (E.fScr (by omega) (by omega))
  · have h1 : (rspOf m0).toNat - 1440 + l.1 ≤ _ := h1
    have h2 : _ < (rspOf m0).toNat - 1440 + l.2 := h2
    have := hL l hl
    omega

omit [Kraken.Labels] in
theorem offsOk_at {L : List (Nat × Nat)} (h : offsOk L (ws.map (·.1)) = true) {q : Nat × BitVec 64} (hq : q ∈ ws) : q.1 + 8 ≤ 1448 ∧ ∀ l ∈ L, q.1 + 8 ≤ l.1 ∨ l.2 ≤ q.1 := by
  have := List.all_eq_true.1 h _ (List.mem_map_of_mem hq)
  simpa [List.all_eq_true] using this

/-- **The state along a stretch.** -/
theorem Pt.did (E : Entry rt S σ0 m0 Q) (P : Pt rt S σ0 m0 Q σ bs sp ws st.data) {d0 : DataMem} {pc : Int64} {ch : List Reg64} {L : List (Nat × Nat)} {W : BitVec 64 → Prop}
    (D : Did (cx S σ0 m0 Q bs d0) pc ch L W st st') (hL : ∀ q ∈ L, q.2 ≤ 1440) (hW : ∀ a, W a → InRange Q 48 a ∨ InRegions bs a) (hsp : rspOf st'.data = fB m0 + BitVec.ofNat 64 sp')
    (hk : offsOk L (ws'.map (·.1)) = true) (hs : ∀ q ∈ ws', q ∈ ws) : Pt rt S σ0 m0 Q σ bs sp' ws' st'.data where
  run := P.run.did E D hL hW
  rsp := hsp
  wds q hq := (fw_did E P.run D hW (offsOk_at hk hq).1 (offsOk_at hk hq).2).trans (P.wds q (hs q hq))

/-- More words. -/
theorem Pt.add (P : Pt rt S σ0 m0 Q σ bs sp ws d) {o : Nat} {v : BitVec 64} (h : fw m0 d o = v) : Pt rt S σ0 m0 Q σ bs sp ((o, v) :: ws) d :=
  ⟨P.run, P.rsp, fun q hq ↦ (List.mem_cons.1 hq).elim (fun e ↦ e ▸ h) (P.wds q)⟩

theorem Pt.sub (P : Pt rt S σ0 m0 Q σ bs sp ws d) (hs : ∀ q ∈ ws', q ∈ ws) : Pt rt S σ0 m0 Q σ bs sp ws' d := ⟨P.run, P.rsp, fun q hq ↦ P.wds q (hs q hq)⟩

/-- A stretch leaves the blocks' bytes that it does not write. -/
theorem blk_did (E : Entry rt S σ0 m0 Q) (h : Run rt S σ0 m0 Q σ bs st.data) {d0 : DataMem} {pc : Int64} {ch : List Reg64} {L : List (Nat × Nat)} {W : BitVec 64 → Prop}
    (D : Did (cx S σ0 m0 Q bs d0) pc ch L W st st') (hL : ∀ q ∈ L, q.2 ≤ 1448) {a : BitVec 64} (ha : InRegions bs a) (hW : ¬ W a) : st'.data.dmem.get? a = st.data.dmem.get? a :=
  D.same a fun hn ↦ hn.elim hW fun ⟨l, hl, h1, h2⟩ ↦ by
    have h1 : (rspOf m0).toNat - 1440 + l.1 ≤ _ := h1
    have h2 : _ < (rspOf m0).toNat - 1440 + l.2 := h2
    have h3 := hL l hl; have := E.fbN
    exact h.offStack E (.inr ha) (E.fScr (by omega) (by omega))

theorem callee_scr (E : Entry rt S σ0 m0 Q) (hS : Sr + 1440 ≤ S) (hsp : rspOf d = fB m0 + BitVec.ofNat 64 0) {a : BitVec 64} :
    scratch d Sr a ↔ (rspOf m0).toNat - 1440 - Sr ≤ a.toNat ∧ a.toNat < (rspOf m0).toNat - 1440 := by
  have h1 := E.fbN; have h2 := E.rspB
  have e : (rspOf d).toNat = (rspOf m0).toNat - 1440 := by rw [hsp, E.fAt (by decide), Nat.add_zero]
  rw [ProverX64V3Clmul.KeccakGkr.scratch_iff (by omega), e]

/-- **The state along a call of the library.** -/
theorem Pt.call (E : Entry rt S σ0 m0 Q) (hS : Sr + 1440 ≤ S) (P : Pt rt S σ0 m0 Q σ bs 0 ws st.data) {G : BitVec 64 → Prop} (c : Called Sr σ G st st') (r : Run rt S σ0 m0 Q σ' bs' st'.data)
    (hG : ∀ a, G a → InRange (fB m0 + 248#64) 8 a ∨ InRegions bs a) (hk : offsOk [(0, 8), (248, 256)] (ws'.map (·.1)) = true) (hs : ∀ q ∈ ws', q ∈ ws) :
    Pt rt S σ0 m0 Q σ' bs' 8 ws' st'.data where
  run := r
  rsp := c.rsp.trans (by rw [P.rsp, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero])
  wds q hq := by
    have hB := E.fbN
    obtain ⟨h1, h2⟩ := offsOk_at hk hq
    have h3 := h2 (0, 8) (by simp); have h4 := h2 (248, 256) (by simp)
    simp only at h3 h4
    refine (word_congr fun i hi ↦ ?_).trans (P.wds q (hs q hq))
    have e := E.fAt (o := q.1 + i) (by omega)
    rw [BitVec.ofNat_add, ← BitVec.add_assoc] at e
    have hsc := E.fScr (a := fB m0 + BitVec.ofNat 64 q.1 + BitVec.ofNat 64 i) (by omega) (by omega)
    refine c.bytes _ (P.run.kept _ (E.stack hsc)) (P.run.own (E.stack hsc)) (fun hn ↦ ?_) fun hn ↦ ?_
    · have := (callee_scr E hS P.rsp).1 hn
      omega
    · rcases hG _ hn with hn | hn
      · have e1 : (fB m0 + 248#64).toNat = _ := E.fAt (o := 248) (by decide)
        have := (NativeRustcX64.Sym.inRange_iff (by rw [e1]; omega)).1 hn
        omega
      · exact P.run.offStack E (.inr hn) hsc

/-- A call leaves the blocks' bytes that it is not given. -/
theorem blk_call (E : Entry rt S σ0 m0 Q) (hS : Sr + 1440 ≤ S) (P : Pt rt S σ0 m0 Q σ bs 0 ws st.data) {G : BitVec 64 → Prop} (c : Called Sr σ G st st') {a : BitVec 64} (ha : InRegions bs a)
    (hG : ¬ G a) : st'.data.dmem.get? a = st.data.dmem.get? a := by
  have h1 := P.run.inBlock ha
  refine c.bytes a h1.1 h1.2 (fun hn ↦ P.run.offStack E (.inr ha) ?_) hG
  have h2 := (callee_scr E hS P.rsp).1 hn
  have := E.rspB; have := E.fbN
  exact (ProverX64V3Clmul.KeccakGkr.scratchRet_iff E.rspB.1 E.rspB.2).2 (by omega)

omit [Kraken.Labels] in
/-- **What the code only reads**: bytes of the entry off the stack and the result. -/
theorem obj_old {a : BitVec 64} {n : Nat} {dm : DataMem} (hn : NoWrap a n) (h0 : 0 < n) (h : ∀ i < n, Old σ0 m0 (a + BitVec.ofNat 64 i) ∧ ¬ scratchRet m0 S (a + BitVec.ofNat 64 i) ∧
    ¬ InRange Q 48 (a + BitVec.ofNat 64 i)) : Obj (cx S σ0 m0 Q bs dm) a n := ⟨hn, h0, h⟩

theorem Entry.gotObj (E : Entry rt S σ0 m0 Q) {l : Label} (hl : l ∈ runtimeSyms) {dm : DataMem} : Obj (cx S σ0 m0 Q bs dm) (gotAddr l) 8 := by
  have h := E.pre.2.2.2.2.1.1 l hl
  exact obj_old h.2.1 (by decide) fun i hi ↦ ⟨⟨h.1.1 i hi, h.2.2 i hi⟩, E.pre.2.2.2.2.2 l hl i hi, E.got l hl i hi⟩

end

section
variable [Host] {rt : Runtime} {S : Nat} {σ0 σ : RtState} {m0 : MachineData} {Q : BitVec 64} {bs : List (BitVec 64 × Nat)} {sp sp' k i r : Nat} {ws ws' : List (Nat × BitVec 64)} {st : MachineState}

/-- The start of a stretch of control code. -/
theorem Pt.start (E : Entry rt S σ0 m0 Q) (P : Pt rt S σ0 m0 Q σ bs sp ws st.data) {l : Label} (hl : l ∈ runtimeSyms) (hpc : st.pc = Host.addrOf (k + i)) {lim : List (Nat × Nat × Nat)} :
    Rgs (cx S σ0 m0 Q bs st.data.dmem) (gotP l sp lim) [(fB m0, 1448), (gotAddr l, 8)] ∧
      PSt (gotP l sp lim) [(fB m0, 1448), (gotAddr l, 8)] k i st.data [] (fun _ ↦ 0) [] st := by
  have hg := P.run.good E
  have hr : Rgs (cx S σ0 m0 Q bs st.data.dmem) (gotP l sp lim) [(fB m0, 1448), (gotAddr l, 8)] := by
    refine ⟨rfl, by simp [gotP], fun i a n h0 hb hro ↦ ?_, fun i a n h0 hb hro ↦ ?_, fun i a n i' a' n' h0 h0' hne hb hb' hro hro' ↦ ?_⟩
    · have hi : i < 2 := (List.getElem?_eq_some_iff.1 hb).1
      interval_cases i
      cases hb
      exact E.gotObj hl
    · have hi : i < 2 := (List.getElem?_eq_some_iff.1 hb).1
      interval_cases i
      exact absurd (by simp [gotP]) hro
    · have hi : i < 2 := (List.getElem?_eq_some_iff.1 hb).1
      interval_cases i
      exact absurd (by simp [gotP]) hro
  refine ⟨hr, hr.start hg (Kept.refl _) hpc ⟨rfl, rfl, trivial⟩ ?_ ?_ (fun _ hm ↦ by cases hm) (fun _ hm ↦ by cases hm) ?_ (fun _ hm ↦ by cases hm) (fun _ hm ↦ by cases hm)⟩
  · simp only [gotP, List.mem_singleton, forall_eq]; rfl
  · simp only [gotP, List.mem_singleton, forall_eq]
    exact P.rsp
  · simp only [gotP, List.mem_singleton, forall_eq]
    intro i hi
    have h := P.run.rt.rtAt.2.2.1 l hl
    have h1 : WAt st.data.dmem (gotAddr l) 0 (BitVec.ofNat 64 (Kraken.label! l).toBitVec.toNat) := wAt_of_wordAt (by rw [off, BitVec.add_zero]; exact h.1)
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq] at h1
    exact h1 i hi

/-- The environment of a stretch of control code. -/
theorem Pt.ev (E : Entry rt S σ0 m0 Q) (P : Pt rt S σ0 m0 Q σ bs sp ws st.data) {p : Ph} {rs : List (BitVec 64 × Nat)} (hr : Rgs (cx S σ0 m0 Q bs st.data.dmem) p ((fB m0, 1448) :: rs)) (r : Nat) :
    Ev m0 st.data (p.envR ((fB m0, 1448) :: rs) st.data k r) :=
  ⟨fun _ ↦ rfl, fun o ↦ by rw [← BitVec.ofInt_natCast]; rfl, fun _ ho ↦ load_word (env := p.envR ((fB m0, 1448) :: rs) st.data k r) (wfR (hr.wf (P.run.good E) (Kept.refl _))) (r := 0) rfl ho⟩

/-- **A stretch of control code.** -/
theorem Pt.to (E : Entry rt S σ0 m0 Q) (hp : Placed code k) (P : Pt rt S σ0 m0 Q σ bs sp ws st.data) (hpc : st.pc = Host.addrOf (k + i)) {l : Label} {L : List (Nat × Nat)} {cs : List Nat} {stop : Stop}
    {ch : List Reg64} {regs : List (Reg64 × Sym)} {mem : List (Nat × Sym)} {bad : List (SBool × Bool)} (hc : goS (gotP l sp (frL L)) cs i stop r ch regs mem bad [] [] = true)
    (hl : l ∈ runtimeSyms) (hL : ∀ q ∈ L, q.2 ≤ 1440) (hbad : ∀ env, Ev m0 st.data env → ∀ q ∈ bad, q.1.eval env ≠ q.2) (hsp : (Reg64.rsp, Sym.ptr 0 (sp' : Int)) ∈ regs)
    (hm : ∀ q ∈ mem, q.1 + 8 ≤ 1448) (hk : offsOk L (ws'.map (·.1)) = true) (hs : ∀ q ∈ ws', q ∈ ws) {R : MachineState → Prop}
    (cont : ∀ st' env, Ev m0 st.data env → Pt rt S σ0 m0 Q σ bs sp' ws' st'.data → Did (cx S σ0 m0 Q bs st.data.dmem) st'.pc ch L (fun _ ↦ False) st st' →
      stop.Ok env k st' → (∀ q ∈ regs, reg st'.data q.1 = q.2.eval env) → (∀ q ∈ mem, fw m0 st'.data q.1 = q.2.eval env) → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  obtain ⟨hr, s⟩ := P.start (k := k) E hl hpc (lim := frL L)
  have ev := P.ev (k := k) E hr r
  refine s.toS (L := L) (W := fun _ ↦ False) hp hr (P.run.good E) hc (hbad _ ev) ?_ ?_ fun st' D ho h1 h2 _ hwf ↦ cont st' _ ev (P.did E D hL (fun _ h ↦ h.elim) ((h1 _ hsp).trans (ev.ptr sp')) hk hs) D ho h1 fun q hq ↦ ?_
  · intro q hq _
    obtain ⟨q', hq', rfl⟩ := List.mem_map.1 hq
    exact hq'
  · intro q hq h0
    obtain ⟨q', hq', rfl⟩ := List.mem_map.1 hq
    exact absurd h0 (Nat.lt_irrefl 0)
  · exact (Ph.at_mem (n := 1448) (a := fB m0) hwf rfl (hm q hq)).symm.trans (h2 q hq)

end

end

end ProverAsm.Bus.X64.Table.Small
