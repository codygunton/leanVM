module

public import ProverAsm.Runtime.AllocCallee
public import ProverAsm.Runtime.X64.AllocCut
public import ProverAsm.Runtime.X64.Topology.HashSet.Kit
public import ProverAsm.Runtime.X64.CallRule
import ProverAsm.Heavy

/-!
# The walks of a function that a claim calls

A function that allocates is a walk of the claim that calls it (`AllocFn`): each step reads the function's own bytes (`AllocRd`) and
writes `AllocWr`. The walks have the environment `wenv` of the other functions of the runtime: region 0 is the frame, then
the ranges `Ws` that a walk writes, then those that it only reads.

- `Rng`: what a range of a walk needs: it is data memory off the function's stack, and among the bytes `A`.
- `allocWalk`: a walk from a machine state inside a segment, by its leaves, with what each keeps: the frame's words `ex` and the pushed
  registers (`Frm`), all bytes off the stack and off `Ws` (`OffWs`), and `Ran`.
- `Frm.call`: the frame at the return of a call. `heapAt`: the state at a call of the allocator.
- `memsetStep`: a call of `memset` is a step of a segment.
-/

namespace ProverAsm.Runtime

open NativeRustcX64 NativeRustcX64.Sym.Cfg ProverAsm.Runtime.Hrk ProverAsm.Runtime.Topo.HashSet
open NativeRustcX64.Sym hiding toNat_sub_of_le
open ProverX64V3Clmul.KeccakGkr (toNat_sub_of_le toNat_add_of_lt scratchRet_iff scratch_iff stackOk_mapped)

@[expose] public section

/-- **A range of a walk**: data memory off the function's stack, its bytes among `A`. -/
structure Rng (S : Nat) (m0 m : MachineData) (A : BitVec 64 → Prop) (r : BitVec 64 × Nat) : Prop where
  win : Win S m0 m r
  sub : ∀ q, InRange r.1 r.2 q → A q

/-- **The frame between two walks**, RSP at `d`: the words `ex`, the pushed registers `pu`, the return address, and the stack mapped. -/
structure Frm (S F d : Nat) (ex : List (Nat × BitVec 64)) (pu : List (Reg64 × Nat)) (m0 m : MachineData) : Prop where
  fm : Fr F d ex pu [] m0 m
  stk : StackAt S m0 m

/-- The word that holds the return address is as at the entry `m0`. -/
def RetSame (m0 m : MachineData) : Prop :=
  ∀ i < 8, m.dmem.get? (rspOf m0 + BitVec.ofNat 64 i) = m0.dmem.get? (rspOf m0 + BitVec.ofNat 64 i)

/-- Memory `d'` is as `d` off the stack of the call entered at `m0` and off the ranges `Ws`. -/
def OffWs (S : Nat) (m0 : MachineData) (Ws : List (BitVec 64 × Nat)) (d d' : DataMem) : Prop :=
  ∀ q, ¬ scratchRet m0 S q → (∀ w ∈ Ws, ¬ InRange w.1 w.2 q) → d'.get? q = d.get? q

end

public section

section
variable {S F d : Nat} {m0 m m1 m2 : MachineData} {ex ex' : List (Nat × BitVec 64)} {pu : List (Reg64 × Nat)}
  {A A' : BitVec 64 → Prop} {r : BitVec 64 × Nat} {p : BitVec 64}

theorem Rng.mono (h : Rng S m0 m A r) (hA : ∀ q, A q → A' q) : Rng S m0 m A' r := ⟨h.win, fun q hq ↦ hA q (h.sub q hq)⟩

/-- A range of data memory whose bytes are among `A` and off the stack. -/
theorem Rng.of (h0 : 0 < r.2) (hm : Mapped m.dmem r.1 r.2) (hn : NoWrap r.1 r.2) (hA : ∀ q, InRange r.1 r.2 q → A q)
    (hs : ∀ q, A q → ¬ scratchRet m0 S q) : Rng S m0 m A r :=
  ⟨⟨h0, hm, hn, fun _ hi ↦ hs _ (hA _ (inRange_at hn hi))⟩, hA⟩

theorem Frm.sub (h : Frm S F d ex pu m0 m) (hs : ∀ q ∈ ex', q ∈ ex) : Frm S F d ex' pu m0 m := ⟨h.fm.sub hs, h.stk⟩

theorem Frm.add (h : Frm S F d ex pu m0 m) {o : Nat} {x : BitVec 64}
    (hw : WordAt m.dmem (fr F m0 + BitVec.ofNat 64 o) 8 x.toNat) : Frm S F d ((o, x) :: ex) pu m0 m := ⟨h.fm.add hw, h.stk⟩

/-- A word of the frame. -/
theorem Frm.word (h : Frm S F d ex pu m0 m) {o : Nat} {x : BitVec 64} (hq : (o, x) ∈ ex) :
    WordAt m.dmem (fr F m0 + BitVec.ofNat 64 o) 8 x.toNat := h.fm.saved (o, x) (List.mem_append_left _ hq)

/-- **The frame after a call's return**: RSP was at the frame's base, and the call kept the words. -/
theorem Frm.call (h : Frm S F 0 ex pu m0 m1) (hr : rspOf m2 = rspOf m1 + 8#64) (hdf : m2.df = false) (hk : StackAt S m0 m2)
    (hs : ∀ q ∈ ex ++ svOf F m0 pu, ∀ i < 8, m2.dmem.get? (fr F m0 + BitVec.ofNat 64 (q.1 + i)) =
      m1.dmem.get? (fr F m0 + BitVec.ofNat 64 (q.1 + i))) : Frm S F 8 ex pu m0 m2 where
  stk := hk
  fm := by
    refine ⟨?_, fun q hq ↦ (h.fm.saved q hq).of_agree fun i hi ↦ ?_, fun _ h ↦ (nomatch h), hdf⟩
    · rw [hr, h.fm.rsp]
      show rspOf m0 - BitVec.ofNat 64 F + 0#64 + 8#64 = _
      rw [BitVec.add_zero]
    · rw [addr_add]
      exact hs q hq i hi

/-- RSP at the frame's base. -/
theorem Frm.rsp0 (h : Frm S F 0 ex pu m0 m) : rspOf m = rspOf m0 - BitVec.ofNat 64 F := h.fm.rsp.trans (BitVec.add_zero _)

/-- The stack of a call from the frame's base is the function's. -/
theorem Frm.down (h : Frm S F 0 ex pu m0 m) (h0 : StackOk m0 S) {S' : Nat} (hS : F + S' ≤ S) (hp : scratchRet m S' p) :
    scratchRet m0 S p := scratchRet_down h0 h.rsp0 hS hp

/-- **The stack of a call from the frame's base misses the frame** above the return slot. -/
theorem Frm.miss (h : Frm S F 0 ex pu m0 m) (h0 : StackOk m0 S) {S' o : Nat} (hS : F + S' ≤ S) (h8 : 8 ≤ o) (ho : o < F + 8) :
    ¬ scratchRet m S' (fr F m0 + BitVec.ofNat 64 o) := fun hp ↦ by
  have h1 := h0.1
  have h2 := h0.2.1
  have h3 := fr_toNat h0 (show F ≤ S by omega)
  have h4 : (rspOf m).toNat = (rspOf m0).toNat - F := by rw [h.rsp0]; exact h3
  rw [scratchRet_iff (by omega) (by omega), fr_off h0 (by omega) ho] at hp
  omega

end

section
variable [Kraken.Labels] {rt : Runtime} {S F : Nat} {R W : BitVec 64 → Prop} {m0 : MachineData} {bs : List (BitVec 64 × Nat)}
  {ex : List (Nat × BitVec 64)} {pu : List (Reg64 × Nat)} {st : MachineState}

theorem allocRd_stk {q : BitVec 64} (h : scratchRet m0 S q) : AllocRd S R W m0 bs q := .inr (.inr (.inl h))

omit [Kraken.Labels] in
/-- **The state at a call of the allocator** from the frame's base, with `S'` bytes of stack. -/
theorem heapAt {S' : Nat} (h : Frm S F 0 ex pu m0 st.data) (h0 : StackOk m0 S) (hb : rt.budget ≤ S') (hS : F + S' ≤ S) (hc : CallRule st.data) :
    HeapCall rt S S' m0 st :=
  ⟨hb, stackOk_down h0 h.stk h.rsp0 hS, fun _ hq ↦ h.down h0 hS hq, hc⟩

/-- **The frame after a call of the allocator.** -/
theorem Frm.back {S' : Nat} {st' : MachineState} (h : Frm S F 0 ex pu m0 st.data) (h0 : StackOk m0 S) (hS : F + S' ≤ S)
    (hab : aboveOk 8 F ex pu = true) (hb : CallBack S S' R W m0 bs (fun _ ↦ False) st st') : Frm S F 8 ex pu m0 st'.data := by
  refine h.call hb.rsp hb.df (fun p hp ↦ hb.mapped p (allocRd_stk hp) (h.stk p hp)) fun q hq i hi ↦ ?_
  obtain ⟨h1, h2⟩ := above hab hq
  exact hb.mem _ (allocRd_stk (frame_scr h0 (by omega) (by omega)))
    (fun hs ↦ h.miss h0 hS (show 8 ≤ q.1 + i by omega) (by omega) (BarFix.toRet hs)) id

/-- The claim's bytes off the stack are as they were at a call of the allocator. -/
theorem CallBack.same {S' : Nat} {st' : MachineState} (h : Frm S F 0 ex pu m0 st.data) (h0 : StackOk m0 S) (hS : F + S' ≤ S)
    (hb : CallBack S S' R W m0 bs (fun _ ↦ False) st st') {q : BitVec 64} (hq : AllocRd S R W m0 bs q) (hs : ¬ scratchRet m0 S q) :
    st'.data.dmem.get? q = st.data.dmem.get? q :=
  hb.mem q hq (fun h' ↦ hs (h.down h0 hS (BarFix.toRet h'))) id

end

/-! ## The walk -/

section
variable [Host] {rt : Runtime} {S F d : Nat} {R W : BitVec 64 → Prop} {m0 : MachineData} {bs : List (BitVec 64 × Nat)}
  {ex : List (Nat × BitVec 64)} {pu : List (Reg64 × Nat)} {Ws Rs : List (BitVec 64 × Nat)}

/-- **A walk inside a segment** from `st`, by its leaves. -/
theorem allocWalk {code : List Directive} {k : Nat} {jt : List (Nat × Nat)} {cuts : List Nat} {i j : Nat}
    {sizes ro : List Nat} {regs : List (Reg64 × Sym)} {labs : List (Label × Nat)} {kn : List Write}
    {al : List (Sym × Nat × Int)} {bd : List (Sym × Nat)} {lv : List Leaf} (hp : NativeRustcX64.Placed code k)
    (hw : run code jt cuts i (wst sizes ro regs labs kn al bd) = some lv) {st : MachineState}
    (h0 : StackOk m0 S) (hF : F ≤ S) (hstk : StackAt S m0 st.data)
    (hWs : ∀ w ∈ Ws, Rng S m0 st.data (AllocWr S W m0 bs) w) (hRs : ∀ r ∈ Rs, Rng S m0 st.data (AllocRd S R W m0 bs) r)
    (hW2 : Ws.Pairwise fun r r' ↦ Apart r.1 r.2 r'.1 r'.2) (hWR : ∀ w ∈ Ws, ∀ r ∈ Rs, Apart w.1 w.2 r.1 r.2)
    (hpc : st.pc = Host.addrOf (k + i))
    (hj : retsTo j lv = true) (hro : ro = List.range' (Ws.length + 1) Rs.length)
    (hsz : RegionsOk sizes ((fr F m0, F + 8) :: (Ws ++ Rs)))
    (hr : AllOf (fun p ↦ st.data.regs.get64 p.1 =
      p.2.eval (wenv F m0 Ws Rs st.data (Host.addrOf (k + j)).toBitVec)) regs)
    (hl : AllOf (fun p ↦ (wenv F m0 Ws Rs st.data (Host.addrOf (k + j)).toBitVec).base p.2 =
      (Kraken.Labels.label! p.1).toBitVec) labs)
    (hk : ∀ w ∈ kn, ∀ i < w.n, st.data.dmem.get? ((wenv F m0 Ws Rs st.data
      (Host.addrOf (k + j)).toBitVec).base w.r + BitVec.ofNat 64 (w.off + i)) =
        some (byteOf (w.v.eval (wenv F m0 Ws Rs st.data (Host.addrOf (k + j)).toBitVec)) i))
    (ha : AllOf (fun p ↦ p.1.eval (wenv F m0 Ws Rs st.data (Host.addrOf (k + j)).toBitVec) =
      (wenv F m0 Ws Rs st.data (Host.addrOf (k + j)).toBitVec).base p.2.1 + BitVec.ofInt 64 p.2.2) al)
    (hb : AllOf (fun p ↦ (p.1.eval (wenv F m0 Ws Rs st.data (Host.addrOf (k + j)).toBitVec)).toNat < p.2) bd)
    (lim : List (Nat × Nat × Nat)) {b : Nat} (hlim : (lv.all fun lf ↦ writesWithin lf.S lim) = true)
    (hlo : limOk b (Ws.map (·.2)) lim = true) (hbF : b ≤ F + 8) {P : MachineState → Prop}
    (cont : ∀ lf ∈ lv, ∀ st1, lf.Holds (wenv F m0 Ws Rs st.data (Host.addrOf (k + j)).toBitVec) k st1 →
      Kept st.data.dmem st1.data.dmem →
      SameOutside st.data.dmem st1.data.dmem (InLim (wenv F m0 Ws Rs st.data (Host.addrOf (k + j)).toBitVec) lim) →
      OffWs S m0 Ws st.data.dmem st1.data.dmem → Ran S W m0 bs st.data.dmem st1.data.dmem →
      Eventually (RunStepIn Host.exe rt.loose (AllocRd S R W m0 bs) (AllocWr S W m0 bs)) P st1) :
    Eventually (RunStepIn Host.exe rt.loose (AllocRd S R W m0 bs) (AllocWr S W m0 bs)) P st := by
  subst hro
  have hwf : (wenv F m0 Ws Rs st.data (Host.addrOf (k + j)).toBitVec).WFRo := wenv_wf h0 hF hstk
    (fun r hr ↦ (List.mem_append.mp hr).elim (fun h ↦ (hWs r h).win) fun h ↦ (hRs r h).win) hW2 hWR
  have hm : Match (wenv F m0 Ws Rs st.data (Host.addrOf (k + j)).toBitVec)
      (wst sizes (List.range' (Ws.length + 1) Rs.length) regs labs kn al bd) st.data :=
    { match_ofMachine_ro hsz hr hl hb ha with known := hk }
  have hreg : ∀ (r : Nat) (a : BitVec 64) (n : Nat),
      (wenv F m0 Ws Rs st.data (Host.addrOf (k + j)).toBitVec).regions[r]? = some (a, n) →
        (r = 0 ∧ (a, n) = (fr F m0, F + 8)) ∨ (r ≤ Ws.length ∧ (a, n) ∈ Ws) ∨ (Ws.length < r ∧ r < Ws.length + 1 + Rs.length ∧
          (a, n) ∈ Rs) := by
    intro r a n hr
    have hr' : ((fr F m0, F + 8) :: (Ws ++ Rs))[r]? = some (a, n) := hr
    rcases r with _ | r
    · exact .inl ⟨rfl, (Option.some.inj hr').symm⟩
    · rw [List.getElem?_cons_succ] at hr'
      obtain ⟨hlt, -⟩ := List.getElem?_eq_some_iff.mp hr'
      rw [List.length_append] at hlt
      by_cases h : r < Ws.length
      · rw [List.getElem?_append_left h] at hr'
        exact .inr (.inl ⟨h, List.mem_of_getElem? hr'⟩)
      · rw [List.getElem?_append_right (by omega)] at hr'
        exact .inr (.inr ⟨by omega, by omega, List.mem_of_getElem? hr'⟩)
  obtain ⟨m, pc⟩ := st
  simp only at hpc
  subst hpc
  refine Eventually.thenR allocRun (run_reachesAcc hp hw hwf (retsTo_ok hj rfl) hm (fun r a n hr' i hi ↦ ?_)
    fun r a n hr' hn i hi ↦ ?_) fun st1 ⟨lf, hlf, h⟩ ↦ ?_
  · rcases hreg r a n hr' with ⟨-, e⟩ | ⟨-, h⟩ | ⟨-, -, h⟩
    · cases e
      exact allocRd_stk (frame_scr h0 hF hi)
    · exact AllocWr.rd ((hWs _ h).sub _ (inRange_at (hWs _ h).win.2.2.1 hi))
    · exact (hRs _ h).sub _ (inRange_at (hRs _ h).win.2.2.1 hi)
  · rcases hreg r a n hr' with ⟨-, e⟩ | ⟨-, h⟩ | ⟨h1, h2, -⟩
    · cases e
      exact .inr (.inl (frame_scr h0 hF hi))
    · exact (hWs _ h).sub _ (inRange_at (hWs _ h).win.2.2.1 hi)
    · exact absurd (List.mem_range'_1.mpr ⟨by omega, by omega⟩) hn
  · have hkept := h.1.kept_ro hwf
    have hs := h.1.sameOutside_within hwf (List.all_eq_true.mp hlim lf hlf)
    -- a byte that the walk writes is on the stack or in a written range
    have hin : ∀ q, InLim (wenv F m0 Ws Rs m (Host.addrOf (k + j)).toBitVec) lim q →
        scratchRet m0 S q ∨ ∃ w ∈ Ws, InRange w.1 w.2 q := fun q hq ↦ by
      rcases inLim hlo hq with h1 | ⟨w, hw', h1⟩
      · refine .inl ?_
        have h2 := h0.1
        rw [fr_toNat h0 hF] at h1
        rw [scratchRet_iff h0.1 h0.2.1]
        omega
      · exact .inr ⟨w, hw', (Sym.inRange_iff (hWs w hw').win.2.2.1).mpr h1⟩
    refine cont lf hlf st1 h hkept hs (fun q h1 h2 ↦ hs q fun hq ↦ (hin q hq).elim h1 fun ⟨w, hw', h3⟩ ↦ h2 w hw' h3)
      ⟨fun q hq ↦ hs q fun h1 ↦ hq ((hin q h1).elim (fun h2 ↦ .inr (.inl h2)) fun ⟨w, hw', h3⟩ ↦ (hWs w hw').sub q h3), hkept⟩

/-- **The frame after a walk** that writes at most the frame's low `b` bytes and the ranges `Ws`. -/
theorem Frm.next {ret : BitVec 64} {m m1 : MachineData} {S1 : SState} {lim : List (Nat × Nat × Nat)} {b d' : Nat}
    (h : Frm S F d ex pu m0 m) (h0 : StackOk m0 S) (hF : F ≤ S) (hWs : ∀ w ∈ Ws, Win S m0 m w)
    (hm : Match (wenv F m0 Ws Rs m ret) S1 m1) (hk : Kept m.dmem m1.dmem)
    (hs : SameOutside m.dmem m1.dmem (InLim (wenv F m0 Ws Rs m ret) lim)) (hl : limOk b (Ws.map (·.2)) lim = true)
    (hab : aboveOk b F ex pu = true) (h1 : S1.reg .rsp = some (.ptr 0 (d' : Int))) : Frm S F d' ex pu m0 m1 :=
  ⟨h.fm.next h0 hF hWs hm hs hl hab h1 rfl, fun p hp ↦ hk p (h.stk p hp)⟩

omit [Host] in
/-- **The word of the return address is as at the entry**: the frame holds it. -/
theorem Frm.retSame {m : MachineData} (h : Frm S F d ex pu m0 m) (h0 : StackOk m0 S) (hF : F ≤ S) : RetSame m0 m := fun i hi ↦ by
  have h1 := h.fm.saved (F, (retOf m0).toBitVec) (List.mem_append_right _ (by simp [svOf]))
  have e : fr F m0 + BitVec.ofNat 64 F = rspOf m0 := BitVec.sub_add_cancel _ _
  have h2 := ProverAsm.Runtime.Topo.wordAt_ret (m := m0) fun i hi ↦ ProverX64V3Clmul.KeccakGkr.stackOk_mapped h0 (by
    rw [← e, addr_add]
    exact frame_scr h0 hF (by omega))
  rw [e] at h1
  exact (ProverAsm.Runtime.WordAt.get? h1 hi).trans (ProverAsm.Runtime.WordAt.get? h2 hi).symm

/-- **A call of `memset`** from the frame's base, as a step of a segment: it fills a range of the function's. -/
theorem memsetStep {S' : Nat} {st : MachineState} (h : Frm S F 0 ex pu m0 st.data) (h0 : StackOk m0 S) (hb : rt.budget ≤ S')
    (hS : F + S' ≤ S) (hc : CallRule st.data) (hpc : st.pc = Kraken.label! "memset")
    (hr : Rng S m0 st.data (AllocWr S W m0 bs) (reg st.data .rdi, (reg st.data .rdx).toNat)) {P : MachineState → Prop}
    (cont : ∀ st1, RetOf (fun m m' ↦ UpToScratch S' MemsetPost m m' ∧ m'.df = false) st.data st1 → P st1) :
    Eventually (RunStepIn Host.exe rt.loose (AllocRd S R W m0 bs) (AllocWr S W m0 bs)) P st := by
  have hsk := stackOk_down h0 h.stk h.rsp0 hS
  have h00 : StackOk st.data 0 := stackOk_down h0 h.stk h.rsp0 (show F + 0 ≤ S by omega)
  have hnw : NoWrap (rspOf st.data) 8 := by unfold NoWrap; have := hsk.2.1; omega
  refine .step _ _ (.inr (.inr (.inr (.inl ⟨S', hb, hpc, ⟨h00, hr.win.2.1, hr.win.2.2.1, ?_⟩, hsk, .loose hc,
    fun q hq ↦ allocRd_stk (h.down h0 hS hq), fun q hq ↦ hq.elim (hr.sub q) fun hq ↦ .inr (.inl (h.down h0 hS (BarFix.toRet hq))),
    cont⟩)))) fun _ h ↦ .done _ h
  refine apart_of_off hr.win.1 (by decide) hr.win.2.2.1 hnw fun i hi hq ↦ hr.win.2.2.2 i hi (h.down h0 hS ?_)
  have h1 := hsk.1
  have h2 := hsk.2.1
  rw [Sym.inRange_iff hnw] at hq
  refine (scratchRet_iff h1 h2).mpr ?_
  simp only at hq ⊢
  omega

end

/-! ## The rest of the walk, from each kind of step -/

section
variable [Host] {rt : Runtime} {S F d k : Nat} {tb : BitVec 64} {R W : BitVec 64 → Prop} {m0 : MachineData}
  {bs : List (BitVec 64 × Nat)} {ex : List (Nat × BitVec 64)} {pu : List (Reg64 × Nat)} {Ws Rs : List (BitVec 64 × Nat)}
  {stop : MachineState → Prop} {End : List (BitVec 64 × Nat) → MachineState → Prop} {st : MachineState}

theorem goStop (h : stop st) : AllocGo rt S tb R W m0 (fun _ _ ↦ True) stop End k bs st := .run (.done _ (.inl h))

theorem goEnd (h : End bs st) : AllocGo rt S tb R W m0 (fun _ _ ↦ True) stop End 0 bs st := by
  rw [AllocGo]
  exact .done _ (.inr ⟨.refl _, h⟩)

theorem goCall (h : AllocCall rt S tb R W m0 bs st fun bs' st' ↦ AllocGo rt S tb R W m0 (fun _ _ ↦ True) stop End k bs' st') :
    AllocGo rt S tb R W m0 (fun _ _ ↦ True) stop End (k + 1) bs st := by
  rw [AllocGo]
  exact .done _ (.inr ⟨.refl _, h.mono fun _ _ h ↦ ⟨trivial, h⟩⟩)

/-- **A walk, then the rest** from each leaf. -/
theorem goWalk {code : List Directive} {k' : Nat} {jt : List (Nat × Nat)} {cuts : List Nat} {i j : Nat}
    {sizes ro : List Nat} {regs : List (Reg64 × Sym)} {labs : List (Label × Nat)} {kn : List Write}
    {al : List (Sym × Nat × Int)} {bd : List (Sym × Nat)} {lv : List Leaf} (hp : NativeRustcX64.Placed code k')
    (hw : run code jt cuts i (wst sizes ro regs labs kn al bd) = some lv)
    (h0 : StackOk m0 S) (hF : F ≤ S) (hstk : StackAt S m0 st.data)
    (hWs : ∀ w ∈ Ws, Rng S m0 st.data (AllocWr S W m0 bs) w) (hRs : ∀ r ∈ Rs, Rng S m0 st.data (AllocRd S R W m0 bs) r)
    (hW2 : Ws.Pairwise fun r r' ↦ Apart r.1 r.2 r'.1 r'.2) (hWR : ∀ w ∈ Ws, ∀ r ∈ Rs, Apart w.1 w.2 r.1 r.2)
    (hpc : st.pc = Host.addrOf (k' + i))
    (hj : retsTo j lv = true) (hro : ro = List.range' (Ws.length + 1) Rs.length)
    (hsz : RegionsOk sizes ((fr F m0, F + 8) :: (Ws ++ Rs)))
    (hr : AllOf (fun p ↦ st.data.regs.get64 p.1 =
      p.2.eval (wenv F m0 Ws Rs st.data (Host.addrOf (k' + j)).toBitVec)) regs)
    (hl : AllOf (fun p ↦ (wenv F m0 Ws Rs st.data (Host.addrOf (k' + j)).toBitVec).base p.2 =
      (Kraken.Labels.label! p.1).toBitVec) labs)
    (hk : ∀ w ∈ kn, ∀ i < w.n, st.data.dmem.get? ((wenv F m0 Ws Rs st.data
      (Host.addrOf (k' + j)).toBitVec).base w.r + BitVec.ofNat 64 (w.off + i)) =
        some (byteOf (w.v.eval (wenv F m0 Ws Rs st.data (Host.addrOf (k' + j)).toBitVec)) i))
    (ha : AllOf (fun p ↦ p.1.eval (wenv F m0 Ws Rs st.data (Host.addrOf (k' + j)).toBitVec) =
      (wenv F m0 Ws Rs st.data (Host.addrOf (k' + j)).toBitVec).base p.2.1 + BitVec.ofInt 64 p.2.2) al)
    (hb : AllOf (fun p ↦ (p.1.eval (wenv F m0 Ws Rs st.data (Host.addrOf (k' + j)).toBitVec)).toNat < p.2) bd)
    (lim : List (Nat × Nat × Nat)) {b : Nat} (hlim : (lv.all fun lf ↦ writesWithin lf.S lim) = true)
    (hlo : limOk b (Ws.map (·.2)) lim = true) (hbF : b ≤ F + 8)
    (cont : ∀ lf ∈ lv, ∀ st1, lf.Holds (wenv F m0 Ws Rs st.data (Host.addrOf (k' + j)).toBitVec) k' st1 →
      Kept st.data.dmem st1.data.dmem →
      SameOutside st.data.dmem st1.data.dmem (InLim (wenv F m0 Ws Rs st.data (Host.addrOf (k' + j)).toBitVec) lim) →
      OffWs S m0 Ws st.data.dmem st1.data.dmem → AllocGo rt S tb R W m0 (fun _ _ ↦ True) stop End k bs st1) :
    AllocGo rt S tb R W m0 (fun _ _ ↦ True) stop End k bs st :=
  .run (allocWalk hp hw h0 hF hstk hWs hRs hW2 hWR hpc hj hro hsz hr hl hk ha hb lim hlim hlo hbF
    fun lf hlf st1 h1 h2 h3 h4 h5 ↦ .done _ (.inr ⟨h5, cont lf hlf st1 h1 h2 h3 h4⟩))

/-- **A call of `memset`**, then the rest from its return: the range is filled, all else off the stack is as before. -/
theorem goMemset {S' : Nat} (h : Frm S F 0 ex pu m0 st.data) (h0 : StackOk m0 S) (hb : rt.budget ≤ S') (hS : F + S' ≤ S) (hc : CallRule st.data)
    (hab : aboveOk 8 F ex pu = true) (hpc : st.pc = Kraken.label! "memset")
    (hr : Rng S m0 st.data (AllocWr S W m0 bs) (reg st.data .rdi, (reg st.data .rdx).toNat))
    (cont : ∀ st1, st1.pc = retOf st.data → (∀ g, calleeSaved g = true → st1.data.regs.get64 g = st.data.regs.get64 g) →
      Frm S F 8 ex pu m0 st1.data → (∀ j < (reg st.data .rdx).toNat, st1.data.dmem.get? (reg st.data .rdi + BitVec.ofNat 64 j) =
        some (UInt8.ofNat (reg st.data .rsi).toNat)) → Kept st.data.dmem st1.data.dmem →
      OffWs S m0 [(reg st.data .rdi, (reg st.data .rdx).toNat)] st.data.dmem st1.data.dmem →
      AllocGo rt S tb R W m0 (fun _ _ ↦ True) stop End k bs st1) : AllocGo rt S tb R W m0 (fun _ _ ↦ True) stop End k bs st := by
  refine .run (memsetStep h h0 hb hS hc hpc hr fun st1 ⟨h1, h2, ⟨⟨_, ⟨_, h3, h4, h5⟩, h6⟩, h7⟩, h8⟩ ↦ .inr ?_)
  have hs : ∀ q, ¬ InRange (reg st.data .rdi) (reg st.data .rdx).toNat q → ¬ scratch st.data S' q →
      st1.data.dmem.get? q = st.data.dmem.get? q := fun q hq hq' ↦ (h6 q hq').trans (h4 q hq)
  have hd : ∀ q, scratch st.data S' q → scratchRet m0 S q := fun q hq ↦ h.down h0 hS (BarFix.toRet hq)
  refine ⟨⟨fun q hq ↦ hs q (fun h' ↦ hq (hr.sub q h')) fun h' ↦ hq (.inr (.inl (hd q h'))), h7⟩, cont st1 h1 h5.1
    (h.call h2 h8 (fun p hp ↦ h7 p (h.stk p hp)) fun q hq i hi ↦ ?_) (fun j hj ↦ ?_) h7 fun q h1 h2 ↦
      hs q (h2 _ (List.mem_singleton_self _)) fun h' ↦ h1 (hd q h')⟩
  · obtain ⟨h9, h10⟩ := above hab hq
    have hf := frame_scr h0 (show F ≤ S by omega) (show q.1 + i < F + 8 by omega)
    refine hs _ (fun h' ↦ ?_) fun h' ↦ h.miss h0 hS (show 8 ≤ q.1 + i by omega) (by omega) (BarFix.toRet h')
    obtain ⟨j, hj, e⟩ := inRange_off h'
    exact hr.win.2.2.2 j hj (e ▸ hf)
  · refine (h6 _ fun h' ↦ hr.win.2.2.2 j hj (hd _ h')).trans ?_
    have := h3 j (by simpa using hj)
    rwa [List.getElem_replicate] at this

/-- **A call of `malloc`**, then the rest from each return. -/
theorem goMalloc {S' : Nat} (h : Frm S F 0 ex pu m0 st.data) (h0 : StackOk m0 S) (hb : rt.budget ≤ S') (hS : F + S' ≤ S) (hc : CallRule st.data)
    (hab : aboveOk 8 F ex pu = true) (hpc : st.pc = Kraken.label! "malloc") (hpos : 0 < (reg st.data .rdi).toNat)
    (cont : ∀ st1 bs', st1.pc = retOf st.data → (∀ g, calleeSaved g = true → st1.data.regs.get64 g = st.data.regs.get64 g) →
      Frm S F 8 ex pu m0 st1.data →
      (∀ q, AllocRd S R W m0 bs q → ¬ scratchRet m0 S q → st1.data.dmem.get? q = st.data.dmem.get? q) →
      (reg st1.data .rax = 0 ∧ bs' = bs ∨
        NewBlock S R W m0 bs st1.data.dmem (reg st1.data .rax) (reg st.data .rdi).toNat ∧
          MallocAligned (reg st.data .rdi).toNat (reg st1.data .rax) ∧ bs' = (reg st1.data .rax, (reg st.data .rdi).toNat) :: bs) →
      AllocGo rt S tb R W m0 (fun _ _ ↦ True) stop End k bs' st1) :
    AllocGo rt S tb R W m0 (fun _ _ ↦ True) stop End (k + 1) bs st :=
  goCall (.malloc (heapAt h h0 hb hS hc) hpc hpos fun st1 bs' h1 h2 ↦
    cont st1 bs' h1.pc h1.regs (h.back h0 hS hab h1) (fun _ hq hs ↦ h1.same h h0 hS hq hs) h2)

/-- **A call of `free`**, then the rest from its return. -/
theorem goFree {S' : Nat} {b : BitVec 64 × Nat} (h : Frm S F 0 ex pu m0 st.data) (h0 : StackOk m0 S) (hb : rt.budget ≤ S')
    (hS : F + S' ≤ S) (hc : CallRule st.data) (hab : aboveOk 8 F ex pu = true) (hpc : st.pc = Kraken.label! "free") (hm : b ∈ bs)
    (ha : reg st.data .rdi = b.1)
    (cont : ∀ st1, st1.pc = retOf st.data → Frm S F 8 ex pu m0 st1.data →
      (∀ q, AllocRd S R W m0 (bs.erase b) q → (st.data.dmem.get? q).isSome → (st1.data.dmem.get? q).isSome) →
      (∀ q, AllocRd S R W m0 (bs.erase b) q → ¬ scratchRet m0 S q → st1.data.dmem.get? q = st.data.dmem.get? q) →
      AllocGo rt S tb R W m0 (fun _ _ ↦ True) stop End k (bs.erase b) st1) :
    AllocGo rt S tb R W m0 (fun _ _ ↦ True) stop End (k + 1) bs st :=
  goCall (.free (heapAt h h0 hb hS hc) hpc hm ha fun st1 h1 ↦
    cont st1 h1.pc (h.back h0 hS hab h1) h1.mapped (fun _ hq hs ↦ h1.same h h0 hS hq hs))

/-- **A GOT slot of the runtime**, read-only, in a state that has it as at the entry. -/
theorem gotRng {l : Label} {m : MachineData} (hl : l ∈ runtimeSyms) (hne : l ≠ "__tls_get_addr")
    (hg : WordAt m0.dmem (gotAddr l) 8 (Kraken.label! l).toBitVec.toNat ∧ NoWrap (gotAddr l) 8 ∧
      ∀ q, InRange (gotAddr l) 8 q → ¬ scratchRet m0 S q) (hs : ∀ q, HeapGot q → m.dmem.get? q = m0.dmem.get? q) :
    Rng S m0 m (AllocRd S R W m0 bs) (gotAddr l, 8) ∧
      ∀ i < 8, m.dmem.get? (gotAddr l + BitVec.ofNat 64 (0 + i)) = some (byteOf (Kraken.label! l).toBitVec i) := by
  have hq : ∀ i < 8, HeapGot (gotAddr l + BitVec.ofNat 64 i) := fun i hi ↦ ⟨l, hl, hne, inRange_at hg.2.1 hi⟩
  refine ⟨⟨⟨Nat.succ_pos _, fun i hi ↦ ?_, hg.2.1, fun i hi ↦ hg.2.2 _ (inRange_at hg.2.1 hi)⟩,
    fun q h ↦ .inr (.inr (.inr (.inl ⟨l, hl, hne, h⟩)))⟩, fun i hi ↦ ?_⟩
  · rw [hs _ (hq i hi)]
    exact hg.1.1 i hi
  · rw [Nat.zero_add, hs _ (hq i hi)]
    have h := WordAt.bytes (o := 0) (by rw [show gotAddr l + BitVec.ofNat 64 0 = gotAddr l from BitVec.add_zero _]; exact hg.1) i hi
    rwa [Nat.zero_add] at h

#guard_axioms goWalk
#guard_axioms goMemset
#guard_axioms goMalloc
#guard_axioms goFree

end

end

end ProverAsm.Runtime
