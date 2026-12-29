module

public import ProverAsm.Runtime.X64.Topology.BodyDef
public import ProverAsm.Model.HashTable.Rehash
public import ProverAsm.Runtime.X64.Topology.HashSet.StateDef
public import ProverAsm.Runtime.X64.Topology.ValueDef

/-!
# Part of `Kit` (x86-64)

Declarations of `ProverAsm.Runtime.X64.Topology.HashSet.Kit`:
`inLim`, `next`, `fr_toNat`, `keepsAll`, `retsTo_ok`, `svOf`, `wenv_wf`, `Win`, `stackOk_down`, `limOk`, `Fr`, `retsTo`, `sub`, `StackAt`, `wenv`, `start`, `frame_apart`, `add`, `mem_pu`, `fr`, `above`, `win_off`, `load`, `frame_scr`, `poppedOk`, `mem_ra`, `pushedOk`, `fr_noWrap`, `fr_off`, `aboveOk`, `back`.
-/

namespace ProverAsm.Runtime.Topo.HashSet

open NativeRustcX64 NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Runtime.Hrk ProverX64V3Clmul.Runtime
open NativeRustcX64.Sym hiding toNat_sub_of_le
open ProverX64V3Clmul.KeccakGkr (toNat_sub_of_le toNat_add_of_lt scratchRet_iff stackOk_mapped)

@[expose] public section

/-- The frame's base. -/
abbrev fr (F : Nat) (m0 : MachineData) : BitVec 64 := rspOf m0 - BitVec.ofNat 64 F

/-- **A walk's environment**: the frame, the ranges it writes, the ranges it only reads. -/
def wenv (F : Nat) (m0 : MachineData) (Ws Rs : List Blk) (m : MachineData) (ret : BitVec 64) : Env :=
  { Env.ofMachine m ((fr F m0, F + 8) :: (Ws ++ Rs)) (fun _ ↦ 0) ret with
    roRegions := List.range' (Ws.length + 1) Rs.length }

/-- The function's stack is data memory in `m`. -/
abbrev StackAt (S : Nat) (m0 m : MachineData) : Prop := ∀ p, scratchRet m0 S p → (m.dmem.get? p).isSome

/-- What a walk's range needs: data memory, not wrapping, off the function's stack. -/
def Win (S : Nat) (m0 m : MachineData) (r : Blk) : Prop :=
  0 < r.2 ∧ Mapped m.dmem r.1 r.2 ∧ NoWrap r.1 r.2 ∧ ∀ i < r.2, ¬ scratchRet m0 S (r.1 + BitVec.ofNat 64 i)

/-- A call's return address is directive `j`'s, at every leaf. -/
def retsTo (j : Nat) (lv : List Leaf) : Bool :=
  lv.all fun lf ↦ match lf.stop with
    | .call _ i => i == j
    | .callAt _ i => i == j
    | _ => true

/-- A walk's writes `lim`: in the low `b` bytes of the frame or in the written ranges, whose sizes are `sz`. -/
def limOk (b : Nat) (sz : List Nat) (lim : List (Nat × Nat × Nat)) : Bool :=
  lim.all fun q ↦ (q.1 == 0 && decide (q.2.2 ≤ b)) ||
    (decide (0 < q.1) && decide (q.1 ≤ sz.length) && decide (q.2.2 ≤ sz.getD (q.1 - 1) 0))

/-- The registers `pu`, pushed at the offsets given, and the return address. -/
def svOf (F : Nat) (m0 : MachineData) (pu : List (Reg64 × Nat)) : List (Nat × BitVec 64) :=
  pu.map (fun q ↦ (q.2, reg m0 q.1)) ++ [(F, (retOf m0).toBitVec)]

/-- **The frame between two walks.** -/
structure Fr (F d : Nat) (ex : List (Nat × BitVec 64)) (pu : List (Reg64 × Nat)) (cs : List Reg64)
    (m0 m : MachineData) : Prop where
  rsp : rspOf m = fr F m0 + BitVec.ofNat 64 d
  saved : ∀ q ∈ ex ++ svOf F m0 pu, WordAt m.dmem (fr F m0 + BitVec.ofNat 64 q.1) 8 q.2.toNat
  cs : ∀ r ∈ cs, reg m r = reg m0 r
  df : m.df = false

/-- The registers `cs` of a leaf are the walk's own. -/
def keepsAll (cs : List Reg64) (S1 : SState) : Bool := cs.all fun r ↦ decide (S1.reg r = some (.reg r))

/-- The frame's kept words are above the writes. -/
def aboveOk (b F : Nat) (ex : List (Nat × BitVec 64)) (pu : List (Reg64 × Nat)) : Bool :=
  ex.all (fun q ↦ decide (b ≤ q.1) && decide (q.1 + 8 ≤ F + 8)) &&
    pu.all (fun q ↦ decide (b ≤ q.2) && decide (q.2 + 8 ≤ F + 8)) && decide (b ≤ F)

/-- A prologue's pushes. -/
def pushedOk (F : Nat) (pu : List (Reg64 × Nat)) (S1 : SState) : Bool :=
  pu.all fun q ↦ decide (q.2 + 8 ≤ F + 8) &&
    (List.range 8).all fun i ↦ decide (findWrite 0 (q.2 + i) S1.mem = some (.reg q.1, i))

/-- An epilogue's pops. -/
def poppedOk (pu : List (Reg64 × Nat)) (S1 : SState) : Bool :=
  pu.all fun q ↦ decide (S1.reg q.1 = some (.load 0 q.2 8))

end

public section

section
variable {S F : Nat} {m0 m m1 : MachineData} {Ws Rs : List Blk} {ret : BitVec 64} {r w : Blk} {p : BitVec 64}

theorem fr_toNat (h0 : StackOk m0 S) (hF : F ≤ S) : (fr F m0).toNat = (rspOf m0).toNat - F :=
  toNat_sub_of_le (Nat.le_trans hF h0.1)

theorem fr_off (h0 : StackOk m0 S) (hF : F ≤ S) {o : Nat} (ho : o < F + 8) :
    (fr F m0 + BitVec.ofNat 64 o).toNat = (rspOf m0).toNat - F + o := by
  have h1 := h0.1
  have h2 := h0.2.1
  have h3 := fr_toNat h0 hF
  rw [toNat_add_of_lt (by omega), h3]

theorem fr_noWrap (h0 : StackOk m0 S) (hF : F ≤ S) : NoWrap (fr F m0) (F + 8) := by
  have h1 := h0.1
  have h2 := h0.2.1
  have h3 := fr_toNat h0 hF
  unfold NoWrap
  omega

/-- A byte of the frame is one of the function's stack. -/
theorem frame_scr (h0 : StackOk m0 S) (hF : F ≤ S) {i : Nat} (hi : i < F + 8) :
    scratchRet m0 S (fr F m0 + BitVec.ofNat 64 i) := by
  have h1 := h0.1
  rw [scratchRet_iff h0.1 h0.2.1, fr_off h0 hF hi]
  omega

/-- A byte of the function's stack is not one of a range. -/
theorem win_off (hw : Win S m0 m w) (hp : scratchRet m0 S p) :
    ¬ (w.1.toNat ≤ p.toNat ∧ p.toNat < w.1.toNat + w.2) := fun ⟨h1, h2⟩ ↦ by
  have h3 := hw.2.2.1
  unfold NoWrap at h3
  refine hw.2.2.2 (p.toNat - w.1.toNat) (by omega) ?_
  rwa [show w.1 + BitVec.ofNat 64 (p.toNat - w.1.toNat) = p from
    BitVec.eq_of_toNat_eq (by rw [toNat_add_of_lt (by omega)]; omega)]

theorem frame_apart (h0 : StackOk m0 S) (hF : F ≤ S) (hr : Win S m0 m r) : Apart (fr F m0) (F + 8) r.1 r.2 :=
  apart_of_off (Nat.succ_pos _) hr.1 (fr_noWrap h0 hF) hr.2.2.1 fun i hi hq ↦ by
    obtain ⟨j, hj, hp⟩ := inRange_off hq
    exact hr.2.2.2 j hj (hp ▸ frame_scr h0 hF hi)

/-- The stack at a call. -/
theorem stackOk_down {j S' : Nat} (h0 : StackOk m0 S) (hk : StackAt S m0 m)
    (hr : rspOf m = rspOf m0 - BitVec.ofNat 64 j) (hj : j + S' ≤ S) : StackOk m S' := by
  have h1 := h0.1
  have h2 := h0.2.1
  have hn : (rspOf m).toNat = (rspOf m0).toNat - j := by rw [hr, toNat_sub_of_le (by omega)]
  refine ⟨by omega, by omega, fun i hi ↦ hk _ (scratchRet_down h0 hr hj ?_)⟩
  unfold scratchRet InRange
  rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  exact hi

end

section
variable [Kraken.Labels] {S F : Nat} {m0 m m1 : MachineData} {Ws Rs : List Blk} {ret : BitVec 64}

omit [Kraken.Labels] in
theorem wenv_wf (h0 : StackOk m0 S) (hF : F ≤ S) (hk : StackAt S m0 m) (hw : ∀ r ∈ Ws ++ Rs, Win S m0 m r)
    (hp : Ws.Pairwise fun r r' ↦ Apart r.1 r.2 r'.1 r'.2) (hr : ∀ w ∈ Ws, ∀ r ∈ Rs, Apart w.1 w.2 r.1 r.2) :
    (wenv F m0 Ws Rs m ret).WFRo := by
  refine wfRo_split ((fr F m0, F + 8) :: Ws) Rs rfl rfl (fun r hr' ↦ ?_) (List.pairwise_cons.mpr
    ⟨fun r hr' ↦ frame_apart h0 hF (hw r (List.mem_append_left _ hr')), hp⟩) fun w hw' r hr' ↦ ?_
  · rw [List.cons_append, List.mem_cons] at hr'
    rcases hr' with rfl | hr'
    · exact ⟨fun i hi ↦ hk _ (frame_scr h0 hF hi), fr_noWrap h0 hF⟩
    · exact ⟨(hw r hr').2.1, (hw r hr').2.2.1⟩
  · rcases List.mem_cons.mp hw' with rfl | hw'
    · exact frame_apart h0 hF (hw r (List.mem_append_right _ hr'))
    · exact hr w hw' r hr'

omit [Kraken.Labels] in
theorem retsTo_ok [Host] {k j : Nat} {lv : List Leaf} (h : retsTo j lv = true) {env : Env}
    (hr : env.ret = (Host.addrOf (k + j)).toBitVec) : ∀ lf ∈ lv, lf.stop.RetOk env k := fun lf hlf ↦ by
  have := List.all_eq_true.mp h lf hlf
  revert this
  cases lf.stop with
  | call l i => exact fun h ↦ by rw [eq_of_beq h]; exact hr
  | callAt a i => exact fun h ↦ by rw [eq_of_beq h]; exact hr
  | _ => exact fun _ ↦ trivial

omit [Kraken.Labels] in
/-- **What a walk writes** is in the low `b` bytes of the frame or in a written range. -/
theorem inLim {b : Nat} {lim : List (Nat × Nat × Nat)} (h : limOk b (Ws.map (·.2)) lim = true) {p : BitVec 64}
    (hp : InLim (wenv F m0 Ws Rs m ret) lim p) :
    ((fr F m0).toNat ≤ p.toNat ∧ p.toNat < (fr F m0).toNat + b) ∨
      ∃ w ∈ Ws, w.1.toNat ≤ p.toNat ∧ p.toNat < w.1.toNat + w.2 := by
  obtain ⟨⟨r, lo, hi⟩, hq, b', sz, hb, h1, h2⟩ := hp
  have h3 := List.all_eq_true.mp h _ hq
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.length_map] at h3
  simp only at hb h1 h2
  rcases h3 with ⟨rfl, h3⟩ | ⟨⟨h4, h5⟩, h3⟩
  · have hb' : some (fr F m0, F + 8) = some (b', sz) := hb
    cases hb'
    exact .inl ⟨by omega, by omega⟩
  · obtain ⟨n, rfl⟩ : ∃ n, r = n + 1 := ⟨r - 1, by omega⟩
    have hb' : (Ws ++ Rs)[n]? = some (b', sz) := hb
    rw [List.getElem?_append_left (by omega)] at hb'
    rw [Nat.add_sub_cancel, List.getD_eq_getElem?_getD, List.getElem?_map, hb', Option.map_some,
      Option.getD_some] at h3
    simp only at h3
    exact .inr ⟨(b', sz), List.mem_of_getElem? hb', by simp only; omega, by simp only; omega⟩

section
variable {d d' b : Nat} {ex ex' : List (Nat × BitVec 64)} {pu : List (Reg64 × Nat)} {cs : List Reg64} {S1 : SState}
  {lim : List (Nat × Nat × Nat)}

omit [Kraken.Labels] in
theorem mem_ra : (F, (retOf m0).toBitVec) ∈ ex ++ svOf F m0 pu :=
  List.mem_append_right _ (List.mem_append_right _ (List.mem_singleton_self _))

omit [Kraken.Labels] in
theorem mem_pu {q : Reg64 × Nat} (h : q ∈ pu) : (q.2, reg m0 q.1) ∈ ex ++ svOf F m0 pu :=
  List.mem_append_right _ (List.mem_append_left _ (List.mem_map.mpr ⟨q, h, rfl⟩))

omit [Kraken.Labels] in
theorem above (h : aboveOk b F ex pu = true) {q : Nat × BitVec 64} (hq : q ∈ ex ++ svOf F m0 pu) :
    b ≤ q.1 ∧ q.1 + 8 ≤ F + 8 := by
  simp only [aboveOk, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  simp only [svOf, List.mem_append, List.mem_map, List.mem_singleton] at hq
  rcases hq with hq | ⟨x, hx, rfl⟩ | rfl
  · exact h.1.1 q hq
  · exact h.1.2 x hx
  · exact ⟨h.2, Nat.le_refl _⟩

/-- A word of the frame, as a walk loads it. -/
theorem Fr.load (h : Fr F d ex pu cs m0 m) {o : Nat} {x : BitVec 64} (hq : (o, x) ∈ ex ++ svOf F m0 pu) :
    (Sym.load 0 o 8).eval (wenv F m0 Ws Rs m ret) = x := by
  have hb : (wenv F m0 Ws Rs m ret).base 0 = fr F m0 := Env.base_eq (n := F + 8) rfl
  have hw : WordAt (wenv F m0 Ws Rs m ret).mem0 (fr F m0 + BitVec.ofNat 64 o) 8 x.toNat := h.saved (o, x) hq
  rw [Sym.eval, load_word (congrArg (· + BitVec.ofNat 64 o) hb) hw, BitVec.ofNat_toNat, BitVec.setWidth_eq]

omit [Kraken.Labels] in
/-- One more word of the frame is known. -/
theorem Fr.add (h : Fr F d ex pu cs m0 m) {o : Nat} {x : BitVec 64}
    (hw : WordAt m.dmem (fr F m0 + BitVec.ofNat 64 o) 8 x.toNat) : Fr F d ((o, x) :: ex) pu cs m0 m :=
  ⟨h.rsp, fun q hq ↦ by
    rw [List.cons_append, List.mem_cons] at hq
    rcases hq with rfl | hq
    · exact hw
    · exact h.saved q hq, h.cs, h.df⟩

omit [Kraken.Labels] in
/-- Fewer words of the frame. -/
theorem Fr.sub (h : Fr F d ex pu cs m0 m) (hs : ∀ q ∈ ex', q ∈ ex) : Fr F d ex' pu cs m0 m :=
  ⟨h.rsp, fun q hq ↦ h.saved q (by
    rw [List.mem_append] at hq ⊢
    exact hq.imp (hs q) id), h.cs, h.df⟩

/-- **A prologue**: the pushes and the return address. -/
theorem Fr.start (h0 : StackOk m0 S) (hF : F ≤ S) (hW : ∀ w ∈ Ws, Win S m0 m0 w) (hdf : m0.df = false)
    (hm : Match (wenv F m0 Ws Rs m0 ret) S1 m1)
    (hs : SameOutside m0.dmem m1.dmem (InLim (wenv F m0 Ws Rs m0 ret) lim)) (hl : limOk F (Ws.map (·.2)) lim = true)
    (h1 : S1.reg .rsp = some (.ptr 0 (d : Int))) (hpu : pushedOk F pu S1 = true) (hcs : keepsAll cs S1 = true) :
    Fr F d [] pu cs m0 m1 := by
  refine ⟨(hm.regs .rsp _ h1).trans (eval_ptr (sz := F + 8) rfl d), fun q hq ↦ ?_, fun r hr ↦ ?_, hm.df.trans hdf⟩
  · rw [List.nil_append, svOf, List.mem_append, List.mem_map, List.mem_singleton] at hq
    rcases hq with ⟨x, hx, rfl⟩ | rfl
    · have h2 := List.all_eq_true.mp hpu x hx
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at h2
      exact word_written hm (r := 0) (b := fr F m0) (sz := F + 8) rfl h2.1 (v := .reg x.1) h2.2
        (Nat.lt_of_lt_of_eq (BitVec.isLt _) (by decide))
    · have hF' : fr F m0 + BitVec.ofNat 64 F = rspOf m0 := BitVec.sub_add_cancel _ _
      simp only [hF']
      have h2 : ∀ i < 8, scratchRet m0 S (rspOf m0 + BitVec.ofNat 64 i) := fun i hi ↦ by
        rw [← hF', addr_add]
        exact frame_scr h0 hF (by omega)
      refine (wordAt_ret fun i hi ↦ stackOk_mapped h0 (h2 i hi)).of_agree fun i hi ↦ hs _ fun hp ↦ ?_
      rcases inLim hl hp with h | ⟨w, hw, h⟩
      · rw [← hF', addr_add, fr_off h0 hF (by omega), fr_toNat h0 hF] at h
        omega
      · exact win_off (hW w hw) (h2 i hi) h
  · exact hm.regs r _ (of_decide_eq_true (List.all_eq_true.mp hcs r hr))

/-- **A walk keeps the frame.** -/
theorem Fr.next (h : Fr F d ex pu cs m0 m) (h0 : StackOk m0 S) (hF : F ≤ S) (hW : ∀ w ∈ Ws, Win S m0 m w)
    (hm : Match (wenv F m0 Ws Rs m ret) S1 m1)
    (hs : SameOutside m.dmem m1.dmem (InLim (wenv F m0 Ws Rs m ret) lim)) (hl : limOk b (Ws.map (·.2)) lim = true)
    (hab : aboveOk b F ex pu = true) (h1 : S1.reg .rsp = some (.ptr 0 (d' : Int))) (hcs : keepsAll cs S1 = true) :
    Fr F d' ex pu cs m0 m1 := by
  refine ⟨(hm.regs .rsp _ h1).trans (eval_ptr (sz := F + 8) rfl d'), fun q hq ↦ ?_, fun r hr ↦ ?_,
    hm.df.trans h.df⟩
  · obtain ⟨h2, h3⟩ := above hab hq
    refine (h.saved q hq).of_agree fun i hi ↦ hs _ fun hp ↦ ?_
    rw [addr_add] at hp
    rcases inLim hl hp with h | ⟨w, hw, h⟩
    · rw [fr_off h0 hF (by omega), fr_toNat h0 hF] at h
      omega
    · exact win_off (hW w hw) (frame_scr h0 hF (by omega)) h
  · exact (hm.regs r _ (of_decide_eq_true (List.all_eq_true.mp hcs r hr))).trans (h.cs r hr)

end

end

section
variable [Host] {S F : Nat} {m0 m m1 : MachineData} {Ws Rs : List Blk} {ret : BitVec 64} {d d' : Nat}
  {ex : List (Nat × BitVec 64)} {pu : List (Reg64 × Nat)} {cs : List Reg64} {S1 : SState}

/-- **An epilogue**: the return's address, RSP and the callee-saved registers. -/
theorem Fr.back {k : Nat} {st : MachineState} (h : Fr F d ex pu cs m0 m)
    (hm : Match (wenv F m0 Ws Rs m ret) S1 st.data) (h1 : S1.reg .rsp = some (.ptr 0 ((F + 8 : Nat) : Int)))
    (hpo : poppedOk pu S1 = true) (hcs : keepsAll cs S1 = true)
    (hall : ∀ r, calleeSaved r = true → r ∈ cs ∨ r ∈ pu.map (·.1))
    (hpc : (Stop.ret (.load 0 F 8)).Ok (wenv F m0 Ws Rs m ret) k st) :
    st.pc = retOf m0 ∧ rspOf st.data = rspOf m0 + 8#64 ∧
      (∀ r, calleeSaved r = true → st.data.regs.get64 r = m0.regs.get64 r) ∧ st.data.df = false := by
  refine ⟨?_, ?_, fun r hr ↦ ?_, hm.df.trans h.df⟩
  · refine (show st.pc = Int64.ofBitVec _ from hpc).trans ?_
    rw [h.load mem_ra]
    exact Int64.ofBitVec_toBitVec _
  · refine (hm.regs .rsp _ h1).trans ((eval_ptr (sz := F + 8) rfl (F + 8)).trans ?_)
    show rspOf m0 - BitVec.ofNat 64 F + BitVec.ofNat 64 (F + 8) = _
    rw [BitVec.ofNat_add, ← BitVec.add_assoc, BitVec.sub_add_cancel]
  · rcases hall r hr with h2 | h2
    · exact (hm.regs r _ (of_decide_eq_true (List.all_eq_true.mp hcs r h2))).trans (h.cs r h2)
    · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp h2
      exact (hm.regs x.1 _ (of_decide_eq_true (List.all_eq_true.mp hpo x hx))).trans (h.load (mem_pu hx))

end

end

end ProverAsm.Runtime.Topo.HashSet
