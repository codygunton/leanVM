module

public import ProverAsm.Runtime.X64.Topology.Body
public import ProverAsm.Runtime.X64.Topology.HashSet.Contract
public import ProverAsm.Runtime.X64.Topology.HashSet.State
public import ProverAsm.Runtime.X64.Topology.Value

/-!
# The walks of the hash set's code: their environment and frame

The functions of this folder are walks between cuts, whose regions are the same: region 0 is the function's frame, the
`F` bytes below its entry RSP and the return address; then the ranges `Ws` it writes; then the
ranges `Rs` it only reads.

- `wenv`, `wst`: such a walk's environment and symbolic state; `Win` is what each range needs, `wenv_wf` the
  environment's well-formedness and `wstep` the walk from a machine state.
- `inLim`: what a walk writes is in the frame's low `b` bytes or in a range of `Ws`.
- `Fr`: the frame between two walks: RSP, the pushed registers and the return address, further words (`ex`), the
  callee-saved registers the code leaves alone, and DF. `Fr.start` is a prologue, `Fr.next` a walk, `Fr.call` a call,
  `Fr.back` an epilogue.
- `Body.leaf`: a walk's writes in a function of the runtime.
-/

namespace ProverAsm.Runtime.Topo.HashSet

open NativeRustcX64 NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Runtime.Hrk ProverX64V3Clmul.Runtime
open NativeRustcX64.Sym hiding toNat_sub_of_le
open ProverX64V3Clmul.KeccakGkr (toNat_sub_of_le toNat_add_of_lt scratchRet_iff scratch_iff stackOk_mapped
  not_isNone_of_isSome)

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

/-! ## The frame's bytes -/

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

theorem _root_.ProverAsm.Runtime.Topo.ReadOk.win {a : BitVec 64} {n : Nat}
    (h : ReadOk S m0 a n) (hk : Kept m0.dmem m.dmem) (hn : 0 < n) :
    Win S m0 m (a, n) := ⟨hn, fun i hi ↦ hk _ (h.1 i hi), h.2⟩

/-- A part of a range that is only read. -/
theorem _root_.ProverAsm.Runtime.Topo.ReadOk.sub {a : BitVec 64} {n o k : Nat}
    (h : ReadOk S m0 a n) (hk : o + k ≤ n) :
    ReadOk S m0 (a + BitVec.ofNat 64 o) k := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨fun i hi ↦ ?_, ?_, fun i hi ↦ ?_⟩
  · rw [addr_add]; exact h1 _ (by omega)
  · unfold NoWrap at h2 ⊢
    rcases Nat.eq_zero_or_pos k with rfl | hp
    · exact Nat.le_of_lt_succ (Nat.lt_succ_of_lt (BitVec.isLt _))
    · rw [toNat_add_of_lt (by omega)]; omega
  · rw [addr_add]; exact h3 _ (by omega)

/-- A run that keeps all data memory keeps the stack. -/
theorem stackAt_of_kept (h0 : StackOk m0 S) (hk : Kept m0.dmem m.dmem) : StackAt S m0 m := fun p hp ↦
  hk p (stackOk_mapped h0 hp)

/-- What a call only reads is what a call further down only reads. -/
theorem _root_.ProverAsm.Runtime.Topo.ReadOk.down {a : BitVec 64} {n j S' : Nat}
    (h : ReadOk S m0 a n) (h0 : StackOk m0 S)
    (hk : Kept m0.dmem m.dmem) (hr : rspOf m = rspOf m0 - BitVec.ofNat 64 j) (hj : j + S' ≤ S) : ReadOk S' m a n :=
  ⟨fun i hi ↦ hk _ (h.1 i hi), h.2.1, fun i hi hp ↦ h.2.2 i hi (scratchRet_down h0 hr hj hp)⟩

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

/-- **Bytes of the frame that a call reads or writes**: above its return address. -/
theorem frame_read {S' o n : Nat} (h0 : StackOk m0 S) (hk : StackAt S m0 m) (hr : rspOf m = fr F m0)
    (hS : F + S' ≤ S) (h8 : 8 ≤ o) (hn : 0 < n) (ho : o + n ≤ F + 8) :
    ReadOk S' m (fr F m0 + BitVec.ofNat 64 o) n := by
  have h1 := h0.1
  have h2 := h0.2.1
  have hF : F ≤ S := by omega
  have h3 := fr_toNat h0 hF
  refine ⟨fun i hi ↦ ?_, ?_, fun i hi hp ↦ ?_⟩
  · rw [addr_add]
    exact hk _ (frame_scr h0 hF (by omega))
  · unfold NoWrap
    rw [fr_off h0 hF (by omega)]
    omega
  · rw [addr_add, scratchRet_iff (by rw [hr]; omega) (by rw [hr]; omega), hr, h3, fr_off h0 hF (by omega)] at hp
    omega

end

/-! ## The walk -/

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

/-! ## The frame between two walks -/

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

omit [Kraken.Labels] in
/-- **A call keeps the frame**: its writes `V` miss the kept words, at `b` and above. RSP was at the frame's base. -/
theorem Fr.call {V : BitVec 64 → Prop} {m2 : MachineData} (h : Fr F 0 ex pu cs m0 m1)
    (hsv : ∀ r, calleeSaved r = true → reg m2 r = reg m1 r)
    (hr : rspOf m2 = rspOf m1 + 8#64) (hdf : m2.df = false) (hs : SameOutside m1.dmem m2.dmem V)
    (hab : aboveOk b F ex pu = true) (hV : ∀ o, b ≤ o → o < F + 8 → ¬ V (fr F m0 + BitVec.ofNat 64 o))
    (hcs : (cs.all fun r ↦ calleeSaved r) = true) : Fr F 8 ex pu cs m0 m2 where
  rsp := by
    rw [hr, h.rsp]
    show rspOf m0 - BitVec.ofNat 64 F + 0#64 + 8#64 = _
    rw [BitVec.add_zero]
  saved q hq := by
    obtain ⟨h2, h3⟩ := above hab hq
    refine (h.saved q hq).of_agree fun i hi ↦ hs _ ?_
    rw [addr_add]
    exact hV _ (by omega) (by omega)
  cs r hr := (hsv r (List.all_eq_true.mp hcs r hr)).trans (h.cs r hr)
  df := hdf

end

/-! ## In a function of the runtime -/

section
variable {rt : Runtime} {σ0 σ : RtState} {take L R : List Blk} {W : BitVec 64 → Prop} {b : Nat}
  {lim : List (Nat × Nat × Nat)}

/-- **A walk's writes**: on the frame, in the caller's range `W`, or in a live block of the function's. -/
theorem _root_.ProverAsm.Runtime.Topo.Body.leaf (hB : Body rt σ0 take W R m0 σ L m) (hW : WrOk σ0 take m0 W)
    (h0 : StackOk m0 S) (hF : F ≤ S) (hw : ∀ w ∈ Ws, Win S m0 m w) (hk : Kept m.dmem m1.dmem)
    (hs : SameOutside m.dmem m1.dmem (InLim (wenv F m0 Ws Rs m ret) lim)) (hl : limOk b (Ws.map (·.2)) lim = true)
    (hb : b ≤ F) (hfr : ∀ p, scratch m0 S p → W p)
    (hin : ∀ w ∈ Ws, ∀ p, InRange w.1 w.2 p → W p ∨ InBlks L p) : Body rt σ0 take W R m0 σ L m1 := by
  refine hB.write hW hk hs fun p hp ↦ ?_
  rcases inLim hl hp with h | ⟨w, hw', h⟩
  · have h1 := h0.1
    refine .inl (hfr p ((scratch_iff h1).mpr ?_))
    rw [fr_toNat h0 hF] at h
    omega
  · exact hin w hw' p ((Sym.inRange_iff (hw w hw').2.2.1).mpr h)

/-- **What a call of the runtime writes** misses the frame above its return address: the runtime's bytes, the callee's
stack, the callee's own range `G` (`hG`), the live blocks it takes. -/
theorem call_avoid {S' : Nat} {G : BitVec 64 → Prop} {tk : List Blk} (hB : Body rt σ0 take W R m0 σ L m1)
    (h0 : RtPre rt S σ0 m0) (ht : ∀ p, InBlks take p → ¬ scratchRet m0 S p) (hr : rspOf m1 = fr F m0)
    (hS : F + S' ≤ S) (htk : ∀ p, InBlks tk p → InBlks L p) {o : Nat} (h8 : 8 ≤ o) (ho : o < F + 8)
    (hG : ¬ G (fr F m0 + BitVec.ofNat 64 o)) :
    ¬ (σ.own (fr F m0 + BitVec.ofNat 64 o) ∨ scratch m1 S' (fr F m0 + BitVec.ofNat 64 o) ∨
      (G (fr F m0 + BitVec.ofNat 64 o) ∨ InBlks tk (fr F m0 + BitVec.ofNat 64 o)) ∨
      (m1.dmem.get? (fr F m0 + BitVec.ofNat 64 o)).isNone) := by
  have hF : F ≤ S := by omega
  have hsc := frame_scr h0.1 hF ho
  have hz := zone_off_stack h0 ht hsc
  rintro (h | h | (h | h) | h)
  · exact hz (hB.own _ h)
  · have h1 := h0.1.1
    have h3 := fr_toNat h0.1 hF
    rw [scratch_iff (by rw [hr]; omega), hr, h3, fr_off h0.1 hF ho] at h
    omega
  · exact hG h
  · exact hz (hB.zone _ (htk _ h))
  · exact not_isNone_of_isSome (hB.stack h0 ht _ hsc) h

omit [Kraken.Labels] in
theorem Fr.rsp0 {ex : List (Nat × BitVec 64)} {pu : List (Reg64 × Nat)} {cs : List Reg64}
    (h : Fr F 0 ex pu cs m0 m1) : rspOf m1 = fr F m0 := h.rsp.trans (BitVec.add_zero _)

/-- **A call's return**: the function's body and its frame. The callee takes the blocks `tk` of `L`, gives `gv`, and
writes `G` besides. -/
theorem eff_next {S' : Nat} {σ' : RtState} {G : BitVec 64 → Prop} {tk gv L' : List Blk} {m2 : MachineData}
    {ex : List (Nat × BitVec 64)} {pu : List (Reg64 × Nat)} {cs : List Reg64}
    (hB : Body rt σ0 take W R m0 σ L m1) (hf : Fr F 0 ex pu cs m0 m1) (h0 : RtPre rt S σ0 m0)
    (ht : ∀ p, InBlks take p → ¬ scratchRet m0 S p) (hS : F + S' ≤ S) (hfr : ∀ p, scratch m0 S p → W p)
    (h8 : 8 ≤ b) (hab : aboveOk b F ex pu = true) (hcs : (cs.all fun r ↦ calleeSaved r) = true)
    (e : Eff rt S' σ σ' G tk gv m1 m2) (hr : rspOf m2 = rspOf m1 + 8#64) (hL : L.Perm (tk ++ L'))
    (hG : ∀ p, G p → W p ∨ InBlks L p)
    (hGf : ∀ o, b ≤ o → o < F + 8 → ¬ G (fr F m0 + BitVec.ofNat 64 o)) :
    Body rt σ0 take W R m0 σ' (gv ++ L') m2 ∧ Fr F 8 ex pu cs m0 m2 := by
  have htk : ∀ p, InBlks tk p → InBlks L p := fun p ⟨b, hb, hp⟩ ↦
    ⟨b, hL.mem_iff.mpr (List.mem_append_left _ hb), hp⟩
  refine ⟨hB.call e hL fun p hp ↦ hp.elim (hG p) fun h ↦ .inl (hfr p ?_), hf.call e.post.1.1 hr e.df e.post.2.2.2.1 hab
    (fun o h1 h2 ↦ call_avoid hB h0 ht hf.rsp0 hS htk (Nat.le_trans h8 h1) h2 (hGf o h1 h2)) hcs⟩
  have h1 := h0.1.1
  have h3 := fr_toNat h0.1 (show F ≤ S by omega)
  rw [scratch_iff (by rw [hf.rsp0]; omega), hf.rsp0, h3] at h
  rw [scratch_iff h1]
  omega

/-- **Bytes of the frame as a callee's out bytes.** -/
theorem frame_out {S' o n : Nat} (hB : Body rt σ0 take W R m0 σ L m) (h0 : RtPre rt S σ0 m0)
    (ht : ∀ p, InBlks take p → ¬ scratchRet m0 S p) (hr : rspOf m = fr F m0) (hS : F + S' ≤ S) (h8 : 8 ≤ o)
    (hn : 0 < n) (ho : o + n ≤ F + 8) : OutOk σ S' m (fr F m0 + BitVec.ofNat 64 o) n ∧
      ∀ i < n, ¬ InBlks L (fr F m0 + BitVec.ofNat 64 o + BitVec.ofNat 64 i) := by
  have hF : F ≤ S := by omega
  obtain ⟨h1, h2, h3⟩ := frame_read h0.1 (hB.stack h0 ht) hr hS h8 hn ho
  have hz : ∀ i < n, ¬ Zone σ0 take m0 (fr F m0 + BitVec.ofNat 64 o + BitVec.ofNat 64 i) := fun i hi ↦ by
    rw [addr_add]
    exact zone_off_stack h0 ht (frame_scr h0.1 hF (by omega))
  refine ⟨⟨⟨h1, h2, fun i hi ↦ ⟨fun h ↦ hz i hi (hB.own _ h), h3 i hi⟩⟩, fun l hl i hi hp ↦ ?_⟩,
    fun i hi h ↦ hz i hi (hB.zone _ h)⟩
  obtain ⟨j, hj, he⟩ := inRange_off hp
  refine h0.2.2.2.2.2 l hl i hi ?_
  rw [he, addr_add]
  exact frame_scr h0.1 hF (by omega)

/-! ## The GOT slots -/

theorem slot_win {l : Label} (h0 : RtPre rt S σ0 m0) (h : RtAt rt σ m.dmem) (hl : l ∈ runtimeSyms) :
    Win S m0 m (gotAddr l, 8) :=
  let ⟨h1, h2, _⟩ := h.2.2.1 l hl
  ⟨Nat.succ_pos _, h1.1, h2, fun i hi ↦ h0.2.2.2.2.2 l hl i hi⟩

/-- A slot holds its function's address. -/
theorem slot_known {l : Label} (h : RtAt rt σ m.dmem) (hl : l ∈ runtimeSyms) :
    ∀ i < 8, m.dmem.get? (gotAddr l + BitVec.ofNat 64 (0 + i)) = some (byteOf (Kraken.label! l).toBitVec i) := by
  refine WordAt.bytes ?_
  rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
  exact (h.2.2.1 l hl).1

/-- The caller's out bytes are apart from a slot. -/
theorem slot_apart {l : Label} {a : BitVec 64} {n : Nat} (h0 : RtPre rt S σ0 m0) (ho : OutOk σ0 S m0 a n) (hn : 0 < n)
    (hl : l ∈ runtimeSyms) : Apart a n (gotAddr l) 8 :=
  (apart_of_off (by decide) hn (h0.2.2.2.2.1.1 l hl).2.1 ho.1.2.1 fun i hi ↦ ho.2 l hl i hi).symm

/-- The caller's bytes, in no block that the function takes, are a range of a walk. -/
theorem caller_win {a : BitVec 64} {n : Nat} (hB : Body rt σ0 take W R m0 σ L m) (hc : CallerBytes σ0 S m0 a n)
    (ht : ∀ i < n, ¬ InBlks take (a + BitVec.ofNat 64 i)) (hn : 0 < n) : Win S m0 m (a, n) :=
  ⟨hn, fun i hi ↦ hB.kept _ (not_zone hc ht i hi) (hc.1 i hi), hc.2.1, fun i hi ↦ (hc.2.2 i hi).2⟩

end

end

/-! ## Steps of the machine -/

section
variable [Host] {S F : Nat} {m0 m m1 : MachineData} {Ws Rs : List Blk} {ret : BitVec 64} {d d' : Nat}
  {ex : List (Nat × BitVec 64)} {pu : List (Reg64 × Nat)} {cs : List Reg64} {S1 : SState}

/-- **A walk** from `st`, by its leaves: what each keeps of memory. -/
theorem wstep {code : List Directive} {k : Nat} {jt : List (Nat × Nat)} {cuts : List Nat} {i j : Nat}
    {sizes ro : List Nat} {regs : List (Reg64 × Sym)} {labs : List (Label × Nat)} {kn : List Write}
    {al : List (Sym × Nat × Int)} {bd : List (Sym × Nat)} {lv : List Leaf} (hp : NativeRustcX64.Placed code k)
    (hw : run code jt cuts i (wst sizes ro regs labs kn al bd) = some lv) {st : MachineState}
    (hwf : (wenv F m0 Ws Rs st.data (Host.addrOf (k + j)).toBitVec).WFRo) (hpc : st.pc = Host.addrOf (k + i))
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
    (lim : List (Nat × Nat × Nat)) (hlim : (lv.all fun lf ↦ writesWithin lf.S lim) = true)
    {R : MachineState → Prop}
    (cont : ∀ lf ∈ lv, ∀ st', lf.Holds (wenv F m0 Ws Rs st.data (Host.addrOf (k + j)).toBitVec) k st' →
      Kept st.data.dmem st'.data.dmem →
      SameOutside st.data.dmem st'.data.dmem
        (InLim (wenv F m0 Ws Rs st.data (Host.addrOf (k + j)).toBitVec) lim) → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  subst hro
  refine walk_run hp hw hwf (retsTo_ok hj rfl) hpc ?_ lim (fun lf hlf ↦ List.all_eq_true.mp hlim lf hlf) cont
  exact { match_ofMachine_ro hsz hr hl hb ha with known := hk }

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
