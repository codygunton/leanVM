module

public import ProverX64V3Clmul.Shim.ProveExec.Sites.PadCut
public meta import ProverX64V3Clmul.Shim.ProveExec.Sites.PadCut
public import ProverX64V3Clmul.Shim.ProveExec.Sites.PadReal
import ProverAsm.Heavy

/-!
# All chunks of the pad tail's inline loop (1178 to 1552)

The loop at 1186 calls `memset` on chunk R15 of the slice, returns to 1226, and goes to 1182, where R15 is incremented and compared with RBX, the number
of chunks: back to 1186, or out to 1552.

- `LoopAt`: what the loop needs where it starts; `LoopIter`: the state at 1186 before chunk `t`, the chunks before it zero;
- `LoopAt.step`: one chunk (`pad_step`) and the way back or out; `LoopAt.reach`: the run comes to 1186 before each chunk; `LoopAt.finish`: at 1552 the
  slice is zero;
- `pad_reach`, `pad_all`: the same from 1178, the start of the inline route.
-/

namespace ProverX64V3Clmul.Shim.ProveExec.Sites

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Runtime
open ProverX64V3Clmul.Shim.Drop (apart_of_off)
open ProverX64V3Clmul.Shim.Drop.Trace (sl Runs)

@[expose] public section

/-! ## The blocks -/

/-- The registers that the loop keeps, but R15. -/
abbrev loopRegs : List Reg64 := [.rbx, .rbp, .r12, .r13, .r14]

/-- `1226`: back to the count. -/
theorem l1 : Runs (sl pe 1226 1) (init []) fun S' x => x = .jump ".LCpuProveExecution_192" ∧ S'.mem = [] ∧
    Keeps ([.rsp, .r15] ++ loopRegs) S' := by
  decide +kernel

/-- `1182` to `1186`: the next chunk's index, and the test for the last. -/
theorem l2 : Runs (sl pe 1182 4) (init []) fun S' x =>
    x = .cond (.cmp .eq .W64 (.reg .rbx) (.bin .add .W64 (.reg .r15) (.lit 1))) ".LCpuProveExecution_250" ∧ S'.mem = [] ∧
    Keeps (.rsp :: loopRegs) S' ∧ S'.reg .r15 = some (.bin .add .W64 (.reg .r15) (.lit 1)) := by
  decide +kernel

/-- `1178` to `1186` keeps R12 and R13 (`s2`). -/
theorem s2' : Runs (sl pe 1178 4) (frG "memset@GOTPCREL" "memset") fun S' x => x = .jump ".LCpuProveExecution_193" ∧
    S'.mem = [] ∧ S'.reg .rsp = some (.ptr 0 0) ∧ Keeps [.rbx, .r12, .r13] S' ∧ S'.reg .r14 = some (.load 0 320 8) ∧
    S'.reg .r15 = some (.lit 0) ∧ S'.reg .rbp = some (.label "memset") := by
  decide +kernel

theorem loop_code : pe[1182]? = some (.label ".LCpuProveExecution_192") := by
  decide +kernel

/-! ## The states -/

/-- **What the loop needs where it starts** (1186): `PadAt`, the slice off the frame and the GOT, the chunks' number in RBX, the pair's address in R14,
`memset`'s in RBP. -/
structure LoopAt [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (base : BitVec 64) (n : Nat) (m : MachineData) : Prop where
  pad : PadAt rt S σ base n m
  slice : SliceOff base n m
  rbx : (reg m .rbx).toNat = (n + 65535) / 65536
  r14 : reg m .r14 = rspOf m + 2192#64
  rbp : reg m .rbp = addrOf "memset"

/-- **The state before chunk `t`**, since the loop's start `m0`: the chunks before `t` are zero, and memory changed only in the slice and on the stack
below the frame. -/
structure LoopIter (S : Nat) (base : BitVec 64) (n : Nat) (m0 : MachineData) (t : Nat) (m : MachineData) : Prop where
  rsp : rspOf m = rspOf m0
  df : m.df = false
  regs : ∀ r ∈ loopRegs, reg m r = reg m0 r
  r15 : reg m .r15 = BitVec.ofNat 64 t
  kept : Kept m0.dmem m.dmem
  same : SameOutside m0.dmem m.dmem fun q => InRange base (8 * n) q ∨ scratchRet m0 (S + 8) q
  zero : ∀ i < 8 * min n (65536 * t), m.dmem.get? (base + BitVec.ofNat 64 i) = some 0

/-- **The state at the loop's end** (1552), since `m0`: the slice is zero. -/
structure LoopZero [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (base : BitVec 64) (n : Nat) (m0 m : MachineData) : Prop where
  pad : PadAt rt S σ base n m
  rsp : rspOf m = rspOf m0
  regs : ∀ r ∈ [Reg64.r12, .r13], reg m r = reg m0 r
  kept : Kept m0.dmem m.dmem
  same : SameOutside m0.dmem m.dmem fun q => InRange base (8 * n) q ∨ scratchRet m0 (S + 8) q
  zero : BytesAt m.dmem base (List.replicate (8 * n) 0)

end

public section

section
variable [Kraken.Labels] {rt : Runtime} {S n t : Nat} {σ : RtState} {base : BitVec 64} {m0 m : MachineData}

omit [Kraken.Labels] in
/-- A frame word off the return address's slot is off the stack below. -/
private theorem frame_scr {m : MachineData} {S j : Nat} (h : StackOk m (S + 8)) (hn : NoWrap (rspOf m) 2208) (h8 : 8 ≤ j) (hj : j < 2208) :
    ¬ scratchRet m (S + 8) (rspOf m + BitVec.ofNat 64 j) := by
  have h1 := h.1
  unfold NoWrap at hn
  unfold scratchRet InRange
  simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

/-- **`PadAt` outlasts the loop's writes.** -/
theorem PadAt.across (h : PadAt rt S σ base n m0) (hs : SliceOff base n m0) (hr : rspOf m = rspOf m0) (hdf : m.df = false)
    (hk : Kept m0.dmem m.dmem) (hso : SameOutside m0.dmem m.dmem fun q => InRange base (8 * n) q ∨ scratchRet m0 (S + 8) q) :
    PadAt rt S σ base n m := by
  have W : ∀ {o v : Nat}, 8 ≤ o → o + 8 ≤ 2208 → ProverAsm.Runtime.WordAt m0.dmem (rspOf m0 + BitVec.ofNat 64 o) 8 v →
      ProverAsm.Runtime.WordAt m.dmem (rspOf m + BitVec.ofNat 64 o) 8 v := fun {o v} h8 ho hw => by
    rw [hr]
    refine hw.of_agree fun i hi => ?_
    rw [ProverAsm.Runtime.add_ofNat_add]
    exact hso _ fun hx => hx.elim (fun hx => hs.2 _ hx (ProverAsm.Runtime.inRange_add (by omega)))
      (frame_scr h.rt.1 h.frame.2 (by omega) (by omega))
  exact {
    rt := RtPre.of_same h.rt hr hk hso (fun q hq => hq.elim (fun hq => (h.off q hq).2) (h.rt.2.2.2.1 q))
      fun l hl i hi hq => hq.elim (hs.1 l hl i hi) (h.rt.2.2.2.2.2 l hl i hi)
    align := by rw [hr]; exact h.align
    df := hdf
    frame := by
      unfold FrameOk
      rw [hr]
      exact ⟨fun i hi => hk _ (h.frame.1 i hi), h.frame.2⟩
    got := by rw [hr]; exact h.got
    slice := W (o := 1344) (by decide) (by decide) h.slice
    chunk := W (o := 1352) (by decide) (by decide) h.chunk
    len := W (o := 1360) (by decide) (by decide) h.len
    env := by
      have := W (o := 2192) (by decide) (by decide) h.env
      rwa [← hr] at this
    view := by
      have := W (o := 2200) (by decide) (by decide) h.view
      rwa [← hr] at this
    job := by
      have := W (o := 320) (by decide) (by decide) h.job
      rwa [← hr] at this
    map := fun i hi => hk _ (h.map i hi)
    noWrap := h.noWrap
    off := fun q hq => ⟨fun hx => (h.off q hq).1 (by unfold scratchRet at hx ⊢; rwa [hr] at hx), (h.off q hq).2⟩ }

/-- Before each chunk, `PadAt` holds. -/
theorem LoopIter.pad (I : LoopIter S base n m0 t m) (L : LoopAt rt S σ base n m0) : PadAt rt S σ base n m :=
  L.pad.across L.slice I.rsp I.df I.kept I.same

/-- The loop's start is the state before chunk `0`. -/
theorem LoopAt.iter (L : LoopAt rt S σ base n m0) (h15 : reg m0 .r15 = 0#64) : LoopIter S base n m0 0 m0 where
  rsp := rfl
  df := L.pad.df
  regs _ _ := rfl
  r15 := h15
  kept _ h := h
  same _ _ := rfl
  zero i hi := by simp at hi

omit [Kraken.Labels] in
/-- A byte of the chunks before `t` is none of chunk `t`. -/
private theorem before {i z : Nat} (hn : NoWrap base (8 * n)) (hi : i < 8 * (65536 * t)) (hz : 8 * (65536 * t) + z ≤ 8 * n) :
    ¬ InRange (base + BitVec.ofNat 64 (8 * (65536 * t))) z (base + BitVec.ofNat 64 i) := by
  have := base.isLt
  unfold NoWrap at hn
  unfold InRange
  simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

end

/-! ## One chunk -/

section
variable [Host] {k S n t : Nat} {rt : Runtime} {σ : RtState} {base : BitVec 64} {m0 : MachineData} {st : MachineState}

/-- **1226 to the loop's head or its end**: the next index in R15. -/
theorem loop_next (hp : NativeRustcX64.Placed pe k) (hpc : st.pc = Host.addrOf (k + 1226)) (ht : t + 1 < 2 ^ 64)
    (h15 : reg st.data .r15 = BitVec.ofNat 64 t) :
    Eventually (step1 Host.exe) (fun s => s.data.dmem = st.data.dmem ∧ s.data.df = st.data.df ∧
      (∀ r ∈ Reg64.rsp :: loopRegs, s.data.regs.get64 r = st.data.regs.get64 r) ∧ reg s.data .r15 = BitVec.ofNat 64 (t + 1) ∧
      s.pc = if (reg st.data .rbx).toNat = t + 1 then Host.addrOf (k + 1552) else Host.addrOf (k + 1186)) st := by
  obtain ⟨S1, x1, hx1, rfl, hm1, hk1⟩ := l1
  refine blk (vars := fun _ => 0) (rs := []) hp hx1 (by decide) (by decide) nofun (Env.wf_nil _ _ _) (match_nil _ _) hm1 hpc
    fun s1 M1 d1 f1 p1 => ?_
  have k1 : ∀ r ∈ [Reg64.rsp, .r15] ++ loopRegs, s1.data.regs.get64 r = st.data.regs.get64 r := fun r hr => M1.regs _ _ (hk1 r hr)
  obtain ⟨S2, x2, hx2, rfl, hm2, hk2, h2⟩ := l2
  refine blk (vars := fun _ => 0) (rs := []) hp hx2 (by decide) (by decide) nofun (Env.wf_nil _ _ _) (match_nil _ _) hm2
    (p1.trans (hp.label loop_code)) fun s2 M2 d2 f2 p2 => ?_
  have e1 : BinOp.apply .add .W64 (s1.data.regs.get64 .r15) (BitVec.ofNat 64 1) = BitVec.ofNat 64 (t + 1) := by
    rw [k1 .r15 (by simp), show st.data.regs.get64 .r15 = _ from h15, BitVec.ofNat_add]
    simp only [BinOp.apply, low_W64, ext_W64]
  have hc : (SBool.cmp .eq .W64 (.reg .rbx) (.bin .add .W64 (.reg .r15) (.lit 1))).eval (Env.ofMachine s1.data [] (fun _ => 0) 0) =
      decide ((reg st.data .rbx).toNat = t + 1) := by
    show CmpOp.apply .eq .W64 (s1.data.regs.get64 .rbx) (BinOp.apply .add .W64 (s1.data.regs.get64 .r15) (BitVec.ofNat 64 1)) = _
    rw [e1, k1 .rbx (by simp)]
    simp only [CmpOp.apply, low_W64]
    rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff]
    show reg st.data .rbx = _ ↔ _
    rw [← BitVec.toNat_inj, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ht]
  refine .done _ ⟨d2.trans d1, f2.trans f1, fun r hr => (M2.regs _ _ (hk2 r hr)).trans (k1 r ?_), (M2.regs _ _ h2).trans e1, ?_⟩
  · rcases List.mem_cons.mp hr with rfl | hr
    · exact List.mem_cons_self
    · exact List.mem_append_right _ hr
  · simp only [PcOk, hc, decide_eq_true_eq] at p2
    split
    · rename_i h
      rw [ite_eq_left h] at p2
      exact p2.trans (hp.label cut_code.2.2.2)
    · rename_i h
      rw [ite_eq_right h] at p2
      exact p2

/-- **One chunk**: from 1186 before chunk `t`, back to 1186 before the next, or to 1552 after the last. -/
theorem LoopAt.step (L : LoopAt rt S σ base n m0) (hp : NativeRustcX64.Placed pe k) (hspec : MemsetSpec rt S) (ht : 65536 * t < n)
    (hpc : st.pc = Host.addrOf (k + 1186)) (I : LoopIter S base n m0 t st.data) :
    Eventually (step1 Host.exe) (fun s => LoopIter S base n m0 (t + 1) s.data ∧
      ((65536 * (t + 1) < n ∧ s.pc = Host.addrOf (k + 1186)) ∨ (n ≤ 65536 * (t + 1) ∧ s.pc = Host.addrOf (k + 1552)))) st := by
  have hP := I.pad L
  have hnw := L.pad.noWrap
  have hnw' : 8 * n ≤ 2 ^ 64 := by unfold NoWrap at hnw; omega
  have hbx : (reg st.data .rbx).toNat = (n + 65535) / 65536 := by rw [I.regs .rbx (by simp)]; exact L.rbx
  refine Eventually.bind (pad_step rt S k σ st base n t hp hpc hP.rt hP.align hP.df hP.slice hP.chunk hP.len hP.env hP.view hbx
    (by rw [I.regs .r14 (by simp), I.rsp]; exact L.r14) (by rw [I.r15, BitVec.toNat_ofNat]; omega) (by rw [I.regs .rbp (by simp)]; exact L.rbp) ht
    hP.map hnw hP.off hspec) fun _ ⟨_, _, _, _, _, _, hc⟩ => Eventually.bind hc fun s1 ⟨⟨p1, r1, f1, z1, _⟩, g1, kp1, so1⟩ => ?_
  refine (loop_next (t := t) hp p1 (by omega) ((g1 .r15 (by simp)).trans I.r15)).mono fun s2 ⟨d2, f2, g2, r15, p2⟩ => ?_
  have hsz : 8 * (65536 * t) + 8 * min 65536 (n - 65536 * t) = 8 * min n (65536 * (t + 1)) := by omega
  refine ⟨{
    rsp := (g2 .rsp (by simp)).trans (r1.trans I.rsp)
    df := f2.trans f1
    regs := fun r hr => (g2 r (List.mem_cons_of_mem _ hr)).trans ((g1 r ?_).trans (I.regs r hr))
    r15 := r15
    kept := fun q hq => by rw [d2]; exact kp1 q (I.kept q hq)
    same := fun q hq => ?_
    zero := fun i hi => ?_ }, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr ⊢
    tauto
  · rw [d2]
    refine (so1 q fun hx => hq ?_).trans (I.same q hq)
    refine hx.imp (fun hx => ?_) fun hx => by unfold scratchRet at hx ⊢; rwa [I.rsp] at hx
    obtain ⟨j, hj, rfl⟩ := ProverAsm.Layout.X64.Build.inRange_eq hx
    rw [ProverAsm.Runtime.add_ofNat_add]
    exact ProverAsm.Runtime.inRange_add (by omega)
  · rw [d2]
    by_cases h : i < 8 * (65536 * t)
    · refine (so1 _ fun hx => hx.elim (before hnw h (by omega)) (hP.off _ (ProverAsm.Runtime.inRange_add (by omega))).1).trans
        (I.zero i (by omega))
    · have := z1 (i - 8 * (65536 * t)) (by rw [List.length_replicate]; omega)
      rw [ProverAsm.Runtime.add_ofNat_add, show 8 * (65536 * t) + (i - 8 * (65536 * t)) = i by omega, List.getElem_replicate] at this
      exact this
  · have hb : (reg s1.data .rbx).toNat = (n + 65535) / 65536 := by rw [g1 .rbx (by simp)]; exact hbx
    rw [hb] at p2
    split at p2
    · exact .inr ⟨by omega, p2⟩
    · exact .inl ⟨by omega, p2⟩

/-! ## All chunks -/

/-- **The run comes to 1186 before each chunk.** -/
theorem LoopAt.reach (L : LoopAt rt S σ base n m0) (hp : NativeRustcX64.Placed pe k) (hspec : MemsetSpec rt S)
    (hpc : st.pc = Host.addrOf (k + 1186)) (I : LoopIter S base n m0 0 st.data) :
    ∀ t, 65536 * t < n → Eventually (step1 Host.exe) (fun s => s.pc = Host.addrOf (k + 1186) ∧ LoopIter S base n m0 t s.data) st
  | 0, _ => .done _ ⟨hpc, I⟩
  | t + 1, ht => (LoopAt.reach L hp hspec hpc I t (by omega)).bind fun _ ⟨p, J⟩ =>
      (L.step hp hspec (by omega) p J).mono fun _ ⟨J', h⟩ => h.elim (fun h => ⟨h.2, J'⟩) fun h => absurd h.1 (by omega)

/-- **From 1186 before chunk `t` to the loop's end**: the slice is zero. -/
theorem LoopAt.finish (L : LoopAt rt S σ base n m0) (hp : NativeRustcX64.Placed pe k) (hspec : MemsetSpec rt S) :
    ∀ (j t : Nat) (st : MachineState), 65536 * t < n → n ≤ 65536 * (t + j) → st.pc = Host.addrOf (k + 1186) → LoopIter S base n m0 t st.data →
      Eventually (step1 Host.exe) (fun s => s.pc = Host.addrOf (k + 1552) ∧ LoopZero rt S σ base n m0 s.data) st
  | 0, t, _, ht, hj, _, _ => absurd hj (by omega)
  | j + 1, t, st, ht, hj, hpc, I => (L.step hp hspec ht hpc I).bind fun s ⟨J, h⟩ => by
      rcases h with ⟨h, p⟩ | ⟨h, p⟩
      · exact LoopAt.finish L hp hspec j (t + 1) s h (by omega) p J
      · refine .done _ ⟨p, J.pad L, J.rsp, fun r hr => J.regs r ?_, J.kept, J.same, fun i hi => ?_⟩
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr ⊢
          tauto
        · rw [List.length_replicate] at hi
          rw [J.zero i (by omega), List.getElem_replicate]

/-! ## From the inline route's start -/

/-- **1178 to 1186**: the loop starts (`pad_enter`), R12 and R13 kept. -/
theorem loop_enter (hp : NativeRustcX64.Placed pe k) (hpc : st.pc = Host.addrOf (k + 1178)) (h : PadAt rt S σ base n st.data)
    (hs : SliceOff base n st.data) (hbx : (reg st.data .rbx).toNat = (n + 65535) / 65536) :
    Eventually (step1 Host.exe) (fun s => s.pc = Host.addrOf (k + 1186) ∧ s.data.dmem = st.data.dmem ∧ rspOf s.data = rspOf st.data ∧
      (∀ r ∈ [Reg64.r12, .r13], reg s.data r = reg st.data r) ∧ LoopAt rt S σ base n s.data ∧ LoopIter S base n s.data 0 s.data) st := by
  have hmem : "memset" ∈ runtimeSyms := by decide
  obtain ⟨hg, hgn, -⟩ := h.rt.2.2.2.2.1.1 _ hmem
  have hga : Apart (rspOf st.data) 2208 (gotAddr "memset") 8 := by
    refine apart_of_off h.frame.2 hgn (by decide) (by decide) fun t ht hq => h.got _ hmem _ hq ?_
    rw [show gotAddr "memset" + BitVec.ofNat 64 (rspOf st.data + BitVec.ofNat 64 t - gotAddr "memset").toNat = rspOf st.data + BitVec.ofNat 64 t by
      rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]]
    exact ProverAsm.Runtime.inRange_add ht
  obtain ⟨S1, x1, hx, rfl, hm, hrsp, hk, h14, h15, hbp⟩ := s2'
  have hwf := wf_fr2 h.frame hg.1 hgn hga
  refine blkE hp hx (by decide) (by decide) nofun hwf (match_frG (by decide) hg) hpc fun s M hpc1 => ?_
  have hd : s.data.dmem = st.data.dmem := M.dmem_eq hwf hm
  have hr : rspOf s.data = rspOf st.data := (M.regs _ _ hrsp).trans (BitVec.add_zero _)
  have hP : PadAt rt S σ base n s.data := h.across hs hr (M.df.trans h.df) (by rw [hd]; exact fun _ h => h) (by rw [hd]; exact fun _ _ => rfl)
  have L : LoopAt rt S σ base n s.data := {
    pad := hP
    slice := ⟨hs.1, by rw [hr]; exact hs.2⟩
    rbx := by rw [show reg s.data .rbx = reg st.data .rbx from M.regs _ _ (hk .rbx (by simp))]; exact hbx
    r14 := by rw [hr]; exact (M.regs _ _ h14).trans ((load_at (r := 0) rfl h.job).trans (ofNat_toNat64 _))
    rbp := M.regs _ _ hbp }
  exact .done _ ⟨hpc1.trans (hp.label reach_code.2.2.1), hd, hr, fun r hr' => M.regs _ _ (hk r (List.mem_cons_of_mem _ hr')), L,
    L.iter (M.regs _ _ h15)⟩

/-- **From 1178 the run comes to 1186 before each chunk `t`**, with all that `pad_zero` asks there. -/
theorem pad_reach (hp : NativeRustcX64.Placed pe k) (hpc : st.pc = Host.addrOf (k + 1178)) (h : PadAt rt S σ base n st.data)
    (hs : SliceOff base n st.data) (hbx : (reg st.data .rbx).toNat = (n + 65535) / 65536) (hspec : MemsetSpec rt S) (ht : 65536 * t < n) :
    Eventually (step1 Host.exe) (fun s => s.pc = Host.addrOf (k + 1186) ∧ rspOf s.data = rspOf st.data ∧ PadAt rt S σ base n s.data ∧
      (reg s.data .rbx).toNat = (n + 65535) / 65536 ∧ reg s.data .r14 = rspOf s.data + 2192#64 ∧ (reg s.data .r15).toNat = t ∧
      reg s.data .rbp = addrOf "memset") st :=
  (loop_enter hp hpc h hs hbx).bind fun s ⟨p, _, r, _, L, I⟩ => (L.reach hp hspec p I t ht).mono fun e ⟨p', J⟩ =>
    ⟨p', J.rsp.trans r, J.pad L, by rw [J.regs .rbx (by simp)]; exact L.rbx, by rw [J.regs .r14 (by simp), J.rsp]; exact L.r14, by
      have := L.pad.noWrap
      unfold NoWrap at this
      rw [J.r15, BitVec.toNat_ofNat]
      omega, by rw [J.regs .rbp (by simp)]; exact L.rbp⟩

/-- **From 1178 to the loop's end (1552)**: the whole slice of `n` words is zero. -/
theorem pad_all (hp : NativeRustcX64.Placed pe k) (hpc : st.pc = Host.addrOf (k + 1178)) (h : PadAt rt S σ base n st.data)
    (hs : SliceOff base n st.data) (h0 : 0 < n) (hbx : (reg st.data .rbx).toNat = (n + 65535) / 65536) (hspec : MemsetSpec rt S) :
    Eventually (step1 Host.exe) (fun s => s.pc = Host.addrOf (k + 1552) ∧ LoopZero rt S σ base n st.data s.data) st :=
  (loop_enter hp hpc h hs hbx).bind fun s ⟨p, hd, r, g, L, I⟩ =>
    (L.finish hp hspec n 0 s (by omega) (by omega) p I).mono fun e ⟨p', Z⟩ => ⟨p', {
      pad := Z.pad
      rsp := Z.rsp.trans r
      regs := fun r hr => (Z.regs r hr).trans (g r hr)
      kept := by have := Z.kept; rwa [hd] at this
      same := fun q hq => (Z.same q fun hx => hq (hx.imp_right fun hx => by unfold scratchRet at hx ⊢; rwa [r] at hx)).trans (by rw [hd])
      zero := Z.zero }⟩

end

end

#guard_axioms LoopAt.step
#guard_axioms pad_reach
#guard_axioms pad_all

end ProverX64V3Clmul.Shim.ProveExec.Sites
