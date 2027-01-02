module

public import ProverX64V3Clmul.KeccakGkr.ProveLayer.Round.FoldPt
public meta import ProverX64V3Clmul.KeccakGkr.ProveLayer.Round.ZeroWalk
import ProverX64V3Clmul.Pool.FillEq.Task
import ProverAsm.Heavy

/-!
# A fold of the table, its tasks (x86-64)

- `RdCore.foldLive`, `RdCore.foldRoom`: the new table's rows are in a segment, and it has room in the other half of the scratch;
- `FoldC.tasks`: from `6930` over the numbers of tasks and of groups, two divisions, and the environment of the job's closure, to `FoldD` (`7004`), where the topology is read.
-/

namespace ProverX64V3Clmul.KeccakGkr.ProveLayer.Round

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime hiding Disp eq_add_of_inRange line_pos
open ProverAsm.Statement.TranscriptTier (Region VecHdr InRegions)
open ProverAsm.Model.KeccakGkr.Stage (LayerState packLog)
open ProverAsm.Model.KeccakGkr.Callees
open ProverAsm.Model.KeccakGkr.Layer (TailState LayoutOK)
open ProverX64V3Clmul.KeccakGkr.Prove (eq_add_of_inRange inRange_of_lt)
open ToRound
open ProverX64V3Clmul.KeccakGkr.ProverProveLayer
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Prover LeanVM.Prover.KeccakGkr
open ProverX64V3Clmul.KeccakGkr.Rows (lf LayerArgs)

set_option Elab.async false

@[expose] public section

/-- The code's test that two numbers are below `2 ^ 32`. -/
abbrev smC (x y : Sym) : SBool := .cmp .eq .W64 (.bin .shr .W64 (.bin .or .W64 x y) (.lit 32)) (.lit 0)

/-- At the first division, of 64 bits or of 32 (`b`). -/
def toNA (b : Bool) : To where
  stop := .at (if b then 6946 else 6940)
  regs := [(.rax, if b then .un .trunc .W32 (fL 1720) else fL 1720), (.rdx, .lit 0), (.rcx, fL 1720), (.rsi, fL 1456)] ++ [Reg64.rbx, .r12, .r15].map fun r ↦ (r, .reg r)
  conds := [(smC (fL 1720) (fL 1456), b)]

/-- At the second one, after the first (`b0`). -/
def toNB (b0 b : Bool) : To where
  stop := .at (if b then 6962 else 6957)
  regs := [(.rax, if b then .un .trunc .W32 (.reg .rbx) else .reg .rbx), (.rdx, .lit 0),
    (.rdi, .bin .sub .W64 (.bin .sub .W64 (if b0 then .un .trunc .W32 (.reg .rax) else .reg .rax) (.lit 18446744073709551615)) (.ite (.cmp .ult .W64 (.reg .rdx) (.lit 1)) (.lit 1) (.lit 0)))] ++
    [Reg64.rcx, .rsi, .rbx, .r12, .r15].map fun r ↦ (r, .reg r)
  conds := [(smC (.reg .rbx) (.reg .rsi), b)]

/-- The words of the new table. -/
abbrev dstW : Sym := .bin .mul .W64 (.bin .mul .W64 (.reg .rcx) (fL 1728)) (.lit 4800)
abbrev dstC : SBool := .and (.not (.cmp .ult .W64 dstW (fL 984))) (.not (.cmp .eq .W64 dstW (fL 984)))

/-- At `7004`. -/
def toNC : To where
  stop := .at 7004
  regs := [(.rbx, .lit 14411518807585587), (.r13, fL 1728)]
  words := [(0, 1992, .reg .rdi), (0, 368, .reg .rax), (0, 1480, .reg .rax), (0, 208, .reg .rdi), (0, 1048, .reg .r15), (0, 2000, .ptr 0 1992), (0, 2008, .ptr 0 1736), (0, 2016, .ptr 0 1472), (0, 2024, .ptr 0 1264),
    (0, 2032, fL 64), (0, 2040, .reg .r12), (0, 2048, .ptr 0 1152), (0, 2056, .ptr 0 1024), (0, 2064, .ptr 0 1480), (0, 2072, .ptr 0 1048), (0, 1872, .ptr 0 39), (0, 1880, .ptr 0 1472), (0, 5328, .ptr 0 1872), (0, 5336, .ptr 0 39),
    (0, 5344, .ptr 0 2000)]
  fr := [(1992, 2080), (368, 376), (1480, 1488), (208, 216), (1048, 1056), (1872, 1888), (5328, 5352)]

/-- The number of tasks in a segment of the new table. -/
def taskN (tw : TailStateW) (ch : E) : Nat := ((nextL tw.layout (tw.bound ++ [ch])).live + min (nextL tw.layout (tw.bound ++ [ch])).m 4 - 1) / min (nextL tw.layout (tw.bound ++ [ch])).m 4

/-- **The job's environment is written** (`7004`), but for the slots: the numbers of tasks (`1976`) and groups (`1464`) in a segment, the closures' captures from `1984`, `1856` and `5312`. R13 has the number of segments. Conditions not shown together. -/
structure FoldD [Host] (rt : Runtime) (S : Nat) (a : LayerArgs) (i : Nat) (m0 : MachineData) (lines : Nat → BitVec 64 × Nat) (P : Ptrs3) (h : Bool) (x : LayerState) (ch : E) (tw : TailStateW) (padsW : Array WRow) (sp : Sponge)
    (pf : List UInt8) (pv : VecHdr) (σ : RtState) (pw eb : BitVec 64) (m : MachineData) : Prop extends FoldC rt S a i m0 lines P h x ch tw padsW sp pf pv σ pw eb m where
  tasks : FW m0 m 1976 (taskN tw ch) ∧ FW m0 m 192 (taskN tw ch)
  groups : FW m0 m 1464 ((nextL tw.layout (tw.bound ++ [ch])).m / min (nextL tw.layout (tw.bound ++ [ch])).m 4) ∧ FW m0 m 352 ((nextL tw.layout (tw.bound ++ [ch])).m / min (nextL tw.layout (tw.bound ++ [ch])).m 4)
  dstP : FW m0 m 1032 (half a (!h)).1.toNat
  caps : FW m0 m 1984 (lf m0 1976).toNat ∧ FW m0 m 1992 (lf m0 1720).toNat ∧ FW m0 m 2000 (lf m0 1456).toNat ∧ FW m0 m 2008 (lf m0 1248).toNat ∧ FW m0 m 2016 a.pads.1.toNat ∧ FW m0 m 2024 9600 ∧
    FW m0 m 2032 (lf m0 1136).toNat ∧ FW m0 m 2040 (lf m0 1008).toNat ∧ FW m0 m 2048 (lf m0 1464).toNat ∧ FW m0 m 2056 (lf m0 1032).toNat
  outer : FW m0 m 1856 (lf m0 23).toNat ∧ FW m0 m 1864 (lf m0 1456).toNat ∧ FW m0 m 5312 (lf m0 1856).toNat ∧ FW m0 m 5320 (lf m0 23).toNat ∧ FW m0 m 5328 (lf m0 1984).toNat
  regs : reg m .rbx = 14411518807585587#64 ∧ reg m .r13 = BitVec.ofNat 64 (nextL tw.layout (tw.bound ++ [ch])).segments

end

public section

theorem naRun : ∃ lv, run code jumpTargets [6940, 6946, 10608] 6930 (sS [] [] [] [] [] [] [] [] []) = some lv ∧
    lv.all (fun lf ↦ [toNA true, toNA false, { stop := .at 10608, conds := [(tzC 1456, true)] }].any (·.ok lf)) = true := ranOk_get (by heavy_decide)
theorem nbRun (b0 : Bool) : ∃ lv, run code jumpTargets [6957, 6962] (if b0 then 6947 else 6941) (sS [] [] [] [] [] [] [] [] []) = some lv ∧ lv.all (fun lf ↦ [toNB b0 true, toNB b0 false].any (·.ok lf)) = true := by
  cases b0 <;> exact ranOk_get (by heavy_decide)
theorem ncRun (b : Bool) : ∃ lv, run code jumpTargets [7004, 9998] (if b then 6963 else 6958) (sS [] [] [] [] [] [] [] [] []) = some lv ∧
    lv.all (fun lf ↦ [toNC, { stop := .at 9998, conds := [(dstC, true)], fr := [(1992, 2000), (368, 376), (1480, 1488)] }].any (·.ok lf)) = true := by
  cases b <;> exact ranOk_get (by heavy_decide)

theorem nd64 : ProverProveLayer.code[6940]? = some (divDir .W64 .rsi) ∧ ProverProveLayer.code[6957]? = some (divDir .W64 .rsi) := by decide +kernel
theorem nd32 : ProverProveLayer.code[6946]? = some (divDir .W32 .rsi) ∧ ProverProveLayer.code[6962]? = some (divDir .W32 .rsi) := by decide +kernel

/-! ## The new layout -/

theorem live_next {L : ProverAsm.Model.KeccakGkr.Layer.Rows} {k : Nat} (h : LayoutOK L (k + 1)) (hl : L.live ≤ L.m) : L.next.live ≤ L.next.m := by
  have h2 := h.two_le
  obtain ⟨b, hb⟩ := h.pow
  unfold ProverAsm.Model.KeccakGkr.Layer.Rows.next
  split
  · exact Nat.le_refl _
  · rename_i hne
    rcases b with _ | b
    · rw [pow_zero] at hb; omega
    · rw [pow_succ] at hb
      dsimp only
      omega

theorem live_nextL {k : Nat} : ∀ {bd : List E} {L : ProverAsm.Model.KeccakGkr.Layer.Rows}, LayoutOK L (k + bd.length) → L.live ≤ L.m → (nextL L bd).live ≤ (nextL L bd).m
  | [], _, _, hl => hl
  | _ :: bs, L, h, hl => live_nextL (k := k) (bd := bs) (L := L.next) (LayoutOK.next (k := k + _) h) (live_next (k := k + _) h hl)

section
variable {a : LayerArgs} {i : Nat} {x : LayerState} {base : PackState} {tw : TailStateW} {ts : TailState} {padsW : Array WRow} {pads : Array ProverAsm.Model.KeccakGkr.Layer.Row}

theorem RdCore.oldLay (h : RdCore a i x base tw ts padsW pads) (hi : i < a.claim.point.length) (ch : E) : LayoutOK tw.layout (a.claim.point.length - (i + 1) + (tw.bound ++ [ch]).length) := by
  have hL := h.inv.layout
  rw [h.inv.rest, h.rest, List.length_drop, ← h.rep.1.bound, ← h.rep.1.layout] at hL
  rw [List.length_append, List.length_singleton]
  rwa [show a.claim.point.length - (i + 1) + (tw.bound.length + 1) = a.claim.point.length - i + tw.bound.length by omega]

/-- **The new table has room in the other half.** -/
theorem RdCore.foldRoom [Host] {m0 m : MachineData} {P : Ptrs3} {h : Bool} {y : LayerState} {bd : List E} (hc : RdCore a i x base tw ts padsW pads) (hi : i < a.claim.point.length) (ch : E) (H : RdHeld a m0 P h y bd tw padsW m) :
    (nextL tw.layout (tw.bound ++ [ch])).live ≤ (nextL tw.layout (tw.bound ++ [ch])).m ∧ 4800 * ((nextL tw.layout (tw.bound ++ [ch])).m * (nextL tw.layout (tw.bound ++ [ch])).segments) ≤ (half a (!h)).2 := by
  have hL := hc.oldLay hi ch
  refine ⟨live_nextL hL H.table.live, ?_⟩
  have h1 := (total_next hL).1
  have h2 : 2 ≤ 2 ^ (tw.bound ++ [ch]).length := by
    rw [List.length_append, List.length_singleton, pow_succ]
    have := Nat.two_pow_pos tw.bound.length
    omega
  have h3 := Nat.mul_le_mul_right ((nextL tw.layout (tw.bound ++ [ch])).m * (nextL tw.layout (tw.bound ++ [ch])).segments) h2
  rw [h1] at h3
  have h4 := H.table.room
  cases h <;> simp only [half, Bool.not_false, Bool.not_true] at h4 ⊢ <;> omega

end

section
variable [Host] {k S : Nat} {rt : Runtime} {a : LayerArgs} {i : Nat} {m0 : MachineData} {lines : Nat → BitVec 64 × Nat} {P : Ptrs3} {h : Bool} {x : LayerState} {ch : E} {base : PackState} {tw : TailStateW} {ts : TailState}
  {padsW : Array WRow} {pads : Array ProverAsm.Model.KeccakGkr.Layer.Row} {sp : Sponge} {pf : List UInt8} {pv : VecHdr} {σ : RtState} {pw eb : BitVec 64} {st : MachineState} {m m' : MachineData} {bl : List Region}

/-- **A division of two numbers**, of 64 bits, or of 32 where both are below `2 ^ 32`. -/
theorem _root_.ProverX64V3Clmul.KeccakGkr.ProveLayer.AtL.divN {c : LCall} (hp : NativeRustcX64.Placed ProverProveLayer.code k) (he : LEntry c) {j u v : Nat} {w : Width} {r : Reg64} (A : AtL k c lines bl sp pf pv σ j st)
    (hw : w = .W32 ∧ u < 2 ^ 32 ∧ v < 2 ^ 32 ∨ w = .W64 ∧ u < 2 ^ 64 ∧ v < 2 ^ 64) (hc : ProverProveLayer.code[j]? = some (divDir w r)) (hv : 0 < v) (ha : reg st.data .rax = BitVec.ofNat 64 u) (hd : reg st.data .rdx = 0#64)
    (hr : reg st.data r = BitVec.ofNat 64 v) : Eventually (step1 Host.exe) (fun st' ↦ AtL k c lines bl sp pf pv σ (j + 1) st' ∧ (∀ q, st'.data.dmem.get? q = st.data.dmem.get? q) ∧ reg st'.data .rax = BitVec.ofNat 64 (u / v) ∧
      reg st'.data .rdx = BitVec.ofNat 64 (u % v) ∧ ∀ r', r' ≠ .rax → r' ≠ .rdx → reg st'.data r' = reg st.data r') st := by
  have l1 : (NativeRustcX64.Sym.low w (BitVec.ofNat 64 u)).toNat = u := low_nat (hw.imp (fun h ↦ ⟨h.1, h.2.1⟩) fun h ↦ ⟨h.1, h.2.1⟩)
  have l2 : (NativeRustcX64.Sym.low w (BitVec.ofNat 64 v)).toNat = v := low_nat (hw.imp (fun h ↦ ⟨h.1, h.2.2⟩) fun h ↦ ⟨h.1, h.2.2⟩)
  refine A.div hp he (hw.imp (·.1) (·.1)) hc (by rw [hd]; exact low_zero w) (fun e ↦ ?_) fun st2 A2 hm r1 r2 hk _ ↦ .done _ ⟨A2, hm, ?_, ?_, hk⟩
  · have e' := congrArg BitVec.toNat e
    rw [hr, l2] at e'
    exact absurd e' (Nat.pos_iff_ne_zero.mp hv)
  · rw [r1, ha, hr, udivW, l1, l2]
  · rw [r2, ha, hr, umodW, l1, l2]

/-- The frame's ranges that `FoldC` speaks of. -/
abbrev fcR : List (Nat × Nat) := fdR ++ [(1528, 1552), (1456, 1464), (1712, 1736), (1248, 1312), (1008, 1032)]

/-- A stretch keeps the facts that writes none of their words; the runtime's state may change. -/
theorem FoldC.effT {σ' : RtState} (H : FoldC rt S a i m0 lines P h x ch tw padsW sp pf pv σ pw eb m) {W : List (Nat × Nat)}
    (E : Eff (a.call rt S m0) ((eb, 24 * 2 ^ (taskPt a i tw ch).length) :: (pw, 24 * 2 ^ (tw.bound.length + 1)) :: allK a P) W m.dmem m'.dmem) (hW : offR fcR W = true)
    (hB : Base (a.call rt S m0) lines ((eb, 24 * 2 ^ (taskPt a i tw ch).length) :: (pw, 24 * 2 ^ (tw.bound.length + 1)) :: P.blocks a.claim.point.length) sp pf pv σ' 16 m') :
    FoldC rt S a i m0 lines P h x ch tw padsW sp pf pv σ' pw eb m' := by
  have hd : Same (FrB m0 fcR) m.dmem m'.dmem := E.fr hW
  refine ⟨hB, H.keep.eff (rt := rt) (S := S) (fun q hq ↦ E q (hq.imp_right fun ⟨b, hb, h⟩ ↦ ⟨b, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hb), h⟩)) (List.all_eq_true.mpr fun ab hab ↦ List.all_eq_true.mp hW ab (List.mem_append_left _ hab)),
    ⟨fwSame hd (by decide) H.vec.1, fwSame hd (by decide) H.vec.2.1, fwSame hd (by decide) H.vec.2.2⟩,
    fun q hq t ht ↦ wordSame (E.blk (b := (pw, 24 * 2 ^ (tw.bound.length + 1))) (by simp)) (H.eqw q hq t ht) fun j hj ↦ by rw [Prove.add_add_ofNat]; exact inRange_of_lt _ (show _ < 24 * 2 ^ (tw.bound.length + 1) by omega),
    fwSame hd (by decide) H.task, ⟨fwSame hd (by decide) H.dst.1, fwSame hd (by decide) H.dst.2.1, fwSame hd (by decide) H.dst.2.2⟩, ?_,
    ⟨fwSame hd (by decide) H.eq.1, fwSame hd (by decide) H.eq.2.1, fwSame hd (by decide) H.eq.2.2⟩,
    fun q hq ↦ elemSame (E.blk (b := (eb, 24 * 2 ^ (taskPt a i tw ch).length)) (List.mem_cons_self ..)) (H.eqs q hq) fun j hj ↦ by rw [Prove.add_add_ofNat]; exact inRange_of_lt _ (show _ < 24 * 2 ^ (taskPt a i tw ch).length by omega)⟩
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8⟩ := H.env
  exact ⟨fwSame hd (by decide) e1, fwSame hd (by decide) e2, fwSame hd (by decide) e3, fwSame hd (by decide) e4, fwSame hd (by decide) e5, fwSame hd (by decide) e6, fwSame hd (by decide) e7, fwSame hd (by decide) e8⟩

theorem FoldC.eff (H : FoldC rt S a i m0 lines P h x ch tw padsW sp pf pv σ pw eb m) {W : List (Nat × Nat)}
    (E : Eff (a.call rt S m0) ((eb, 24 * 2 ^ (taskPt a i tw ch).length) :: (pw, 24 * 2 ^ (tw.bound.length + 1)) :: allK a P) W m.dmem m'.dmem) (hW : offR fcR W = true)
    (hB : Base (a.call rt S m0) lines ((eb, 24 * 2 ^ (taskPt a i tw ch).length) :: (pw, 24 * 2 ^ (tw.bound.length + 1)) :: P.blocks a.claim.point.length) sp pf pv σ 16 m') :
    FoldC rt S a i m0 lines P h x ch tw padsW sp pf pv σ pw eb m' := H.effT E hW hB

/-- **The numbers of the tasks, and the closure's environment.** -/
theorem FoldC.tasks (hp : NativeRustcX64.Placed ProverProveLayer.code k) (he : LEntry (a.call rt S m0)) (hi : i < a.claim.point.length) (hc : RdCore a i x base tw ts padsW pads)
    (H : FoldC rt S a i m0 lines P h x ch tw padsW sp pf pv σ pw eb st.data) (rbx : reg st.data .rbx = BitVec.ofNat 64 (nextL tw.layout (tw.bound ++ [ch])).m) (r12 : reg st.data .r12 = 9600#64) (r15 : reg st.data .r15 = (half a (!h)).1)
    (hpc : st.pc = Host.addrOf (k + 6930)) :
    Eventually (step1 Host.exe) (fun st' ↦ st'.pc = Host.addrOf (k + 7004) ∧ FoldD rt S a i m0 lines P h x ch tw padsW sp pf pv σ pw eb st'.data) st := by
  obtain ⟨hlive, hroom⟩ := hc.foldRoom hi ch H.keep.held
  have hmp : 0 < (nextL tw.layout (tw.bound ++ [ch])).m := by obtain ⟨b, hb⟩ := (hc.foldLay hi ch).pow; rw [hb]; exact Nat.two_pow_pos b
  have hsg : 1 ≤ (nextL tw.layout (tw.bound ++ [ch])).segments := by rcases (hc.foldLay hi ch).segs with h | h <;> omega
  have hhalf : (half a (!h)).2 < 2 ^ 64 := ProverX64V3Clmul.Pool.FillEq.WordAt.lt64 H.keep.held.table.dst.2
  have hm64 : (nextL tw.layout (tw.bound ++ [ch])).m < 2 ^ 64 := ProverX64V3Clmul.Pool.FillEq.WordAt.lt64 H.dst.1
  have hT := H.task; have hD := H.dst
  generalize hDD : nextL tw.layout (tw.bound ++ [ch]) = D at *
  set g := min D.m 4 with hg
  have hg0 : 0 < g := by omega
  have hg4 : g ≤ 4 := Nat.min_le_right _ _
  have hm1 : D.m ≤ D.m * D.segments := Nat.le_mul_of_pos_right _ hsg
  have hlm : D.live * D.segments ≤ D.m * D.segments := Nat.mul_le_mul_right _ hlive
  set bl := (eb, 24 * 2 ^ (taskPt a i tw ch).length) :: (pw, 24 * 2 ^ (tw.bound.length + 1)) :: P.blocks a.claim.point.length with hbl
  have hkb : ∀ q ∈ (eb, 24 * 2 ^ (taskPt a i tw ch).length) :: (pw, 24 * 2 ^ (tw.bound.length + 1)) :: allK a P, KeptB (a.call rt S m0) bl q := fun q hq ↦ by
    rcases List.mem_cons.mp hq with rfl | hq
    · exact .inl (List.mem_cons_self ..)
    rcases List.mem_cons.mp hq with rfl | hq
    · exact .inl (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    · exact allK_kept (fun b h ↦ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)) q hq
  have size : ∀ {b : Bool} {u v : Nat}, u < 2 ^ 64 → v < 2 ^ 64 → decide (BinOp.apply .shr .W64 (BitVec.ofNat 64 u ||| BitVec.ofNat 64 v) (BitVec.ofNat 64 32) = 0#64) = b →
      (if b then Width.W32 else .W64) = .W32 ∧ u < 2 ^ 32 ∧ v < 2 ^ 32 ∨ (if b then Width.W32 else .W64) = .W64 ∧ u < 2 ^ 64 ∧ v < 2 ^ 64 := fun {b u v} hu hv hb ↦ by
    cases b
    · exact .inr ⟨rfl, hu, hv⟩
    · rw [decide_eq_true_eq, shr32] at hb
      exact .inl ⟨rfl, or_shr hu hv hb⟩
  -- To the first division.
  refine H.pt.walkS hp he hpc 0 (w := []) (r := []) naRun rfl ⟨rfl, rfl⟩ trivial (fun _ h ↦ absurd h List.not_mem_nil) (fun _ h ↦ absurd h List.not_mem_nil) .nil
    (fun _ h ↦ absurd h List.not_mem_nil) trivial trivial trivial trivial trivial fun T hT1 s1 W1 p1 L1 ↦ ?_
  have f1 : (fL 1720).eval (sE st.data (a.call rt S m0) [] [] [] (Host.addrOf (k + 0)).toBitVec) = BitVec.ofNat 64 D.live := fl_eval (c := a.call rt S m0) hD.2.1
  have f2 : (fL 1456).eval (sE st.data (a.call rt S m0) [] [] [] (Host.addrOf (k + 0)).toBitVec) = BitVec.ofNat 64 g := fl_eval (c := a.call rt S m0) hT
  have main : ∀ b0 : Bool, T = toNA b0 → Eventually (step1 Host.exe) (fun st' ↦ st'.pc = Host.addrOf (k + 7004) ∧ FoldD rt S a i m0 lines P h x ch tw padsW sp pf pv σ pw eb st'.data) s1 := by
    rintro b0 rfl
    have H1 := H.eff (walk_eff he H.pt.run L1 hkb fun _ h ↦ absurd h List.not_mem_nil) (by cases b0 <;> decide) p1
    have c1 : decide (BinOp.apply .shr .W64 ((fL 1720).eval _ ||| (fL 1456).eval _) (BitVec.ofNat 64 32) = 0#64) = b0 := W1.conds (smC (fL 1720) (fL 1456), b0) (by simp [toNA])
    rw [f1, f2] at c1
    have sz1 := size (by omega) (by omega) c1
    have a1 : reg s1.data .rax = BitVec.ofNat 64 D.live := by
      refine (W1.regs (.rax, if b0 then .un .trunc .W32 (fL 1720) else fL 1720) (by simp [toNA])).trans ?_
      cases b0
      · exact f1
      · show UnOp.trunc.apply .W32 ((fL 1720).eval _) = _
        rw [f1]
        exact trunc32 (sz1.elim (·.2.1) fun h ↦ by simp at h)
    have k1 : ∀ r ∈ [Reg64.rbx, .r12, .r15], reg s1.data r = reg st.data r := fun r hr ↦ W1.keptS (List.mem_append_right _ (List.mem_map.mpr ⟨r, hr, rfl⟩))
    have A1 : AtL k (a.call rt S m0) lines bl sp pf pv σ (if b0 then 6946 else 6940) s1 := ⟨p1, W1.stop⟩
    refine (A1.divN hp he sz1 (r := .rsi) (by cases b0; exacts [nd64.1, nd32.1]) hg0 a1 (W1.regs (.rdx, .lit 0) (by simp [toNA])) ((W1.regs (.rsi, fL 1456) (by simp [toNA])).trans f2)).bind fun s2 ⟨A2, m2, a2, d2, r2⟩ ↦ ?_
    have H2 := H1.eff (m' := s2.data) (W := [(0, 16)]) (fun q _ ↦ m2 q) (by decide) A2.toBase
    have b2 : reg s2.data .rbx = BitVec.ofNat 64 D.m := (r2 .rbx (by decide) (by decide)).trans ((k1 _ (by simp)).trans rbx)
    have si2 : reg s2.data .rsi = BitVec.ofNat 64 g := (r2 .rsi (by decide) (by decide)).trans ((W1.regs (.rsi, fL 1456) (by simp [toNA])).trans f2)
    have cx2 : reg s2.data .rcx = BitVec.ofNat 64 D.live := (r2 .rcx (by decide) (by decide)).trans ((W1.regs (.rcx, fL 1720) (by simp [toNA])).trans f1)
    -- To the second one.
    refine A2.toBase.walkS hp he (i := if b0 then 6947 else 6941) (by rw [A2.pc]; cases b0 <;> rfl) 0 (w := []) (r := []) (nbRun b0) (by cases b0 <;> rfl) ⟨rfl, rfl⟩ trivial (fun _ h ↦ absurd h List.not_mem_nil) (fun _ h ↦ absurd h List.not_mem_nil) .nil
      (fun _ h ↦ absurd h List.not_mem_nil) trivial trivial trivial trivial trivial fun T hT2 s3 W3 p3 L3 ↦ ?_
    have main2 : ∀ b : Bool, T = toNB b0 b → Eventually (step1 Host.exe) (fun st' ↦ st'.pc = Host.addrOf (k + 7004) ∧ FoldD rt S a i m0 lines P h x ch tw padsW sp pf pv σ pw eb st'.data) s3 := by
      rintro b rfl
      have H3 := H2.eff (walk_eff he A2.run L3 hkb fun _ h ↦ absurd h List.not_mem_nil) (by cases b0 <;> cases b <;> decide) p3
      have c3 : decide (BinOp.apply .shr .W64 (reg s2.data .rbx ||| reg s2.data .rsi) (BitVec.ofNat 64 32) = 0#64) = b := W3.conds (smC (.reg .rbx) (.reg .rsi), b) (by simp [toNB])
      rw [b2, si2] at c3
      have sz3 := size hm64 (by omega) c3
      have a3 : reg s3.data .rax = BitVec.ofNat 64 D.m := by
        refine (W3.regs (.rax, if b then .un .trunc .W32 (.reg .rbx) else .reg .rbx) (by simp [toNB])).trans ?_
        cases b
        · exact b2
        · show UnOp.trunc.apply .W32 (reg s2.data .rbx) = _
          rw [b2]
          exact trunc32 (sz3.elim (·.2.1) fun h ↦ by simp at h)
      have k3 : ∀ r ∈ [Reg64.rcx, .rsi, .rbx, .r12, .r15], reg s3.data r = reg s2.data r := fun r hr ↦ W3.keptS (List.mem_append_right _ (List.mem_map.mpr ⟨r, hr, rfl⟩))
      have hq : D.live / g < 2 ^ 64 - 1 := by
        have h1 := Nat.div_le_self D.live g
        omega
      have di3 : reg s3.data .rdi = BitVec.ofNat 64 ((D.live + g - 1) / g) := by
        refine (W3.regs (.rdi, .bin .sub .W64 (.bin .sub .W64 (if b0 then .un .trunc .W32 (.reg .rax) else .reg .rax) (.lit 18446744073709551615)) (.ite (.cmp .ult .W64 (.reg .rdx) (.lit 1)) (.lit 1) (.lit 0))) (by simp [toNB])).trans ?_
        have e1 : (if b0 then Sym.un .trunc .W32 (.reg .rax) else .reg .rax).eval (sE s2.data (a.call rt S m0) [] [] [] (Host.addrOf (k + 0)).toBitVec) = BitVec.ofNat 64 (D.live / g) := by
          cases b0
          · exact a2
          · show UnOp.trunc.apply .W32 (reg s2.data .rax) = _
            rw [a2]
            exact trunc32 (Nat.lt_of_le_of_lt (Nat.div_le_self ..) (sz1.elim (·.2.1) fun h ↦ by simp at h))
        show (if b0 then Sym.un .trunc .W32 (.reg .rax) else .reg .rax).eval _ - BitVec.ofNat 64 18446744073709551615 - (if decide (reg s2.data .rdx < BitVec.ofNat 64 1) = true then BitVec.ofNat 64 1 else BitVec.ofNat 64 0) = _
        rw [e1, d2]
        have hmod := Nat.mod_lt D.live hg0
        have hdm := Nat.div_add_mod D.live g
        have hc : decide (BitVec.ofNat 64 (D.live % g) < BitVec.ofNat 64 1) = decide (D.live % g = 0) := by
          refine decide_eq_decide.mpr ?_
          rw [BitVec.lt_def, nat64 (by omega), nat64 (by omega)]; omega
        rw [hc]
        have h1 : ∀ n : Nat, BitVec.ofNat 64 n - BitVec.ofNat 64 18446744073709551615 = BitVec.ofNat 64 (n + 1) := fun n ↦ by
          apply BitVec.eq_of_toNat_eq
          simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
          omega
        rw [h1]
        by_cases h0 : D.live % g = 0
        · have : (D.live + g - 1) / g = D.live / g := by
            rw [Nat.div_eq_of_lt_le] <;> [skip; skip]
            · rw [Nat.mul_comm]; omega
            · rw [Nat.mul_comm, Nat.mul_succ]; omega
          rw [this, decide_eq_true h0]
          show BitVec.ofNat 64 (D.live / g + 1) - BitVec.ofNat 64 1 = _
          apply BitVec.eq_of_toNat_eq
          simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
          omega
        · have : (D.live + g - 1) / g = D.live / g + 1 := by
            rw [Nat.div_eq_of_lt_le] <;> [skip; skip]
            · rw [Nat.mul_comm, Nat.mul_succ]; omega
            · rw [Nat.mul_comm, Nat.mul_succ, Nat.mul_succ]; omega
          rw [this, decide_eq_false h0]
          exact BitVec.sub_zero _
      have A3 : AtL k (a.call rt S m0) lines bl sp pf pv σ (if b then 6962 else 6957) s3 := ⟨p3, W3.stop⟩
      refine (A3.divN hp he sz3 (r := .rsi) (by cases b; exacts [nd64.2, nd32.2]) hg0 a3 (W3.regs (.rdx, .lit 0) (by simp [toNB])) ((k3 _ (by simp)).trans si2)).bind fun s4 ⟨A4, m4, a4, _, r4⟩ ↦ ?_
      have H4 := H3.eff (m' := s4.data) (W := [(0, 16)]) (fun q _ ↦ m4 q) (by decide) A4.toBase
      have cx4 : reg s4.data .rcx = BitVec.ofNat 64 D.live := (r4 _ (by decide) (by decide)).trans ((k3 _ (by simp)).trans cx2)
      have di4 : reg s4.data .rdi = BitVec.ofNat 64 ((D.live + g - 1) / g) := (r4 _ (by decide) (by decide)).trans di3
      have r124 : reg s4.data .r12 = 9600#64 := (r4 _ (by decide) (by decide)).trans ((k3 _ (by simp)).trans ((r2 _ (by decide) (by decide)).trans ((k1 _ (by simp)).trans r12)))
      have r154 : reg s4.data .r15 = (half a (!h)).1 := (r4 _ (by decide) (by decide)).trans ((k3 _ (by simp)).trans ((r2 _ (by decide) (by decide)).trans ((k1 _ (by simp)).trans r15)))
      -- The closure's environment.
      refine A4.toBase.walkS hp he (i := if b then 6963 else 6958) (by rw [A4.pc]; cases b <;> rfl) 0 (w := []) (r := []) (ncRun b) rfl ⟨rfl, rfl⟩ trivial (fun _ h ↦ absurd h List.not_mem_nil) (fun _ h ↦ absurd h List.not_mem_nil) .nil
        (fun _ h ↦ absurd h List.not_mem_nil) trivial trivial trivial trivial trivial fun T hT3 s5 W5 p5 L5 ↦ ?_
      set env := sE s4.data (a.call rt S m0) [] [] [] (Host.addrOf (k + 0)).toBitVec with hEnv
      have f3 : (fL 1728).eval env = BitVec.ofNat 64 D.segments := fl_eval (c := a.call rt S m0) (hDD ▸ H4.dst.2.2)
      have f4 : (fL 984).eval env = BitVec.ofNat 64 (half a (!h)).2 := fl_eval (c := a.call rt S m0) H4.keep.held.table.dst.2
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hT3
      rcases hT3 with rfl | rfl
      · have H5 := H4.eff (walk_eff he A4.run L5 hkb fun _ h ↦ absurd h List.not_mem_nil) (by decide) p5
        have w : ∀ {o : Nat} {v : Sym} {y : Nat}, (0, o + 16, v) ∈ toNC.words → v.eval env = BitVec.ofNat 64 y → y < 2 ^ 64 → FW m0 s5.data o y := fun {o v y} hv he' hy ↦ by
          have := fw_of (c := a.call rt S m0) (W5.wordS (r := 0) hv rfl he')
          rwa [nat64 hy] at this
        have wp : ∀ {o : Nat} {v : Sym} {y : BitVec 64}, (0, o + 16, v) ∈ toNC.words → v.eval env = y → FW m0 s5.data o y.toNat := fun {o v y} hv he' ↦ fw_of (c := a.call rt S m0) (W5.wordS (r := 0) hv rfl he')
        have pz : ∀ o, (Sym.ptr 0 (.ofNat (o + 16))).eval env = lf m0 o := fun o ↦ (ev_ptr0 (c := a.call rt S m0) (o + 16)).trans (lf_eq (a.call rt S m0) o).symm
        have t64 : (D.live + g - 1) / g < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.div_le_self ..) (by omega)
        have g64 : D.m / g < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.div_le_self ..) hm64
        have et : taskN tw ch = (D.live + g - 1) / g := by unfold taskN; rw [hDD]
        refine .done _ ⟨W5.stop, H5, ?_, ?_, wp (v := .reg .r15) (by simp [toNC]) r154,
          ⟨wp (by simp [toNC]) (pz 1976), wp (by simp [toNC]) (pz 1720), wp (by simp [toNC]) (pz 1456), wp (by simp [toNC]) (pz 1248), wp (v := fL 64) (by simp [toNC]) (fl_eval64 (c := a.call rt S m0) H4.keep.held.table.padWords.1),
            w (v := .reg .r12) (by simp [toNC]) r124 (by decide), wp (by simp [toNC]) (pz 1136), wp (by simp [toNC]) (pz 1008), wp (by simp [toNC]) (pz 1464), wp (by simp [toNC]) (pz 1032)⟩,
          ⟨wp (by simp [toNC]) (pz 23), wp (by simp [toNC]) (pz 1456), wp (by simp [toNC]) (pz 1856), wp (by simp [toNC]) (pz 23), wp (by simp [toNC]) (pz 1984)⟩,
          W5.regs (.rbx, .lit 14411518807585587) (by simp [toNC]), ?_⟩
        · rw [et]; exact ⟨w (v := .reg .rdi) (by simp [toNC]) di4 t64, w (v := .reg .rdi) (by simp [toNC]) di4 t64⟩
        · rw [hDD]; exact ⟨w (v := .reg .rax) (by simp [toNC]) a4 g64, w (v := .reg .rax) (by simp [toNC]) a4 g64⟩
        · rw [hDD]; exact (W5.regs (.r13, fL 1728) (by simp [toNC])).trans f3
      · have hc : (!decide (dstW.eval env < (fL 984).eval env) && !decide (dstW.eval env = (fL 984).eval env)) = true := W5.conds (dstC, true) (by simp)
        have e1 : dstW.eval env = BitVec.ofNat 64 (D.live * D.segments * 4800) := by
          show reg s4.data .rcx * (fL 1728).eval env * BitVec.ofNat 64 4800 = _
          rw [cx4, f3, ← BitVec.ofNat_mul, ← BitVec.ofNat_mul]
        rw [e1, f4, Bool.and_eq_true, Bool.not_eq_true', Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_false_iff_not, BitVec.lt_def, ← BitVec.toNat_inj, nat64 (by omega), nat64 (by omega)] at hc
        omega
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hT2
    exact hT2.elim (main2 true) (main2 false)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hT1
  rcases hT1 with e | e | rfl
  · exact main true e
  · exact main false e
  · have hc : decide ((fL 1456).eval (sE st.data (a.call rt S m0) [] [] [] (Host.addrOf (k + 0)).toBitVec) &&& (fL 1456).eval (sE st.data (a.call rt S m0) [] [] [] (Host.addrOf (k + 0)).toBitVec) = 0#64) = true := W1.conds (tzC 1456, true) (by simp)
    rw [f2, BitVec.and_self, decide_eq_true_eq] at hc
    have := congrArg BitVec.toNat hc
    rw [nat64 (by omega)] at this
    exact absurd this (Nat.pos_iff_ne_zero.mp hg0)

end

end

#guard_axioms FoldC.tasks

end ProverX64V3Clmul.KeccakGkr.ProveLayer.Round
