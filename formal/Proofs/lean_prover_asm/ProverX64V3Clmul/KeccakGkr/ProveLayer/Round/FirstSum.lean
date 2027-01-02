module

public import ProverX64V3Clmul.KeccakGkr.ProveLayer.Round.FirstRun
public import ProverX64V3Clmul.KeccakGkr.ProveLayer.Round.FirstSumWalk
public import ProverX64V3Clmul.KeccakGkr.ProveLayer.Round.SlotSum
import ProverX64V3Clmul.Pool.FillEq.Task
import ProverAsm.Heavy

/-!
# The sums of the first table's slots (x86-64)

- `firstK`, `FirstL.eff`: the objects that the code from the dispatch to round `4` keeps, and the facts after a stretch of it;
- `FsI`: the first `j` slots are added up, and their buffers are freed, over any other blocks of the run;
- `FsI.turn`: one more slot; `FsI.all`: all of them;
- `TabledCut.sums`: from `5327` to `FirstSummed` (`5465`): the model's sums of the groups that have a row are at `11456`, and the slots are freed.
-/

namespace ProverX64V3Clmul.KeccakGkr.ProveLayer.Round

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime hiding Disp eq_add_of_inRange line_pos
open ProverAsm.Statement.TranscriptTier (Region VecHdr InRegions)
open ProverAsm.Model.KeccakGkr.Stage (LayerState)
open ProverAsm.Model.KeccakGkr.Layer
open ProverAsm.Model.KeccakGkr.Callees
open ToRound
open ProverX64V3Clmul.DispKit hiding eq_add_of_inRange inRange_of_lt
open ProverX64V3Clmul.KeccakGkr.Prove (drive eq_add_of_inRange inRange_of_lt)
open ProverX64V3Clmul.KeccakGkr.ProverProveLayer
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Prover.KeccakGkr
open ProverX64V3Clmul.KeccakGkr.Rows (lf LayerArgs)

set_option Elab.async false

@[expose] public section

/-- The objects whose bytes the facts before round `4` speak of. -/
abbrev firstK (a : LayerArgs) (P : Ptrs3) (cw eb : BitVec 64) : List Region := firstBl a P cw eb ++ [(a.table.1, 8 * a.table.2), (a.pads.1, 8 * a.pads.2)]

/-- What the sums' code writes of the frame. -/
abbrev fsW : List (Nat × Nat) := [(0, 16), (48, 56), (80, 88), (2448, 3024), (3024, 3600), (5328, 5912), (11472, 12624)]

/-- **What each step of a turn keeps**: the bytes, the end of the slots, the slot in R15. -/
structure FsM [Kraken.Labels] (c : LCall) (K0 : List Region) (T : Nat) (sl : BitVec 64) (d : DataMem) (j : Nat) (m : MachineData) : Prop where
  eff : Eff c ((sl, 640 * T) :: K0) fsW d m.dmem
  last : FW c.m0 m 64 (sl + BitVec.ofNat 64 (640 * T)).toNat
  r15 : reg m .r15 = sl + BitVec.ofNat 64 (640 * j)

/-- **The first `j` slots are added up**, from the memory `d` at `5327`: their sums are at `2432`, the buffers of the others are still the run's. Conditions not shown together. -/
structure FsI [Host] (c : LCall) (bl0 K0 : List Region) (g T : Nat) (lines : Nat → BitVec 64 × Nat) (sp : Sponge) (pf : List UInt8) (pv : VecHdr) (sl : BitVec 64) (v : Nat → Option SumsW) (bf : Nat → BitVec 64) (d : DataMem) (j : Nat)
    (σ : RtState) (m : MachineData) : Prop extends FsM c K0 T sl d j m where
  pt : Base c lines (bufL g v bf T j ++ (sl, 640 * T) :: bl0) sp pf pv σ 16 m
  sums : SumsF c.m0 m.dmem 2432 (accS v j)
  rax : reg m .rax = addrOf "memcpy"
  r13 : reg m .r13 = lf c.m0 2432

/-- **The slots are added up and freed** (`5465`): the sums of the groups that have a row are at `11456`. Conditions not shown together. -/
structure FirstSummed [Host] (rt : Runtime) (S : Nat) (a : LayerArgs) (d : Nat) (m0 : MachineData) (lines : Nat → BitVec 64 × Nat) (P : Ptrs3) (x : LayerState) (padsW : Array WRow) (sp : Sponge)
    (pf : List UInt8) (pv : VecHdr) (σ : RtState) (cw eb : BitVec 64) (s : SumsW) (m : MachineData) : Prop where
  pt : Base (a.call rt S m0) lines (firstBl a P cw eb) sp pf pv σ 16 m
  keep : FirstL a m0 P x padsW cw eb m
  sums : SumsF m0 m.dmem 11456 s
  rows : RowsAt m.dmem (half a false).1 (firstRows a d x) (firstL a).len

end

public section

section
variable [Kraken.Labels] {rt : Runtime} {S d : Nat} {a : LayerArgs} {m0 m m' : MachineData} {P : Ptrs3} {x : LayerState} {padsW : Array WRow} {cw eb : BitVec 64} {bl : List Region} {W : List (Nat × Nat)}

theorem firstK_kept (hs : ∀ b ∈ firstBl a P cw eb, b ∈ bl) : ∀ b ∈ firstK a P cw eb, KeptB (a.call rt S m0) bl b := fun b hb ↦ (List.mem_append.mp hb).imp (hs b) scratch_rs

/-- **The facts after a stretch** that keeps the objects and writes none of their words. -/
theorem FirstL.eff (H : FirstL a m0 P x padsW cw eb m) (E : Eff (a.call rt S m0) (firstK a P cw eb) W m.dmem m'.dmem) (hW : offR firstR W = true) : FirstL a m0 P x padsW cw eb m' :=
  H.congr (E.fr hW) (E.bls fun _ hb ↦ List.mem_append_left _ hb) fun q hq ↦ E.blk (b := (a.pads.1, 8 * a.pads.2)) (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))) q (by
    show InRange a.pads.1 (8 * a.pads.2) q
    rw [H.sizes.2]; exact hq)

/-- The first table's rows are in the scratch's first half. -/
theorem first_room (N : Nums (a.call rt S m0) (ProverAsm.Model.KeccakGkr.Stage.packLog a.steps) d) : (firstL a).len ≤ nRows a := by
  obtain ⟨z1, z2, -, -, -⟩ := first_sizes N.low N.written
  have hm : (firstL a).len = 2 * (firstL a).live := rfl
  omega

/-- The rows after such a stretch. -/
theorem first_rows {n : Nat} {A : Array WRow} (hz : a.table.2 = 7200 * nRows a) (hn : n ≤ nRows a) (E : Eff (a.call rt S m0) (firstK a P cw eb) W m.dmem m'.dmem) (h : RowsAt m.dmem (half a false).1 A n) : RowsAt m'.dmem (half a false).1 A n :=
  rowsSame (E.blk (b := (a.table.1, 8 * a.table.2)) (List.mem_append_right _ (List.mem_cons_self ..))) h fun u hu ↦ inRange_of_lt _ (show u < 8 * a.table.2 by omega)

end

section
variable [Host] {k Sl g T : Nat} {c : LCall} {bl0 K0 : List Region} {lines : Nat → BitVec 64 × Nat} {sp : Sponge} {pf : List UInt8} {pv : VecHdr} {σ : RtState} {sl : BitVec 64} {v : Nat → Option SumsW} {bf : Nat → BitVec 64}
  {d : DataMem} {j : Nat} {m m' : MachineData} {st : MachineState}

theorem FsM.step (M : FsM c K0 T sl d j m) {W : List (Nat × Nat)} (E1 : Eff c ((sl, 640 * T) :: K0) W m.dmem m'.dmem) (h1 : subW W fsW = true) (h2 : offR [(64, 72)] W = true) (h4 : reg m' .r15 = reg m .r15) : FsM c K0 T sl d j m' :=
  ⟨M.eff.trans (E1.mono (fun _ h ↦ h) h1), fwSame (E1.fr h2) (by decide) M.last, h4.trans M.r15⟩

theorem fs_kept {bl : List Region} (h0 : ∀ b ∈ K0, KeptB c bl0 b) (h : ∀ b ∈ (sl, 640 * T) :: bl0, b ∈ bl) : ∀ b ∈ (sl, 640 * T) :: K0, KeptB c bl b := fun b hb ↦ by
  rcases List.mem_cons.mp hb with rfl | hb
  · exact .inl (h _ (List.mem_cons_self ..))
  · exact (h0 b hb).imp_left fun h' ↦ h b (List.mem_cons_of_mem _ h')

/-- The next slot or the end (`5356`), with the new sums at `2432`. -/
theorem FsM.next (hp : NativeRustcX64.Placed ProverProveLayer.code k) (he : LEntry c) (h0 : ∀ b ∈ K0, KeptB c bl0 b) (hT : 640 * T < 2 ^ 63) (hj : j < T)
    (H : AtL k c lines (bufL g v bf T (j + 1) ++ (sl, 640 * T) :: bl0) sp pf pv σ 5356 st) (M : FsM c K0 T sl d j st.data) (hs : SumsF c.m0 st.data.dmem 2432 (accS v (j + 1))) (rbx : reg st.data .rbx = addrOf "memcpy")
    (r13 : reg st.data .r13 = lf c.m0 2432) :
    Eventually (step1 Host.exe) (fun st' ↦ st'.pc = Host.addrOf (k + if j + 1 = T then 5454 else 5361) ∧ FsI c bl0 K0 g T lines sp pf pv sl v bf d (j + 1) σ st'.data) st := by
  have nx : BitVec.ofNat 64 640 + reg st.data .r15 = sl + BitVec.ofNat 64 (640 * (j + 1)) := by
    rw [M.r15, BitVec.add_comm, Prove.add_add_ofNat]; exact congrArg (sl + BitVec.ofNat 64 ·) (by omega)
  refine H.toBase.walkS hp he H.pc 0 (fx := []) (w := []) (r := []) xjRun rfl ⟨rfl, rfl⟩ trivial (fun _ h ↦ absurd h List.not_mem_nil) (fun _ h ↦ absurd h List.not_mem_nil) .nil
    (fun _ h ↦ absurd h List.not_mem_nil) ⟨rbx, trivial⟩ trivial trivial trivial trivial fun T' hTm s3 W3 p3 L3 ↦ ?_
  have cv : xlC.eval (sE st.data c [] [] [] (Host.addrOf (k + 0)).toBitVec) = decide (j + 1 = T) := by
    show decide (BitVec.ofNat 64 640 + reg st.data .r15 = (fL 64).eval _) = _
    rw [nx, show (fL 64).eval (sE st.data c [] [] [] (Host.addrOf (k + 0)).toBitVec) = _ from fl_eval64 M.last]
    refine decide_eq_decide.mpr ⟨fun h ↦ ?_, fun h ↦ by rw [h]⟩
    have h := congrArg BitVec.toNat (BitVec.add_right_inj sl |>.mp h)
    rw [nat64 (by omega), nat64 (by omega)] at h
    omega
  have fin : ∀ b, T' = toXJ b → decide (j + 1 = T) = b ∧ FsI c bl0 K0 g T lines sp pf pv sl v bf d (j + 1) σ s3.data ∧ s3.pc = Host.addrOf (k + if b then 5454 else 5361) := by
    rintro b rfl
    have e3 : Eff c ((sl, 640 * T) :: K0) [(0, 16)] st.data.dmem s3.data.dmem := walk_eff he H.run L3 (fs_kept h0 fun b hb ↦ List.mem_append_right _ hb) fun _ h ↦ absurd h List.not_mem_nil
    have q1 := W3.conds (xlC, b) (by simp [toXJ])
    have q2 := W3.regs (.rax, .label "memcpy") (by simp [toXJ])
    have q3 := W3.regs (.r13, .reg .r13) (by simp [toXJ, keepRs])
    have q4 := W3.regs (.r15, .bin .add .W64 (.lit 640) (.reg .r15)) (by simp [toXJ])
    exact ⟨cv.symm.trans q1, ⟨⟨M.eff.trans (e3.mono (fun _ h ↦ h) (by decide)), fwSame (e3.fr (R := [(64, 72)]) (by decide)) (by decide) M.last, q4.trans nx⟩, p3, SumsF.keep hs e3 (by decide), q2, q3.trans r13⟩, W3.stop⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hTm
  rcases hTm with hb | hb
  · obtain ⟨f1, f2, f3⟩ := fin true hb
    exact .done _ ⟨by rw [ite_eq_left (of_decide_eq_true f1)]; exact f3, f2⟩
  · obtain ⟨f1, f2, f3⟩ := fin false hb
    exact .done _ ⟨by rw [ite_eq_right (of_decide_eq_false f1)]; exact f3, f2⟩

/-- **The end of a turn** (`5351`): the new sums go back to `2432`, and the next slot or the end. -/
theorem FsM.finish (L : Lib c Sl) (hp : NativeRustcX64.Placed ProverProveLayer.code k) (he : LEntry c) (h0 : ∀ b ∈ K0, KeptB c bl0 b) (hT : 640 * T < 2 ^ 63) (hj : j < T)
    (H : AtL k c lines (bufL g v bf T (j + 1) ++ (sl, 640 * T) :: bl0) sp pf pv σ 5351 st) (M : FsM c K0 T sl d j st.data) (hs : SumsF c.m0 st.data.dmem 3008 (accS v (j + 1))) (rbx : reg st.data .rbx = addrOf "memcpy")
    (r12 : reg st.data .r12 = lf c.m0 3008) (r13 : reg st.data .r13 = lf c.m0 2432) :
    Eventually (step1 Host.exe) (fun st' ↦ st'.pc = Host.addrOf (k + if j + 1 = T then 5454 else 5361) ∧ FsI c bl0 K0 g T lines sp pf pv sl v bf d (j + 1) σ st'.data) st := by
  have hKb : ∀ b ∈ (sl, 640 * T) :: K0, KeptB c (bufL g v bf T (j + 1) ++ (sl, 640 * T) :: bl0) b := fs_kept h0 fun b hb ↦ List.mem_append_right _ hb
  refine H.toBase.walkS hp he H.pc 5356 (fx := []) (w := []) (r := []) xiRun rfl ⟨rfl, rfl⟩ trivial (fun _ h ↦ absurd h List.not_mem_nil) (fun _ h ↦ absurd h List.not_mem_nil) .nil
    (fun _ h ↦ absurd h List.not_mem_nil) ⟨rbx, trivial⟩ trivial trivial trivial trivial fun T' hTm s1 W p1 L1 ↦ ?_
  obtain rfl := List.mem_singleton.mp hTm
  have E1 : Eff c ((sl, 640 * T) :: K0) [(0, 16)] st.data.dmem s1.data.dmem := walk_eff he H.run L1 hKb fun _ h ↦ absurd h List.not_mem_nil
  have q1 := W.regs (.rbx, .label "memcpy") (by simp [toXI, toCq])
  have q2 := W.regs (.r15, .reg .r15) (by simp [toXI, toCq, keepRs])
  have q3 := W.regs (.r13, .reg .r13) (by simp [toXI, toCq, keepRs])
  have q4 := W.regs (.rdi, .reg .r13) (by simp [toXI, toCq])
  have q5 := W.regs (.rsi, .reg .r12) (by simp [toXI, toCq])
  have q6 := W.regs (.rdx, .lit 576) (by simp [toXI, toCq])
  have M1 := M.step E1 (by decide) (by decide) q2
  refine sum_copyF L he W.reach ⟨p1, W.stop.1, W.stop.2⟩ hKb (od := 2432) (o := 3008) (n := 576) (q4.trans r13) (q5.trans r12) q6 (by decide) (by decide) (by decide) (by decide) fun s2 A2 h2 E2 c2 ↦ ?_
  exact (M1.step E2 (by decide) (by decide) (h2 .r15 rfl)).next hp he h0 hT hj A2 ((SumsF.keep hs E1 (by decide)).move c2) ((h2 .rbx rfl).trans q1) ((h2 .r13 rfl).trans (q3.trans r13))

/-- The two copies are added (`5395`). -/
theorem FsM.xor (L : Lib c Sl) (hp : NativeRustcX64.Placed ProverProveLayer.code k) (he : LEntry c) (h0 : ∀ b ∈ K0, KeptB c bl0 b) (hT : 640 * T < 2 ^ 63) (hj : j < T)
    (H : AtL k c lines (bufL g v bf T (j + 1) ++ (sl, 640 * T) :: bl0) sp pf pv σ 5395 st) (M : FsM c K0 T sl d j st.data) {s : SumsW} (hv : v j = some s)
    (hs : SumsF c.m0 st.data.dmem 11456 (accS v j)) (ht : SumsF c.m0 st.data.dmem 12032 s) (rbx : reg st.data .rbx = addrOf "memcpy") (r13 : reg st.data .r13 = lf c.m0 2432) (r14 : reg st.data .r14 = lf c.m0 11456) :
    Eventually (step1 Host.exe) (fun st' ↦ st'.pc = Host.addrOf (k + if j + 1 = T then 5454 else 5361) ∧ FsI c bl0 K0 g T lines sp pf pv sl v bf d (j + 1) σ st'.data) st := by
  have hKb : ∀ b ∈ (sl, 640 * T) :: K0, KeptB c (bufL g v bf T (j + 1) ++ (sl, 640 * T) :: bl0) b := fs_kept h0 fun b hb ↦ List.mem_append_right _ hb
  have no : ∀ {α : Prop} {b : Region}, b ∈ ([] : List Region) → α := fun h ↦ absurd h List.not_mem_nil
  refine H.toBase.walkS hp he H.pc 5351 (fx := []) (w := []) (r := []) xhRun rfl ⟨rfl, rfl⟩ trivial (fun _ h ↦ no h) (fun _ h ↦ no h) .nil (fun _ h ↦ no h) ⟨rbx, trivial⟩ trivial trivial trivial trivial fun T' hTm s1 W1 p1 L1 ↦ ?_
  obtain rfl := List.mem_singleton.mp hTm
  have E1 : Eff c ((sl, 640 * T) :: K0) [(0, 16), (11472, 12048)] st.data.dmem s1.data.dmem := walk_eff he H.run L1 hKb fun _ h ↦ no h
  have q1 := W1.regs (.rbx, .label "memcpy") (by simp [toXH, toCq])
  have q2 := W1.regs (.r15, .reg .r15) (by simp [toXH, toCq, keepRs])
  have q3 := (W1.regs (.r13, .reg .r13) (by simp [toXH, toCq, keepRs])).trans r13
  have q4 := (W1.regs (.r12, .ptr 0 3024) (by simp [toXH, toCq])).trans ((ev_ptr0 (c := c) 3024).trans (lf_eq c 3008).symm)
  have q5 := (W1.regs (.rdi, .ptr 0 3024) (by simp [toXH, toCq])).trans ((ev_ptr0 (c := c) 3024).trans (lf_eq c 3008).symm)
  have q6 := (W1.regs (.rsi, .reg .r14) (by simp [toXH, toCq])).trans r14
  have q7 := W1.regs (.rdx, .lit 576) (by simp [toXH, toCq])
  have M1 := M.step E1 (by decide) (by decide) q2
  have hx : SumsF c.m0 s1.data.dmem 11456 (accS v (j + 1)) := fun n hn ↦ by
    have l1 := ProverX64V3Clmul.Pool.FillEq.WordAt.lt64 (hs n hn)
    have l2 := ProverX64V3Clmul.Pool.FillEq.WordAt.lt64 (ht n hn)
    have e : ∀ o, o + 16 + 8 * n = o + 8 * n + 16 := fun o ↦ by omega
    have k1 : (Sym.load 0 (11472 + 8 * n) 8).eval (sE st.data c [] [] [] (Host.addrOf (k + 5351)).toBitVec) = BitVec.ofNat 64 (accS v j ⟨n / 9 % 8, Nat.mod_lt _ (by decide)⟩ (n % 9)) := by
      rw [show 11472 + 8 * n = 11456 + 8 * n + 16 from e 11456]; exact fl_eval (hs n hn)
    have k2 : (Sym.load 0 (12048 + 8 * n) 8).eval (sE st.data c [] [] [] (Host.addrOf (k + 5351)).toBitVec) = BitVec.ofNat 64 (s ⟨n / 9 % 8, Nat.mod_lt _ (by decide)⟩ (n % 9)) := by
      rw [show 12048 + 8 * n = 12032 + 8 * n + 16 from e 12032]; exact fl_eval (ht n hn)
    have hw := W1.wordS (r := 0) (o := 11472 + 8 * n) (v := .bin .xor .W64 (.load 0 (11472 + 8 * n) 8) (.load 0 (12048 + 8 * n) 8)) (b := c.l)
      (y := BitVec.ofNat 64 (accS v j ⟨n / 9 % 8, Nat.mod_lt _ (by decide)⟩ (n % 9) ^^^ s ⟨n / 9 % 8, Nat.mod_lt _ (by decide)⟩ (n % 9))) (by simp only [toXH, toCq]; exact List.mem_map.mpr ⟨n, List.mem_range.mpr hn, rfl⟩) rfl (by
        show BinOp.apply .xor .W64 ((Sym.load 0 (11472 + 8 * n) 8).eval _) ((Sym.load 0 (12048 + 8 * n) 8).eval _) = _
        rw [k1, k2]
        simp only [BinOp.apply, low_W64, ext_W64]
        rw [← BitVec.ofNat_xor])
    rw [nat64 (Nat.xor_lt_two_pow l1 l2), show 11472 + 8 * n = 11456 + 8 * n + 16 from e 11456] at hw
    rw [accS_succ, hv]
    exact fw_of hw
  refine sum_copyF L he W1.reach ⟨p1, W1.stop.1, W1.stop.2⟩ hKb (od := 3008) (o := 11456) (n := 576) q5 q6 q7 (by decide) (by decide) (by decide) (by decide) fun s2 A2 h2 E2 c2 ↦ ?_
  exact (M1.step E2 (by decide) (by decide) (h2 .r15 rfl)).finish L hp he h0 hT hj A2 (hx.move c2) ((h2 .rbx rfl).trans q1) ((h2 .r12 rfl).trans q4) ((h2 .r13 rfl).trans q3)

/-- **The copied slot's sums are added** (`5385`): in three copies, to the sums at `3008`. -/
theorem FsM.add (L : Lib c Sl) (hp : NativeRustcX64.Placed ProverProveLayer.code k) (he : LEntry c) (h0 : ∀ b ∈ K0, KeptB c bl0 b) (hT : 640 * T < 2 ^ 63) (hj : j < T)
    (H : AtL k c lines (bufL g v bf T (j + 1) ++ (sl, 640 * T) :: bl0) sp pf pv σ 5385 st) (M : FsM c K0 T sl d j st.data) {s : SumsW} (hv : v j = some s)
    (hs : SumsF c.m0 st.data.dmem 2432 (accS v j)) (ht : SumsF c.m0 st.data.dmem 5320 s) (rbx : reg st.data .rbx = addrOf "memcpy") (r13 : reg st.data .r13 = lf c.m0 2432) :
    Eventually (step1 Host.exe) (fun st' ↦ st'.pc = Host.addrOf (k + if j + 1 = T then 5454 else 5361) ∧ FsI c bl0 K0 g T lines sp pf pv sl v bf d (j + 1) σ st'.data) st := by
  have hKb : ∀ b ∈ (sl, 640 * T) :: K0, KeptB c (bufL g v bf T (j + 1) ++ (sl, 640 * T) :: bl0) b := fs_kept h0 fun b hb ↦ List.mem_append_right _ hb
  have no : ∀ {α : Prop} {b : Region}, b ∈ ([] : List Region) → α := fun h ↦ absurd h List.not_mem_nil
  refine H.toBase.walkS hp he H.pc 5391 (fx := []) (w := []) (r := []) xeRun rfl ⟨rfl, rfl⟩ trivial (fun _ h ↦ no h) (fun _ h ↦ no h) .nil (fun _ h ↦ no h) ⟨rbx, trivial⟩ trivial trivial trivial trivial fun T' hTm s1 W1 p1 L1 ↦ ?_
  obtain rfl := List.mem_singleton.mp hTm
  have E1 : Eff c ((sl, 640 * T) :: K0) [(0, 16)] st.data.dmem s1.data.dmem := walk_eff he H.run L1 hKb fun _ h ↦ no h
  have q1 := W1.regs (.rbx, .label "memcpy") (by simp [toXE, toCq])
  have q2 := W1.regs (.r15, .reg .r15) (by simp [toXE, toCq, keepRs])
  have q3 := (W1.regs (.r13, .reg .r13) (by simp [toXE, toCq, keepRs])).trans r13
  have q4 := (W1.regs (.r14, .ptr 0 11472) (by simp [toXE, toCq])).trans ((ev_ptr0 (c := c) 11472).trans (lf_eq c 11456).symm)
  have q5 := (W1.regs (.rdi, .ptr 0 11472) (by simp [toXE, toCq])).trans ((ev_ptr0 (c := c) 11472).trans (lf_eq c 11456).symm)
  have q6 := (W1.regs (.rsi, .reg .r13) (by simp [toXE, toCq])).trans r13
  have q7 := W1.regs (.rdx, .lit 576) (by simp [toXE, toCq])
  have M1 := M.step E1 (by decide) (by decide) q2
  have s1' := SumsF.keep hs E1 (by decide)
  have t1' := SumsF.keep ht E1 (by decide)
  refine sum_copyF L he W1.reach ⟨p1, W1.stop.1, W1.stop.2⟩ hKb (od := 11456) (o := 2432) (n := 576) q5 q6 q7 (by decide) (by decide) (by decide) (by decide) fun s2 A2 h2 E2 c2 ↦ ?_
  have M2 := M1.step E2 (by decide) (by decide) (h2 .r15 rfl)
  have s2' := s1'.move c2
  have t2' := SumsF.keep t1' E2 (by decide)
  refine A2.toBase.walkS hp he A2.pc 5395 (fx := []) (w := []) (r := []) xgRun rfl ⟨rfl, rfl⟩ trivial (fun _ h ↦ no h) (fun _ h ↦ no h) .nil (fun _ h ↦ no h) ⟨(h2 .rbx rfl).trans q1, trivial⟩ trivial trivial trivial trivial fun T' hTm s3 W3 p3 L3 ↦ ?_
  obtain rfl := List.mem_singleton.mp hTm
  have E3 : Eff c ((sl, 640 * T) :: K0) [(0, 16)] s2.data.dmem s3.data.dmem := walk_eff he A2.run L3 hKb fun _ h ↦ no h
  have u1 := W3.regs (.rbx, .label "memcpy") (by simp [toXG, toCq])
  have u2 := W3.regs (.r15, .reg .r15) (by simp [toXG, toCq, keepRs])
  have u3 := (W3.regs (.r13, .reg .r13) (by simp [toXG, toCq, keepRs])).trans ((h2 .r13 rfl).trans q3)
  have u4 := (W3.regs (.r14, .reg .r14) (by simp [toXG, toCq, keepRs])).trans ((h2 .r14 rfl).trans q4)
  have u5 := (W3.regs (.rdi, .ptr 0 12048) (by simp [toXG, toCq])).trans ((ev_ptr0 (c := c) 12048).trans (lf_eq c 12032).symm)
  have u6 := (W3.regs (.rsi, .ptr 0 5336) (by simp [toXG, toCq])).trans ((ev_ptr0 (c := c) 5336).trans (lf_eq c 5320).symm)
  have u7 := W3.regs (.rdx, .lit 576) (by simp [toXG, toCq])
  have M3 := M2.step E3 (by decide) (by decide) u2
  have s3' := SumsF.keep s2' E3 (by decide)
  have t3' := SumsF.keep t2' E3 (by decide)
  refine sum_copyF L he W3.reach ⟨p3, W3.stop.1, W3.stop.2⟩ hKb (od := 12032) (o := 5320) (n := 576) u5 u6 u7 (by decide) (by decide) (by decide) (by decide) fun s4 A4 h4 E4 c4 ↦ ?_
  exact (M3.step E4 (by decide) (by decide) (h4 .r15 rfl)).xor L hp he h0 hT hj A4 hv (SumsF.keep s3' E4 (by decide)) (t3'.move c4) ((h4 .rbx rfl).trans u1) ((h4 .r13 rfl).trans u3) ((h4 .r14 rfl).trans u4)

/-- **One slot** (`5361`). -/
theorem FsI.turn (L : Lib c Sl) (hp : NativeRustcX64.Placed ProverProveLayer.code k) (he : LEntry c) (h0 : ∀ b ∈ K0, KeptB c bl0 b) (hT : 640 * T < 2 ^ 63) (hg : 0 < g) (hg4 : g ≤ 4) (hj : j < T)
    (hsl : FirstSlot g sl v bf j d) (H : FsI c bl0 K0 g T lines sp pf pv sl v bf d j σ st.data) (hpc : st.pc = Host.addrOf (k + 5361)) :
    Eventually (step1 Host.exe) (fun st' ↦ st'.pc = Host.addrOf (k + if j + 1 = T then 5454 else 5361) ∧ ∃ σ', FsI c bl0 K0 g T lines sp pf pv sl v bf d (j + 1) σ' st'.data) st := by
  have no : ∀ {α : Prop} {b : Region}, b ∈ ([] : List Region) → α := fun h ↦ absurd h List.not_mem_nil
  have hKb : ∀ b ∈ (sl, 640 * T) :: K0, KeptB c (bufL g v bf T j ++ (sl, 640 * T) :: bl0) b := fs_kept h0 fun b hb ↦ List.mem_append_right _ hb
  have hsK : KeptB c (bufL g v bf T j ++ (sl, 640 * T) :: bl0) (sl, 640 * T) := .inl (List.mem_append_right _ (List.mem_cons_self ..))
  have M : FsM c K0 T sl d j st.data := H.toFsM
  have hR1 : Reg1 c.dc st.data (sl + BitVec.ofNat 64 (640 * j), 640) := hsK.sub he H.pt.run H.pt.rsp H.pt.df (by decide) (by show 640 * j + 640 ≤ 640 * T; omega)
  refine H.pt.walkS hp he hpc 5372 (fx := []) (w := []) (r := [(sl + BitVec.ofNat 64 (640 * j), 640)]) xcRun rfl ⟨rfl, rfl⟩ ⟨rfl, trivial⟩ (fun _ h ↦ no h) (fun b hb ↦ List.mem_singleton.mp hb ▸ hR1) .nil (fun _ h ↦ no h)
    ⟨H.rax, trivial⟩ ⟨?_, trivial⟩ trivial trivial trivial fun T' hTm s1 W1 p1 L1 ↦ ?_
  · show reg st.data .r15 = Env.base _ 1 + BitVec.ofInt 64 0
    rw [H.r15, Env.base_eq (b := sl + BitVec.ofNat 64 (640 * j)) (n := 640) rfl]
    exact (BitVec.add_zero _).symm
  obtain rfl := List.mem_singleton.mp hTm
  have E1 : Eff c ((sl, 640 * T) :: K0) [(0, 16), (48, 56)] st.data.dmem s1.data.dmem := walk_eff he H.pt.run L1 hKb fun _ h ↦ no h
  have q2 := W1.regs (.r15, .reg .r15) (by simp [toXC, toCq, keepRs])
  have q3 := W1.regs (.r13, .load 1 0 8) (by simp [toXC, toCq])
  have q4 := W1.regs (.r12, .load 1 24 8) (by simp [toXC, toCq])
  have q8 := (W1.regs (.r14, .reg .r13) (by simp [toXC, toCq])).trans H.r13
  have q5 := (W1.regs (.rdi, .ptr 0 5328) (by simp [toXC, toCq])).trans ((ev_ptr0 (c := c) 5328).trans (lf_eq c 5312).symm)
  have q6 : reg s1.data .rsi = sl + BitVec.ofNat 64 (640 * j + 40) := (W1.regs (.rsi, .bin .add .W64 (.reg .r15) (.lit 40)) (by simp [toXC, toCq])).trans (by
    show reg st.data .r15 + BitVec.ofNat 64 40 = _
    rw [H.r15, Prove.add_add_ofNat])
  have q7 := W1.regs (.rdx, .lit 584) (by simp [toXC, toCq])
  have hb1 : (sE st.data c [] [] [(sl + BitVec.ofNat 64 (640 * j), 640)] (Host.addrOf (k + 5372)).toBitVec).base 1 = sl + BitVec.ofNat 64 (640 * j) := Env.base_eq (n := 640) rfl
  have M1 := M.step E1 (by decide) (by decide) q2
  have hSl : Same (InRange sl (640 * T)) d st.data.dmem := H.eff.blk (b := (sl, 640 * T)) (List.mem_cons_self ..)
  have hSl1 : Same (InRange sl (640 * T)) d s1.data.dmem := M1.eff.blk (b := (sl, 640 * T)) (List.mem_cons_self ..)
  have hwd : ∀ {u x : Nat}, u + 8 ≤ 640 → WordAt d (sl + BitVec.ofNat 64 (640 * j + u)) 8 x → (Sym.load 1 u 8).eval (sE st.data c [] [] [(sl + BitVec.ofNat 64 (640 * j), 640)] (Host.addrOf (k + 5372)).toBitVec) = BitVec.ofNat 64 x := fun {u x} hu hx ↦
    ProverX64V3Clmul.Trace.eval_load (r := 1) (off := u) (by
      rw [hb1, Prove.add_add_ofNat]
      exact wordSame hSl hx fun t ht ↦ by rw [Prove.add_add_ofNat]; exact inRange_of_lt _ (by omega))
  have hR2 : Reg1 c.dc s1.data (sl + BitVec.ofNat 64 (640 * j + 40), 584) := hsK.sub he p1.run p1.rsp p1.df (by decide) (by show 640 * j + 40 + 584 ≤ 640 * T; omega)
  refine sum_copy L he W1.reach ⟨p1, W1.stop.1, W1.stop.2⟩ hKb (od := 5312) (n := 584) q5 q6 q7 (by decide) (by decide) hR2.2.1 hR2.2.2.1 (fun q h1 h2 ↦ ?_) fun s2 A2 h2 E2 c2 ↦ ?_
  · obtain ⟨u, hu, rfl⟩ := eq_add_of_inRange h1
    exact hR2.2.2.2 _ h2 (by rw [lf_eq, Prove.add_add_ofNat]; exact inRange_of_lt _ (by omega))
  have M2 := M1.step E2 (by decide) (by decide) (h2 .r15 rfl)
  have a2 := (SumsF.keep (SumsF.keep H.sums E1 (by decide)) E2 (by decide))
  have r13 := (h2 .r13 rfl).trans q3
  have r12 := (h2 .r12 rfl).trans q4
  have r14 := (h2 .r14 rfl).trans q8
  refine A2.toBase.walkS hp he A2.pc 5385 (fx := [.got "free", .got "memcpy"]) (w := []) (r := []) xdRun rfl ⟨rfl, rfl⟩ trivial (fun _ h ↦ no h) (fun _ h ↦ no h) .nil (fun _ h ↦ no h) trivial trivial trivial trivial trivial fun T' hTm s3 W3 p3 L3 ↦ ?_
  have c1 : ∀ b, (xeC, b) ∈ T'.conds → decide (reg s2.data .r13 = BitVec.ofNat 64 18446744073709551615) = b := fun b hb ↦ W3.conds (xeC, b) hb
  have c0 : ∀ b, (xcC, b) ∈ T'.conds → decide (reg s2.data .r13 &&& reg s2.data .r13 = BitVec.ofNat 64 0) = b := fun b hb ↦ W3.conds (xcC, b) hb
  have c3 : ∀ b, (x0C, b) ∈ T'.conds → decide (reg s2.data .r12 &&& reg s2.data .r12 = BitVec.ofNat 64 0) = b := fun b hb ↦ W3.conds (x0C, b) hb
  cases hv : v j with
  | none =>
    have e13 : reg s2.data .r13 = BitVec.ofNat 64 18446744073709551615 := r13.trans (hwd (u := 0) (by decide) (hsl.1 hv))
    simp only [toXD, List.mem_cons, List.not_mem_nil, or_false] at hTm
    rcases hTm with e | e | e | e
    rotate_left
    · subst e; have := c1 false (by simp); rw [e13] at this; exact absurd this (by decide)
    · subst e; have := c1 false (by simp); rw [e13] at this; exact absurd this (by decide)
    · subst e; have := c1 false (by simp); rw [e13] at this; exact absurd this (by decide)
    subst e
    have e3 : Eff c ((sl, 640 * T) :: K0) [(0, 16)] s2.data.dmem s3.data.dmem := walk_eff he A2.run L3 hKb fun _ h ↦ no h
    have M3 := M2.step e3 (by decide) (by decide) (W3.regs (.r15, .reg .r15) (by simp [keepRs]))
    have a3 := SumsF.keep a2 e3 (by decide)
    have r14' := (W3.regs (.r14, .reg .r14) (by simp [keepRs])).trans r14
    have hbl : bufL g v bf T j = bufL g v bf T (j + 1) := by rw [bufL_step hj, hv]; rfl
    rw [hbl] at p3 hKb
    refine (p3.walkS hp he W3.stop 5351 (fx := [.got "memcpy"]) (w := []) (r := []) xmRun rfl ⟨rfl, rfl⟩ trivial (fun _ h ↦ no h) (fun _ h ↦ no h) .nil (fun _ h ↦ no h) trivial trivial trivial trivial trivial fun T' hTm s4 W4 p4 L4 ↦ ?_)
    obtain rfl := List.mem_singleton.mp hTm
    have E4 : Eff c ((sl, 640 * T) :: K0) [(0, 16)] s3.data.dmem s4.data.dmem := walk_eff he p3.run L4 hKb fun _ h ↦ no h
    have u1 := W4.regs (.rbx, .label "memcpy") (by simp [toXM, toCq])
    have u2 := W4.regs (.r15, .reg .r15) (by simp [toXM, toCq, keepRs])
    have u3 := (W4.regs (.r13, .reg .r14) (by simp [toXM, toCq])).trans r14'
    have u4 := (W4.regs (.r12, .ptr 0 3024) (by simp [toXM, toCq])).trans ((ev_ptr0 (c := c) 3024).trans (lf_eq c 3008).symm)
    have u5 := (W4.regs (.rdi, .ptr 0 3024) (by simp [toXM, toCq])).trans ((ev_ptr0 (c := c) 3024).trans (lf_eq c 3008).symm)
    have u6 := (W4.regs (.rsi, .reg .r14) (by simp [toXM, toCq])).trans r14'
    have u7 := W4.regs (.rdx, .lit 576) (by simp [toXM, toCq])
    have M4 := M3.step E4 (by decide) (by decide) u2
    have a4 := SumsF.keep a3 E4 (by decide)
    have hacc : accS v j = accS v (j + 1) := by rw [accS_succ, hv]; funext x y; exact (Nat.xor_zero _).symm
    refine sum_copyF L he W4.reach ⟨p4, W4.stop.1, W4.stop.2⟩ hKb (od := 3008) (o := 2432) (n := 576) u5 u6 u7 (by decide) (by decide) (by decide) (by decide) fun s5 A5 h5 E5 c5 ↦ ?_
    exact ((M4.step E5 (by decide) (by decide) (h5 .r15 rfl)).finish L hp he h0 hT hj A5 (hacc ▸ a4.move c5) ((h5 .rbx rfl).trans u1) ((h5 .r12 rfl).trans u4) ((h5 .r13 rfl).trans u3)).mono fun _ h ↦ ⟨h.1, _, h.2⟩
  | some s =>
    have hF := hsl.2 s hv
    have e13 : reg s2.data .r13 = BitVec.ofNat 64 0 := r13.trans (hwd (u := 0) (by decide) hF.pre)
    have e12 : reg s2.data .r12 = BitVec.ofNat 64 (4800 * g) := r12.trans (hwd (u := 24) (by decide) hF.cap)
    simp only [toXD, List.mem_cons, List.not_mem_nil, or_false] at hTm
    rcases hTm with e | e | e | e
    · subst e; have := c1 true (by simp); rw [e13] at this; exact absurd this (by decide)
    · subst e; have := c0 false (by simp); rw [e13] at this; exact absurd this (by decide)
    · subst e; have := c3 true (by simp); rw [BitVec.and_self, e12, decNat (by omega) (by decide), decide_eq_true_eq] at this; omega
    subst e
    have e3 : Eff c ((sl, 640 * T) :: K0) [(0, 16)] s2.data.dmem s3.data.dmem := walk_eff he A2.run L3 hKb fun _ h ↦ no h
    have M3 := M2.step e3 (by decide) (by decide) (W3.regs (.r15, .reg .r15) (by simp [keepRs]))
    have a3 := SumsF.keep a2 e3 (by decide)
    have t2 : SumsF c.m0 s2.data.dmem 5320 s := fun n hn ↦ wordAt_of_digits (ProverX64V3Clmul.Pool.FillEq.WordAt.lt64 (hF.sums n hn)) fun t ht ↦ by
      have h1 := (hF.sums n hn).byte ht
      have h2 : s2.data.dmem.get? (lf c.m0 (5312 + (8 + 8 * n + t))) = _ := c2 (8 + 8 * n + t) (by omega)
      rw [Prove.add_add_ofNat] at h1 h2
      rw [lf_add, show 5320 + 8 * n + t = 5312 + (8 + 8 * n + t) by omega, h2, show 640 * j + 40 + (8 + 8 * n + t) = 640 * j + 48 + 8 * n + t by omega, hSl1 _ (inRange_of_lt _ (by omega))]
      exact h1
    have t3 := SumsF.keep t2 e3 (by decide)
    have hbuf : FW c.m0 s2.data 32 (bf j).toNat := by
      refine fwSame (E2.fr (R := [(32, 40)]) (by decide)) (by decide) (fw_of (o := 32) (W1.wordS (r := 0) (o := 48) (v := .load 1 32 8) (by simp [toXC, toCq]) rfl ?_))
      exact (hwd (u := 32) (by decide) hF.buf).trans (by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq])
    have hbl : bufL g v bf T j = (bf j, 38400 * g) :: bufL g v bf T (j + 1) := by rw [bufL_step hj, hv]; rfl
    rw [hbl] at p3 hKb
    have hKb2 : ∀ b ∈ (sl, 640 * T) :: K0, KeptB c (bufL g v bf T (j + 1) ++ (sl, 640 * T) :: bl0) b := fs_kept h0 fun b hb ↦ List.mem_append_right _ hb
    have A4 : AtCall k c lines ([] ++ (bf j, 38400 * g) :: (bufL g v bf T (j + 1) ++ (sl, 640 * T) :: bl0)) sp pf pv σ "free" 5385 s3 := ⟨p3, W3.stop.1, W3.stop.2⟩
    refine A4.freeMid L he W3.reach ((W3.regs (.rdi, fL 32) (by simp)).trans (fl_eval64 hbuf)) fun s5 σ5 A5 K5 _ ↦ ?_
    have E5 : Eff c ((sl, 640 * T) :: K0) [(0, 16)] s3.data.dmem s5.data.dmem := K5.lst.eff fun b hb q hq ↦ by
      refine ⟨(hKb b hb).keep he p3.run hq, fun hin ↦ ?_, id⟩
      rcases hKb2 b hb with h' | h'
      · exact A4.run.head_off he h' hq hin
      · exact (A4.run.block_off he (List.mem_cons_self ..) hin).2.2 ⟨b, h', hq⟩
    exact ((M3.step E5 (by decide) (by decide) (K5.regs .r15 rfl)).add L hp he h0 hT hj A5 hv (SumsF.keep a3 E5 (by decide)) (SumsF.keep t3 E5 (by decide)) ((K5.regs .rbx rfl).trans (W3.regs (.rbx, .label "memcpy") (by simp)))
      ((K5.regs .r13 rfl).trans ((W3.regs (.r13, .reg .r14) (by simp)).trans r14))).mono fun _ h ↦ ⟨h.1, _, h.2⟩

/-- **All the slots** from the `j`th on. -/
theorem FsI.all (L : Lib c Sl) (hp : NativeRustcX64.Placed ProverProveLayer.code k) (he : LEntry c) (h0 : ∀ b ∈ K0, KeptB c bl0 b) (hT : 640 * T < 2 ^ 63) (hg : 0 < g) (hg4 : g ≤ 4)
    (hsl : ∀ w < T, FirstSlot g sl v bf w d) (n : Nat) : ∀ {j : Nat} {σ : RtState} {st : MachineState}, T = j + n + 1 → FsI c bl0 K0 g T lines sp pf pv sl v bf d j σ st.data → st.pc = Host.addrOf (k + 5361) →
    Eventually (step1 Host.exe) (fun st' ↦ st'.pc = Host.addrOf (k + 5454) ∧ ∃ σ', FsI c bl0 K0 g T lines sp pf pv sl v bf d T σ' st'.data) st := by
  induction n with
  | zero =>
    intro j σ st h1 H hpc
    refine (H.turn L hp he h0 hT hg hg4 (by omega) (hsl j (by omega)) hpc).mono fun s ⟨h2, σ', h3⟩ ↦ ?_
    rw [ite_eq_left (by omega)] at h2
    rw [show j + 1 = T by omega] at h3
    exact ⟨h2, σ', h3⟩
  | succ n ih =>
    intro j σ st h1 H hpc
    refine (H.turn L hp he h0 hT hg hg4 (by omega) (hsl j (by omega)) hpc).bind fun s ⟨h2, σ', h3⟩ ↦ ?_
    rw [ite_eq_right (by omega)] at h2
    exact ih (by omega) h3 h2

end

section
variable [Host] {k S Sl : Nat} {rt : Runtime} {a : LayerArgs} {d : Nat} {m0 : MachineData} {lines : Nat → BitVec 64 × Nat} {P : Ptrs3} {x : LayerState} {padsW : Array WRow} {sp : Sponge} {pf : List UInt8} {pv : VecHdr} {σ : RtState}
  {cw eb sl : BitVec 64} {v : Nat → Option SumsW} {bf : Nat → BitVec 64} {st : MachineState}

/-- The buffer is cleared, and the loop starts. -/
theorem TabledCut.start (L : Lib (a.call rt S m0) Sl) (hp : NativeRustcX64.Placed ProverProveLayer.code k) (he : LEntry (a.call rt S m0)) (hT : 640 * a.X.T < 2 ^ 63) (hT1 : 1 ≤ a.X.T)
    (H : TabledCut rt S a d m0 lines P x padsW sp pf pv σ cw eb sl v bf st.data) (hpc : st.pc = Host.addrOf (k + 5327)) :
    Eventually (step1 Host.exe) (fun st' ↦ st'.pc = Host.addrOf (k + 5361) ∧ FsI (a.call rt S m0) (firstBl a P cw eb) (firstK a P cw eb) (min (firstL a).m 4) a.X.T lines sp pf pv sl v bf st.data.dmem 0 σ st'.data) st := by
  have no : ∀ {α : Prop} {b : Region}, b ∈ ([] : List Region) → α := fun h ↦ absurd h List.not_mem_nil
  have hKb : ∀ b ∈ (sl, 640 * a.X.T) :: firstK a P cw eb, KeptB (a.call rt S m0) (bufL (min (firstL a).m 4) v bf a.X.T 0 ++ (sl, 640 * a.X.T) :: firstBl a P cw eb) b := fs_kept (firstK_kept fun _ h ↦ h) fun b hb ↦ List.mem_append_right _ hb
  have hfr := he.frameOk.1
  have hcl : (a.call rt S m0).l.toNat + 74480 ≤ 2 ^ 64 := hfr.frame_nw
  have hb : ((a.call rt S m0).l + BitVec.ofNat 64 2448).toNat = (a.call rt S m0).l.toNat + 2448 := hfr.base_add (o := 2448) (by show 2448 < 74480; decide)
  refine H.pt.walkS hp he hpc 5331 (fx := [.got "memset"]) (w := []) (r := []) xaRun rfl ⟨rfl, rfl⟩ trivial (fun _ h ↦ no h) (fun _ h ↦ no h) .nil (fun _ h ↦ no h) trivial trivial trivial trivial trivial fun T hTm s1 W1 p1 L1 ↦ ?_
  obtain rfl := List.mem_singleton.mp hTm
  have E1 : Eff (a.call rt S m0) ((sl, 640 * a.X.T) :: firstK a P cw eb) [(0, 16)] st.data.dmem s1.data.dmem := walk_eff he H.pt.run L1 hKb fun _ h ↦ no h
  have q1 := (W1.regs (.r12, .reg .r12) (by simp [toXA, keepRs])).trans H.regs.1
  have q4 : reg s1.data .rsi = 0#64 := W1.regs (.rsi, .lit 0) (by simp [toXA])
  have stk : ∀ q, InRange ((a.call rt S m0).l + BitVec.ofNat 64 2448) 576 q → skipK.Stk (a.call rt S m0).dc q := fun q hq ↦ by
    obtain ⟨j, hj, rfl⟩ := eq_add_of_inRange hq
    rw [Prove.add_add_ofNat]
    exact hfr.frame_stack (o := 2448 + j) (show _ < 74480 by omega)
  refine p1.run.memset L.memset L.fits he p1.rsp p1.df W1.stop.1 (p := (a.call rt S m0).l + BitVec.ofNat 64 2448) (n := 576) ((W1.regs (.rdi, .ptr 0 2448) (by simp [toXA])).trans (ev_ptr0 2448))
    (by rw [W1.regs (.rdx, .lit 576) (by simp [toXA])]; rfl) (by decide) (by unfold NoWrap; omega) (dr := [(0, 16), (2448, 3024)]) (fun q hq ↦ ?_) (List.mem_cons_self ..) fun s2 h1 h2 h3 L2 h5 ↦ ?_
  · obtain ⟨j, hj, rfl⟩ := eq_add_of_inRange hq
    exact .inl ⟨(2448, 3024), by simp, 2448 + j, by omega, by omega, by simp, by simp only; omega, Prove.add_add_ofNat ..⟩
  have E2 : Eff (a.call rt S m0) ((sl, 640 * a.X.T) :: firstK a P cw eb) [(0, 16), (2448, 3024)] s1.data.dmem s2.data.dmem := L2.eff fun b hb q hq ↦ by
    have hk := (hKb b hb).keep he p1.run hq
    exact ⟨hk, id, fun h ↦ hk.2.2 (stk q h)⟩
  have p2 : Base (a.call rt S m0) lines (bufL (min (firstL a).m 4) v bf a.X.T 0 ++ (sl, 640 * a.X.T) :: firstBl a P cw eb) sp pf pv σ 16 s2.data :=
    ⟨L2.rsp, (h2 .rbp rfl).trans p1.rbp, L2.df, saved_keep' he p1.run p1.saved L2 fun q hq ↦ hq.elim False.elim fun hq ↦ .inr (sub_in (b := ((a.call rt S m0).l, 74480)) (o := 2448) (n := 576) (by show 2448 + 576 ≤ 74480; decide) hq), h3⟩
  rw [q4] at h5
  have hz : SumsF m0 s2.data.dmem 2432 (accS v 0) := fun n hn ↦ by
    have := wordAt_zero (o := 8 * n) h5 (by omega)
    rw [show (a.call rt S m0).l + BitVec.ofNat 64 2448 = lf m0 2432 from (lf_eq (a.call rt S m0) 2432).symm, lf_add] at this
    exact this
  refine p2.walkS hp he (h1.trans W1.stop.2) 0 (fx := [.got "memcpy"]) (w := []) (r := []) xbRun rfl ⟨rfl, rfl⟩ trivial (fun _ h ↦ no h) (fun _ h ↦ no h) .nil (fun _ h ↦ no h) trivial trivial trivial trivial trivial fun T hTm s3 W3 p3 L3 ↦ ?_
  simp only [toXB, List.mem_cons, List.not_mem_nil, or_false] at hTm
  rcases hTm with rfl | rfl
  · have hc : decide (reg s2.data .r12 &&& reg s2.data .r12 = BitVec.ofNat 64 0) = true := W3.conds (x0C, true) (by simp)
    rw [BitVec.and_self, h2 .r12 rfl, q1, decNat (by omega) (by decide), decide_eq_true_eq] at hc
    omega
  have E3 : Eff (a.call rt S m0) ((sl, 640 * a.X.T) :: firstK a P cw eb) [(0, 16), (80, 88)] s2.data.dmem s3.data.dmem := walk_eff he p2.run L3 hKb fun _ h ↦ no h
  have E12 : Eff (a.call rt S m0) ((sl, 640 * a.X.T) :: firstK a P cw eb) fsW st.data.dmem s2.data.dmem := (E1.mono (fun _ h ↦ h) (by decide)).trans (E2.mono (fun _ h ↦ h) (by decide))
  have E13 : Eff (a.call rt S m0) ((sl, 640 * a.X.T) :: firstK a P cw eb) [(0, 16), (2448, 3024)] st.data.dmem s2.data.dmem := (E1.mono (fun _ h ↦ h) (by decide)).trans E2
  have v2 : FW m0 s2.data 384 sl.toNat := fwSame (E13.fr (R := [(384, 392)]) (by decide)) (by decide) H.vec.2.1
  have v3 : FW m0 s2.data 64 (640 * a.X.T) := fwSame (E13.fr (R := [(64, 72)]) (by decide)) (by decide) H.vec.2.2
  have e5 := fl_eval64 (c := a.call rt S m0) (rs := [(gotAddr "memcpy", 8)]) (ro := [1]) (ret := (Host.addrOf (k + 0)).toBitVec) v2
  have e6 := fl_eval (c := a.call rt S m0) (rs := [(gotAddr "memcpy", 8)]) (ro := [1]) (ret := (Host.addrOf (k + 0)).toBitVec) v3
  have w1 := W3.wordS (r := 0) (o := 64 + 16) (v := .bin .add .W64 (fL 384) (fL 64)) (b := (a.call rt S m0).l) (y := sl + BitVec.ofNat 64 (640 * a.X.T)) (by simp) rfl (congrArg₂ (· + ·) e5 e6)
  exact .done _ ⟨W3.stop, ⟨⟨E12.trans (E3.mono (fun _ h ↦ h) (by decide)), fw_of (c := a.call rt S m0) w1, ((W3.regs (.r15, fL 384) (by simp)).trans e5).trans (BitVec.add_zero _).symm⟩, p3, SumsF.keep (c := a.call rt S m0) hz E3 (by decide),
    W3.regs (.rax, .label "memcpy") (by simp), (W3.regs (.r13, .ptr 0 2448) (by simp)).trans ((ev_ptr0 (c := a.call rt S m0) 2448).trans (lf_eq (a.call rt S m0) 2432).symm)⟩⟩

/-- **The slots' sums** (`5327` to `5465`). R15 has the number of a segment's tasks. -/
theorem TabledCut.sums (L : Lib (a.call rt S m0) Sl) (hp : NativeRustcX64.Placed ProverProveLayer.code k) (he : LEntry (a.call rt S m0)) (N : Nums (a.call rt S m0) (ProverAsm.Model.KeccakGkr.Stage.packLog a.steps) d) (hT : 640 * a.X.T < 2 ^ 63)
    (H : TabledCut rt S a d m0 lines P x padsW sp pf pv σ cw eb sl v bf st.data) (hpc : st.pc = Host.addrOf (k + 5327)) :
    Eventually (step1 Host.exe) (fun st' ↦ st'.pc = Host.addrOf (k + 5465) ∧ ∃ σ', FirstSummed rt S a d m0 lines P x padsW sp pf pv σ' cw eb (firstSums a d x padsW) st'.data ∧ reg st'.data .r15 = BitVec.ofNat 64 (firstTasks a)) st := by
  have no : ∀ {α : Prop} {b : Region}, b ∈ ([] : List Region) → α := fun h ↦ absurd h List.not_mem_nil
  obtain ⟨_, _, _, _, _, _, hT1⟩ := H.pt.run.disp.pub.topo
  have hT1 : 1 ≤ a.X.T := hT1
  obtain ⟨z1, z2, z3, z4, z5⟩ := first_sizes N.low N.written
  have hg : 0 < min (firstL a).m 4 := (tasks_le z2 z3).2.1
  refine (H.start L hp he hT hT1 hpc).bind fun s1 ⟨g1, I1⟩ ↦ (I1.all L hp he (firstK_kept fun _ h ↦ h) hT hg (Nat.min_le_right _ _) H.slots (a.X.T - 1) (by omega) g1).bind fun s2 ⟨g2, σ2, I2⟩ ↦ ?_
  have P2 := I2.pt
  rw [show bufL (min (firstL a).m 4) v bf a.X.T a.X.T = [] by unfold bufL; rw [Nat.sub_self]; rfl, List.nil_append] at P2
  have hK2 : ∀ b ∈ firstK a P cw eb, KeptB (a.call rt S m0) (firstBl a P cw eb) b := firstK_kept fun _ h ↦ h
  have hKb : ∀ b ∈ (sl, 640 * a.X.T) :: firstK a P cw eb, KeptB (a.call rt S m0) ((sl, 640 * a.X.T) :: firstBl a P cw eb) b := fs_kept hK2 fun _ h ↦ h
  refine P2.walkS hp he g2 5460 (fx := [.got "free"]) (w := []) (r := []) xkRun rfl ⟨rfl, rfl⟩ trivial (fun _ h ↦ no h) (fun _ h ↦ no h) .nil (fun _ h ↦ no h) trivial trivial trivial trivial trivial fun T hTm s3 W3 p3 L3 ↦ ?_
  have v1 : FW m0 s2.data 352 a.X.T := fwSame (I2.eff.fr (R := [(352, 360)]) (by decide)) (by decide) H.vec.1
  have v2 : FW m0 s2.data 384 sl.toNat := fwSame (I2.eff.fr (R := [(384, 392)]) (by decide)) (by decide) H.vec.2.1
  have v3 : FW m0 s2.data 96 (firstTasks a) := fwSame (I2.eff.fr (R := [(96, 104)]) (by decide)) (by decide) H.keep.counts.1
  simp only [toXK, List.mem_cons, List.not_mem_nil, or_false] at hTm
  rcases hTm with rfl | rfl
  · have hc : decide ((fL 352).eval (sE s2.data (a.call rt S m0) [.got "free"] [] [] (Host.addrOf (k + 5460)).toBitVec) = BitVec.ofNat 64 0) = true := W3.conds (xvC, true) (by simp)
    rw [show (fL 352).eval (sE s2.data (a.call rt S m0) [.got "free"] [] [] (Host.addrOf (k + 5460)).toBitVec) = _ from fl_eval (c := a.call rt S m0) v1, decNat (by omega) (by decide), decide_eq_true_eq] at hc
    omega
  have E3 : Eff (a.call rt S m0) ((sl, 640 * a.X.T) :: firstK a P cw eb) [(0, 16)] s2.data.dmem s3.data.dmem := walk_eff he P2.run L3 hKb fun _ h ↦ no h
  have u1 := (W3.regs (.r15, fL 96) (by simp)).trans (fl_eval (c := a.call rt S m0) v3)
  have u3 := (W3.regs (.rdi, fL 384) (by simp)).trans (fl_eval64 (c := a.call rt S m0) v2)
  have A3 : AtCall k (a.call rt S m0) lines ([] ++ (sl, 640 * a.X.T) :: firstBl a P cw eb) sp pf pv σ2 "free" 5460 s3 := ⟨p3, W3.stop.1, W3.stop.2⟩
  refine A3.freeMid L he W3.reach u3 fun s4 σ4 A4 K4 _ ↦ ?_
  have E4 : Eff (a.call rt S m0) (firstK a P cw eb) [(0, 16)] s3.data.dmem s4.data.dmem := K4.lst.eff fun b hb q hq ↦ by
    refine ⟨(hKb b (List.mem_cons_of_mem _ hb)).keep he p3.run hq, fun hin ↦ ?_, id⟩
    rcases hK2 b hb with h' | h'
    · exact A3.run.head_off he h' hq hin
    · exact (A3.run.block_off he (List.mem_cons_self ..) hin).2.2 ⟨b, h', hq⟩
  refine A4.toBase.walkS hp he A4.pc 5465 (fx := [.got "memcpy"]) (w := []) (r := []) xlRun rfl ⟨rfl, rfl⟩ trivial (fun _ h ↦ no h) (fun _ h ↦ no h) .nil (fun _ h ↦ no h) trivial trivial trivial trivial trivial fun T hTm s5 W5 p5 L5 ↦ ?_
  obtain rfl := List.mem_singleton.mp hTm
  have E5 : Eff (a.call rt S m0) (firstK a P cw eb) [(0, 16)] s4.data.dmem s5.data.dmem := walk_eff he A4.run L5 hK2 fun _ h ↦ no h
  have a5 := SumsF.keep (c := a.call rt S m0) (SumsF.keep (c := a.call rt S m0) (SumsF.keep (c := a.call rt S m0) I2.sums E3 (by decide)) E4 (by decide)) E5 (by decide)
  refine sum_copyF L he W5.reach ⟨p5, W5.stop.1, W5.stop.2⟩ hK2 (od := 11456) (o := 2432) (n := 576) ((W5.regs (.rdi, .ptr 0 11472) (by simp [toXL, toCq])).trans ((ev_ptr0 (c := a.call rt S m0) 11472).trans (lf_eq (a.call rt S m0) 11456).symm))
    ((W5.regs (.rsi, .ptr 0 2448) (by simp [toXL, toCq])).trans ((ev_ptr0 (c := a.call rt S m0) 2448).trans (lf_eq (a.call rt S m0) 2432).symm)) (W5.regs (.rdx, .lit 576) (by simp [toXL, toCq])) (by decide) (by decide) (by decide) (by decide) fun s6 A6 h6 E6 c6 ↦ ?_
  have E : Eff (a.call rt S m0) (firstK a P cw eb) fsW st.data.dmem s6.data.dmem := (I2.eff.mono (fun _ h ↦ List.mem_cons_of_mem _ h) (by decide)).trans ((E3.mono (fun _ h ↦ List.mem_cons_of_mem _ h) (by decide)).trans
    ((E4.mono (fun _ h ↦ h) (by decide)).trans ((E5.mono (fun _ h ↦ h) (by decide)).trans (E6.mono (fun _ h ↦ h) (by decide)))))
  have hz := H.keep.sizes.1
  have a6 := a5.move c6
  rw [show accS v a.X.T = firstSums a d x padsW from H.total] at a6
  refine .done _ ⟨A6.pc, σ4, ⟨A6.toBase, H.keep.eff E (by decide), a6, first_rows hz (first_room N) E H.rows⟩, (h6 .r15 rfl).trans ((W5.keptS (by simp [toXL, toCq, keepRs])).trans ((K4.regs .r15 rfl).trans u1))⟩

end

end

#guard_axioms FsI.turn
#guard_axioms TabledCut.sums

end ProverX64V3Clmul.KeccakGkr.ProveLayer.Round
