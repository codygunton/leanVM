module

public import ProverX64V3Clmul.KeccakGkr.ProveLayer.Round.FoldRun
public import ProverX64V3Clmul.KeccakGkr.ProveLayer.Round.SumWalk
import ProverX64V3Clmul.Pool.FillEq.Task
import ProverAsm.Heavy

/-!
# The sums of the fold's slots (x86-64)

- `sum_copy`, `sum_copyF`: a copy into the frame, from an object and from the frame;
- `SumI`: the first `j` slots are added up, and their buffers are freed;
- `SumI.turn`: one more slot; `SumI.all`: all of them;
- `FoldedCut.sums`: from `7231` to `SummedCut` (`7357`): the model's sums of the groups that have a row are at `2432`, and the slots are freed.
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
open ProverX64V3Clmul.KeccakGkr.Prove (eq_add_of_inRange inRange_of_lt)
open ProverX64V3Clmul.KeccakGkr.ProverProveLayer
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Prover.KeccakGkr
open ProverX64V3Clmul.KeccakGkr.Rows (lf LayerArgs)

set_option Elab.async false

@[expose] public section

/-- **Sums in the frame**: `72` words from `o`, nine for each of the eight. -/
def SumsF (m0 : MachineData) (d : DataMem) (o : Nat) (s : SumsW) : Prop := ∀ n < 72, WordAt d (lf m0 (o + 8 * n)) 8 (s ⟨n / 9 % 8, Nat.mod_lt _ (by decide)⟩ (n % 9))

/-- What the sums' code writes of the frame. -/
abbrev suW : List (Nat × Nat) := [(0, 16), (3024, 3600), (5328, 5904), (11472, 12624), (49872, 50456), (112, 120), (2448, 3024)]

/-- The sums of the first `j` slots. -/
def accS (v : Nat → Option SumsW) (j : Nat) : SumsW := combine xorS zeroSums j fun w ↦ (v w).getD zeroSums

/-- The objects that the sums' code keeps: the slots, and those of the fold. -/
abbrev suK (a : LayerArgs) (i : Nat) (P : Ptrs3) (ch : E) (tw : TailStateW) (pw eb sl : BitVec 64) : List Region := (sl, 640 * a.X.T) :: foldK a i P ch tw pw eb

/-- **The first `j` slots are added up**, from the memory `d` at `7231`: their sums are at `3008`, the buffers of the others are still the run's. Conditions not shown together. -/
structure SumI [Host] (rt : Runtime) (S : Nat) (a : LayerArgs) (i : Nat) (m0 : MachineData) (lines : Nat → BitVec 64 × Nat) (P : Ptrs3) (ch : E) (tw : TailStateW) (sp : Sponge) (pf : List UInt8) (pv : VecHdr) (pw eb sl : BitVec 64)
    (v : Nat → Option SumsW) (bf : Nat → BitVec 64) (d : DataMem) (j : Nat) (σ : RtState) (m : MachineData) : Prop where
  pt : Base (a.call rt S m0) lines (bufL (min (nextL tw.layout (tw.bound ++ [ch])).m 4) v bf a.X.T j ++ (sl, 640 * a.X.T) :: foldBl a i P ch tw pw eb) sp pf pv σ 16 m
  eff : Eff (a.call rt S m0) (suK a i P ch tw pw eb sl) suW d m.dmem
  last : FW m0 m 96 (sl + BitVec.ofNat 64 (640 * a.X.T)).toNat
  sums : SumsF m0 m.dmem 3008 (accS v j)
  rbx : reg m .rbx = lf m0 3008
  r13 : reg m .r13 = addrOf "memcpy"
  r15 : reg m .r15 = sl + BitVec.ofNat 64 (640 * j)

/-- **The slots are added up and freed** (`7357`): the sums of the groups that have a row are at `2432`. Conditions not shown together. -/
structure SummedCut [Host] (rt : Runtime) (S : Nat) (a : LayerArgs) (i : Nat) (m0 : MachineData) (lines : Nat → BitVec 64 × Nat) (P : Ptrs3) (h : Bool) (x : LayerState) (ch : E) (tw : TailStateW) (padsW : Array WRow) (sp : Sponge)
    (pf : List UInt8) (pv : VecHdr) (σ : RtState) (pw eb : BitVec 64) (m : MachineData) : Prop where
  pt : Base (a.call rt S m0) lines (foldBl a i P ch tw pw eb) sp pf pv σ 16 m
  keep : FoldL a i m0 P h x ch tw padsW pw eb m
  sums : SumsF m0 m.dmem 2432 (foldSums a i x ch tw padsW)
  rows : RowsAt m.dmem (half a (!h)).1 (newRows x ch tw padsW) (nextL tw.layout (tw.bound ++ [ch])).len

end

public section

theorem accS_succ (v : Nat → Option SumsW) (j : Nat) : accS v (j + 1) = xorS (accS v j) ((v j).getD zeroSums) := by
  unfold accS combine
  rw [List.range_succ, List.map_append, fold, List.foldl_append]
  rfl

theorem bufL_step {g T j : Nat} {v : Nat → Option SumsW} {bf : Nat → BitVec 64} (h : j < T) : bufL g v bf T j = (if (v j).isSome then [(bf j, 38400 * g)] else []) ++ bufL g v bf T (j + 1) := by
  unfold bufL
  rw [show T - j = T - (j + 1) + 1 by omega, List.range'_succ, List.flatMap_cons]

section
variable {m0 m m' : MachineData} {d d' : DataMem} {s : SumsW} {o : Nat}

theorem SumsF.keep [Kraken.Labels] {c : LCall} {K : List Region} {W : List (Nat × Nat)} (h : SumsF c.m0 d o s) (E : Eff c K W d d') (hW : offR [(o, o + 576)] W = true) : SumsF c.m0 d' o s := fun n hn ↦
  fwSame (E.fr hW) (by simp only [inR, List.any_cons, List.any_nil, Bool.or_false, Bool.and_eq_true, decide_eq_true_eq]; omega) (h n hn)

/-- The sums after a copy of their bytes. -/
theorem SumsF.move {o' : Nat} (h : SumsF m0 d o' s) (hc : ∀ i < 576, d'.get? (lf m0 (o + i)) = d.get? (lf m0 (o' + i))) : SumsF m0 d' o s := fun n hn ↦
  wordAt_of_digits (ProverX64V3Clmul.Pool.FillEq.WordAt.lt64 (h n hn)) fun i hi ↦ by
    have e : ∀ u, lf m0 (u + 8 * n) + BitVec.ofNat 64 i = lf m0 (u + (8 * n + i)) := fun u ↦ by rw [lf_add, Nat.add_assoc]
    have h1 := (h n hn).byte hi
    rw [e o'] at h1
    rw [e o, hc (8 * n + i) (by omega)]
    exact h1

end

section
variable [Host] {k S Sl : Nat} {c : LCall} {lines : Nat → BitVec 64 × Nat} {bl K : List Region} {sp : Sponge} {pf : List UInt8} {pv : VecHdr} {σ : RtState} {s0 s : MachineState} {R : MachineState → Prop} {j od n : Nat}

/-- **A copy into the frame.** -/
theorem sum_copy (L : Lib c Sl) (he : LEntry c) (h0 : Reaches s0 s) (A : AtCall k c lines bl sp pf pv σ "memcpy" j s) (hK : ∀ b ∈ K, KeptB c bl b) {q : BitVec 64} (hdi : reg s.data .rdi = lf c.m0 od) (hsi : reg s.data .rsi = q)
    (hn : reg s.data .rdx = BitVec.ofNat 64 n) (h1 : 0 < n) (h2 : od + 16 + n ≤ 74480) (hm : Mapped s.data.dmem q n) (hN : NoWrap q n) (hap : ∀ x, InRange (lf c.m0 od) n x → ¬InRange q n x)
    (cont : ∀ s', AtL k c lines bl sp pf pv σ j s' → (∀ r, calleeSaved r = true → reg s'.data r = reg s.data r) → Eff c K [(0, 16), (od + 16, od + 16 + n)] s.data.dmem s'.data.dmem →
      (∀ u < n, s'.data.dmem.get? (lf c.m0 (od + u)) = s.data.dmem.get? (q + BitVec.ofNat 64 u)) → Eventually (step1 Host.exe) R s') : Eventually (step1 Host.exe) R s := by
  have hfr := he.frameOk.1
  have hcl : c.l.toNat + 74480 ≤ 2 ^ 64 := hfr.frame_nw
  have hb : (c.l + BitVec.ofNat 64 (od + 16)).toNat = c.l.toNat + (od + 16) := hfr.base_add (o := od + 16) (show od + 16 < 74480 by omega)
  have hNd : NoWrap (lf c.m0 od) n := by rw [lf_eq]; unfold NoWrap; omega
  have hst : ∀ x, InRange (lf c.m0 od) n x → skipK.Stk c.dc x := fun x hx ↦ by
    obtain ⟨u, hu, rfl⟩ := eq_add_of_inRange hx
    rw [lf_eq, Prove.add_add_ofNat]
    exact hfr.frame_stack (o := od + 16 + u) (show _ < 74480 by omega)
  refine A.memcpy L he h0 hdi hsi (by rw [hn, nat64 (by omega)]) h1 hNd hm hN (apartB (a := (_, n)) (b := (_, n)) hNd hN h1 h1 hap) (dr := [(0, 16), (od + 16, od + 16 + n)]) (fun x hx ↦ ?_) (List.mem_cons_self ..)
    fun s' A' K' hB _ ↦ cont s' A' K'.regs (K'.lst.eff fun b hb q hq ↦ ?_) fun u hu ↦ ?_
  · obtain ⟨u, hu, rfl⟩ := eq_add_of_inRange hx
    exact .inl ⟨(od + 16, od + 16 + n), by simp, od + 16 + u, by omega, by omega, by simp, by simp only; omega, by rw [lf_eq, Prove.add_add_ofNat]⟩
  · have hk := (hK b hb).keep he A.run hq
    exact ⟨hk, id, fun h ↦ hk.2.2 (hst q h)⟩
  · rw [← lf_add]; exact copy_get hB hm hu

/-- **A copy within the frame.** -/
theorem sum_copyF (L : Lib c Sl) (he : LEntry c) (h0 : Reaches s0 s) (A : AtCall k c lines bl sp pf pv σ "memcpy" j s) (hK : ∀ b ∈ K, KeptB c bl b) {o : Nat} (hdi : reg s.data .rdi = lf c.m0 od) (hsi : reg s.data .rsi = lf c.m0 o)
    (hn : reg s.data .rdx = BitVec.ofNat 64 n) (h1 : 0 < n) (h2 : od + 16 + n ≤ 74480) (h3 : o + 16 + n ≤ 74480) (hap : o + n ≤ od ∨ od + n ≤ o)
    (cont : ∀ s', AtL k c lines bl sp pf pv σ j s' → (∀ r, calleeSaved r = true → reg s'.data r = reg s.data r) → Eff c K [(0, 16), (od + 16, od + 16 + n)] s.data.dmem s'.data.dmem →
      (∀ u < n, s'.data.dmem.get? (lf c.m0 (od + u)) = s.data.dmem.get? (lf c.m0 (o + u))) → Eventually (step1 Host.exe) R s') : Eventually (step1 Host.exe) R s := by
  have hfr := he.frameOk.1
  have hcl : c.l.toNat + 74480 ≤ 2 ^ 64 := hfr.frame_nw
  have hb : ∀ {u : Nat}, u < 74480 → (c.l + BitVec.ofNat 64 u).toNat = c.l.toNat + u := fun h ↦ hfr.base_add h
  have L1 := A.run.lst he (r := 8) A.rsp A.df
  refine sum_copy L he h0 A hK hdi hsi hn h1 h2 (fun u hu ↦ ?_) (by rw [lf_eq]; unfold NoWrap; rw [hb (by omega)]; omega) (fun x h4 h5 ↦ ?_) fun s' a1 a2 a3 a4 ↦ cont s' a1 a2 a3 fun u hu ↦ by rw [a4 u hu, lf_add]
  · rw [lf_eq, Prove.add_add_ofNat]
    exact (L1.stk _ (hfr.frame_stack (o := o + 16 + u) (show _ < 74480 by omega))).1
  · obtain ⟨u, hu, rfl⟩ := eq_add_of_inRange h4
    obtain ⟨w, hw, e⟩ := eq_add_of_inRange h5
    have e := congrArg BitVec.toNat e
    rw [lf_eq, lf_eq, Prove.add_add_ofNat, Prove.add_add_ofNat, hb (by omega), hb (by omega)] at e
    omega

end

section
variable [Host] {k S Sl : Nat} {rt : Runtime} {a : LayerArgs} {i : Nat} {m0 m m' : MachineData} {lines : Nat → BitVec 64 × Nat} {P : Ptrs3} {ch : E} {tw : TailStateW}
  {sp : Sponge} {pf : List UInt8} {pv : VecHdr} {σ : RtState} {pw eb sl : BitVec 64} {v : Nat → Option SumsW} {bf : Nat → BitVec 64} {d : DataMem} {j : Nat} {st : MachineState}

/-- What each step of a turn keeps: the bytes, the end of the slots, `memcpy` in R13 and the slot in R15. Conditions not shown together. -/
structure SumM (rt : Runtime) (S : Nat) (a : LayerArgs) (i : Nat) (m0 : MachineData) (P : Ptrs3) (ch : E) (tw : TailStateW) (pw eb sl : BitVec 64) (d : DataMem) (j : Nat) (m : MachineData) : Prop where
  eff : Eff (a.call rt S m0) (suK a i P ch tw pw eb sl) suW d m.dmem
  last : FW m0 m 96 (sl + BitVec.ofNat 64 (640 * a.X.T)).toNat
  r13 : reg m .r13 = addrOf "memcpy"
  r15 : reg m .r15 = sl + BitVec.ofNat 64 (640 * j)

theorem SumM.step (M : SumM rt S a i m0 P ch tw pw eb sl d j m) {W : List (Nat × Nat)} (E1 : Eff (a.call rt S m0) (suK a i P ch tw pw eb sl) W m.dmem m'.dmem) (h1 : subW W suW = true) (h2 : offR [(96, 104)] W = true)
    (h3 : reg m' .r13 = addrOf "memcpy") (h4 : reg m' .r15 = reg m .r15) : SumM rt S a i m0 P ch tw pw eb sl d j m' :=
  ⟨M.eff.trans (E1.mono (fun _ h ↦ h) h1), fwSame (E1.fr h2) (by decide) M.last, h3, h4.trans M.r15⟩

theorem suK_kept {bl : List Region} (h : ∀ b ∈ (sl, 640 * a.X.T) :: foldBl a i P ch tw pw eb, b ∈ bl) : ∀ b ∈ suK a i P ch tw pw eb sl, KeptB (a.call rt S m0) bl b := fun b hb ↦ by
  rcases List.mem_cons.mp hb with rfl | hb
  · exact .inl (h _ (List.mem_cons_self ..))
  · exact foldK_kept (fun b hb ↦ h b (List.mem_cons_of_mem _ hb)) b hb

/-- The next slot or the end (`7322`), with the new sums at `3008`. -/
theorem SumM.next (hp : NativeRustcX64.Placed ProverProveLayer.code k) (he : LEntry (a.call rt S m0)) (hT : 640 * a.X.T < 2 ^ 63) (hj : j < a.X.T)
    (H : AtL k (a.call rt S m0) lines (bufL (min (nextL tw.layout (tw.bound ++ [ch])).m 4) v bf a.X.T (j + 1) ++ (sl, 640 * a.X.T) :: foldBl a i P ch tw pw eb) sp pf pv σ 7322 st) (M : SumM rt S a i m0 P ch tw pw eb sl d j st.data) (hs : SumsF m0 st.data.dmem 3008 (accS v (j + 1))) (rbx : reg st.data .rbx = lf m0 3008) :
    Eventually (step1 Host.exe) (fun st' ↦ st'.pc = Host.addrOf (k + if j + 1 = a.X.T then 7347 else 7325) ∧ SumI rt S a i m0 lines P ch tw sp pf pv pw eb sl v bf d (j + 1) σ st'.data) st := by
  have hsN : NoWrap sl (640 * a.X.T) := KeptB.ok he H.run (.inl (List.mem_append_right _ (List.mem_cons_self ..)))
  unfold NoWrap at hsN
  have nx : BitVec.ofNat 64 640 + reg st.data .r15 = sl + BitVec.ofNat 64 (640 * (j + 1)) := by
    rw [M.r15, BitVec.add_comm, Prove.add_add_ofNat]; exact congrArg (sl + BitVec.ofNat 64 ·) (by omega)
  refine H.toBase.walkS hp he H.pc 0 (fx := []) (w := []) (r := []) ujRun rfl ⟨rfl, rfl⟩ trivial (fun _ h ↦ absurd h List.not_mem_nil) (fun _ h ↦ absurd h List.not_mem_nil) .nil
    (fun _ h ↦ absurd h List.not_mem_nil) ⟨M.r13, trivial⟩ trivial trivial trivial trivial fun T hTm s3 W3 p3 L3 ↦ ?_
  have cv : lsC.eval (sE st.data (a.call rt S m0) [] [] [] (Host.addrOf (k + 0)).toBitVec) = decide (j + 1 = a.X.T) := by
    show decide (BitVec.ofNat 64 640 + reg st.data .r15 = (fL 96).eval _) = _
    rw [nx, show (fL 96).eval (sE st.data (a.call rt S m0) [] [] [] (Host.addrOf (k + 0)).toBitVec) = _ from fl_eval64 (c := a.call rt S m0) M.last]
    refine decide_eq_decide.mpr ⟨fun h ↦ ?_, fun h ↦ by rw [h]⟩
    have h := congrArg BitVec.toNat (BitVec.add_right_inj sl |>.mp h)
    rw [nat64 (by omega), nat64 (by omega)] at h
    omega
  have fin : ∀ b, T = toUJ b → decide (j + 1 = a.X.T) = b ∧ SumI rt S a i m0 lines P ch tw sp pf pv pw eb sl v bf d (j + 1) σ s3.data ∧ s3.pc = Host.addrOf (k + if b then 7347 else 7325) := by
    rintro b rfl
    have e3 : Eff (a.call rt S m0) (suK a i P ch tw pw eb sl) [(0, 16)] st.data.dmem s3.data.dmem := walk_eff he H.run L3 (suK_kept fun b hb ↦ List.mem_append_right _ hb) fun _ h ↦ absurd h List.not_mem_nil
    have q1 := W3.conds (lsC, b) (by simp [toUJ])
    have q2 := W3.regs (.rbx, .reg .rbx) (by simp [toUJ, keepRs])
    have q3 := W3.regs (.r13, .label "memcpy") (by simp [toUJ])
    have q4 := W3.regs (.r15, .bin .add .W64 (.lit 640) (.reg .r15)) (by simp [toUJ])
    have e4 : Eff (a.call rt S m0) (suK a i P ch tw pw eb sl) suW st.data.dmem s3.data.dmem := e3.mono (fun _ h ↦ h) (by decide)
    have e5 : Same (FrB m0 [(96, 104)]) st.data.dmem s3.data.dmem := e3.fr (by decide)
    have e6 : FW m0 s3.data 96 (sl + BitVec.ofNat 64 (640 * a.X.T)).toNat := fwSame e5 (by decide) M.last
    have e7 := SumsF.keep (c := a.call rt S m0) hs e3 (by decide)
    have e8 := M.eff.trans e4
    exact ⟨cv.symm.trans q1, ⟨p3, e8, e6, e7, q2.trans rbx, q3, q4.trans nx⟩, W3.stop⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hTm
  rcases hTm with hb | hb
  · obtain ⟨f1, f2, f3⟩ := fin true hb
    exact .done _ ⟨by rw [ite_eq_left (of_decide_eq_true f1)]; exact f3, f2⟩
  · obtain ⟨f1, f2, f3⟩ := fin false hb
    exact .done _ ⟨by rw [ite_eq_right (of_decide_eq_false f1)]; exact f3, f2⟩

/-- **The end of a turn** (`7317`): the new sums go back to `3008`, and the next slot or the end. -/
theorem SumM.finish (L : Lib (a.call rt S m0) Sl) (hp : NativeRustcX64.Placed ProverProveLayer.code k) (he : LEntry (a.call rt S m0)) (hT : 640 * a.X.T < 2 ^ 63) (hj : j < a.X.T)
    (H : AtL k (a.call rt S m0) lines (bufL (min (nextL tw.layout (tw.bound ++ [ch])).m 4) v bf a.X.T (j + 1) ++ (sl, 640 * a.X.T) :: foldBl a i P ch tw pw eb) sp pf pv σ 7317 st) (M : SumM rt S a i m0 P ch tw pw eb sl d j st.data)
    (hs : SumsF m0 st.data.dmem 5312 (accS v (j + 1))) (rbx : reg st.data .rbx = lf m0 3008) (r12 : reg st.data .r12 = lf m0 5312) :
    Eventually (step1 Host.exe) (fun st' ↦ st'.pc = Host.addrOf (k + if j + 1 = a.X.T then 7347 else 7325) ∧ SumI rt S a i m0 lines P ch tw sp pf pv pw eb sl v bf d (j + 1) σ st'.data) st := by
  have hKb : ∀ b ∈ suK a i P ch tw pw eb sl, KeptB (a.call rt S m0) (bufL (min (nextL tw.layout (tw.bound ++ [ch])).m 4) v bf a.X.T (j + 1) ++ (sl, 640 * a.X.T) :: foldBl a i P ch tw pw eb) b := suK_kept fun b hb ↦ List.mem_append_right _ hb
  refine H.toBase.walkS hp he H.pc 7322 (fx := []) (w := []) (r := []) uiRun rfl ⟨rfl, rfl⟩ trivial (fun _ h ↦ absurd h List.not_mem_nil) (fun _ h ↦ absurd h List.not_mem_nil) .nil
    (fun _ h ↦ absurd h List.not_mem_nil) ⟨M.r13, trivial⟩ trivial trivial trivial trivial fun T hTm s1 W p1 L1 ↦ ?_
  obtain rfl := List.mem_singleton.mp hTm
  have E1 : Eff (a.call rt S m0) (suK a i P ch tw pw eb sl) [(0, 16)] st.data.dmem s1.data.dmem := walk_eff he H.run L1 hKb fun _ h ↦ absurd h List.not_mem_nil
  have q1 := W.regs (.r13, .label "memcpy") (by simp [toUI, toCp])
  have q2 := W.regs (.r15, .reg .r15) (by simp [toUI, toCp, keepRs])
  have q3 := W.regs (.rbx, .reg .rbx) (by simp [toUI, toCp, keepRs])
  have q4 := W.regs (.rdi, .reg .rbx) (by simp [toUI, toCp])
  have q5 := W.regs (.rsi, .reg .r12) (by simp [toUI, toCp])
  have q6 := W.regs (.rdx, .lit 576) (by simp [toUI, toCp])
  have M1 := M.step E1 (by decide) (by decide) q1 q2
  refine sum_copyF L he W.reach ⟨p1, W.stop.1, W.stop.2⟩ hKb (od := 3008) (o := 5312) (n := 576) (q4.trans rbx) (q5.trans r12) q6 (by decide) (by decide) (by decide) (by decide) fun s2 A2 h2 E2 c2 ↦ ?_
  exact (M1.step E2 (by decide) (by decide) ((h2 .r13 rfl).trans M1.r13) (h2 .r15 rfl)).next hp he hT hj A2 ((SumsF.keep (c := a.call rt S m0) hs E1 (by decide)).move c2) ((h2 .rbx rfl).trans (q3.trans rbx))

/-- The two copies are added (`7255`). -/
theorem SumM.xor (L : Lib (a.call rt S m0) Sl) (hp : NativeRustcX64.Placed ProverProveLayer.code k) (he : LEntry (a.call rt S m0)) (hT : 640 * a.X.T < 2 ^ 63) (hj : j < a.X.T)
    (H : AtL k (a.call rt S m0) lines (bufL (min (nextL tw.layout (tw.bound ++ [ch])).m 4) v bf a.X.T (j + 1) ++ (sl, 640 * a.X.T) :: foldBl a i P ch tw pw eb) sp pf pv σ 7255 st) (M : SumM rt S a i m0 P ch tw pw eb sl d j st.data) {s : SumsW} (hv : v j = some s)
    (hs : SumsF m0 st.data.dmem 11456 (accS v j)) (ht : SumsF m0 st.data.dmem 12032 s) (rbx : reg st.data .rbx = lf m0 11456) (r14 : reg st.data .r14 = lf m0 3008) :
    Eventually (step1 Host.exe) (fun st' ↦ st'.pc = Host.addrOf (k + if j + 1 = a.X.T then 7347 else 7325) ∧ SumI rt S a i m0 lines P ch tw sp pf pv pw eb sl v bf d (j + 1) σ st'.data) st := by
  have hKb : ∀ b ∈ suK a i P ch tw pw eb sl, KeptB (a.call rt S m0) (bufL (min (nextL tw.layout (tw.bound ++ [ch])).m 4) v bf a.X.T (j + 1) ++ (sl, 640 * a.X.T) :: foldBl a i P ch tw pw eb) b := suK_kept fun b hb ↦ List.mem_append_right _ hb
  have no : ∀ {α : Prop} {b : Region}, b ∈ ([] : List Region) → α := fun h ↦ absurd h List.not_mem_nil
  refine H.toBase.walkS hp he H.pc 7317 (fx := []) (w := []) (r := []) uhRun rfl ⟨rfl, rfl⟩ trivial (fun _ h ↦ no h) (fun _ h ↦ no h) .nil (fun _ h ↦ no h) ⟨M.r13, trivial⟩ trivial trivial trivial trivial fun T hTm s1 W1 p1 L1 ↦ ?_
  obtain rfl := List.mem_singleton.mp hTm
  have E1 : Eff (a.call rt S m0) (suK a i P ch tw pw eb sl) [(0, 16), (11472, 12048)] st.data.dmem s1.data.dmem := walk_eff he H.run L1 hKb fun _ h ↦ no h
  have q1 := W1.regs (.r13, .label "memcpy") (by simp [toUH, toCp])
  have q2 := W1.regs (.r15, .reg .r15) (by simp [toUH, toCp, keepRs])
  have q3 := (W1.regs (.rbx, .reg .r14) (by simp [toUH, toCp])).trans r14
  have q4 := (W1.regs (.r12, .ptr 0 5328) (by simp [toUH, toCp])).trans ((ev_ptr0 (c := a.call rt S m0) 5328).trans (lf_eq (a.call rt S m0) 5312).symm)
  have q5 := (W1.regs (.rdi, .ptr 0 5328) (by simp [toUH, toCp])).trans ((ev_ptr0 (c := a.call rt S m0) 5328).trans (lf_eq (a.call rt S m0) 5312).symm)
  have q6 := (W1.regs (.rsi, .reg .rbx) (by simp [toUH, toCp])).trans rbx
  have q7 := W1.regs (.rdx, .lit 576) (by simp [toUH, toCp])
  have M1 := M.step E1 (by decide) (by decide) q1 q2
  have hx : SumsF m0 s1.data.dmem 11456 (accS v (j + 1)) := fun n hn ↦ by
    have l1 := ProverX64V3Clmul.Pool.FillEq.WordAt.lt64 (hs n hn)
    have l2 := ProverX64V3Clmul.Pool.FillEq.WordAt.lt64 (ht n hn)
    have e : ∀ o, o + 16 + 8 * n = o + 8 * n + 16 := fun o ↦ by omega
    have k1 : (Sym.load 0 (11472 + 8 * n) 8).eval (sE st.data (a.call rt S m0) [] [] [] (Host.addrOf (k + 7317)).toBitVec) = BitVec.ofNat 64 (accS v j ⟨n / 9 % 8, Nat.mod_lt _ (by decide)⟩ (n % 9)) := by
      rw [show 11472 + 8 * n = 11456 + 8 * n + 16 from e 11456]; exact fl_eval (c := a.call rt S m0) (hs n hn)
    have k2 : (Sym.load 0 (12048 + 8 * n) 8).eval (sE st.data (a.call rt S m0) [] [] [] (Host.addrOf (k + 7317)).toBitVec) = BitVec.ofNat 64 (s ⟨n / 9 % 8, Nat.mod_lt _ (by decide)⟩ (n % 9)) := by
      rw [show 12048 + 8 * n = 12032 + 8 * n + 16 from e 12032]; exact fl_eval (c := a.call rt S m0) (ht n hn)
    have hw := W1.wordS (r := 0) (o := 11472 + 8 * n) (v := .bin .xor .W64 (.load 0 (11472 + 8 * n) 8) (.load 0 (12048 + 8 * n) 8)) (b := (a.call rt S m0).l)
      (y := BitVec.ofNat 64 (accS v j ⟨n / 9 % 8, Nat.mod_lt _ (by decide)⟩ (n % 9) ^^^ s ⟨n / 9 % 8, Nat.mod_lt _ (by decide)⟩ (n % 9))) (by simp only [toUH, toCp]; exact List.mem_map.mpr ⟨n, List.mem_range.mpr hn, rfl⟩) rfl (by
        show BinOp.apply .xor .W64 ((Sym.load 0 (11472 + 8 * n) 8).eval _) ((Sym.load 0 (12048 + 8 * n) 8).eval _) = _
        rw [k1, k2]
        simp only [BinOp.apply, low_W64, ext_W64]
        rw [← BitVec.ofNat_xor])
    rw [nat64 (Nat.xor_lt_two_pow l1 l2), show 11472 + 8 * n = 11456 + 8 * n + 16 from e 11456] at hw
    rw [accS_succ, hv]
    exact fw_of (c := a.call rt S m0) hw
  refine sum_copyF L he W1.reach ⟨p1, W1.stop.1, W1.stop.2⟩ hKb (od := 5312) (o := 11456) (n := 576) q5 q6 q7 (by decide) (by decide) (by decide) (by decide) fun s2 A2 h2 E2 c2 ↦ ?_
  exact (M1.step E2 (by decide) (by decide) ((h2 .r13 rfl).trans M1.r13) (h2 .r15 rfl)).finish L hp he hT hj A2 (hx.move c2) ((h2 .rbx rfl).trans q3) ((h2 .r12 rfl).trans q4)

/-- **The copied slot's sums are added** (`7244`): in three copies, to the sums at `5312`. -/
theorem SumM.add (L : Lib (a.call rt S m0) Sl) (hp : NativeRustcX64.Placed ProverProveLayer.code k) (he : LEntry (a.call rt S m0)) (hT : 640 * a.X.T < 2 ^ 63) (hj : j < a.X.T)
    (H : AtL k (a.call rt S m0) lines (bufL (min (nextL tw.layout (tw.bound ++ [ch])).m 4) v bf a.X.T (j + 1) ++ (sl, 640 * a.X.T) :: foldBl a i P ch tw pw eb) sp pf pv σ 7244 st) (M : SumM rt S a i m0 P ch tw pw eb sl d j st.data) {s : SumsW} (hv : v j = some s)
    (hs : SumsF m0 st.data.dmem 3008 (accS v j)) (ht : SumsF m0 st.data.dmem 49864 s) :
    Eventually (step1 Host.exe) (fun st' ↦ st'.pc = Host.addrOf (k + if j + 1 = a.X.T then 7347 else 7325) ∧ SumI rt S a i m0 lines P ch tw sp pf pv pw eb sl v bf d (j + 1) σ st'.data) st := by
  have hKb : ∀ b ∈ suK a i P ch tw pw eb sl, KeptB (a.call rt S m0) (bufL (min (nextL tw.layout (tw.bound ++ [ch])).m 4) v bf a.X.T (j + 1) ++ (sl, 640 * a.X.T) :: foldBl a i P ch tw pw eb) b := suK_kept fun b hb ↦ List.mem_append_right _ hb
  have no : ∀ {α : Prop} {b : Region}, b ∈ ([] : List Region) → α := fun h ↦ absurd h List.not_mem_nil
  refine H.toBase.walkS hp he H.pc 7251 (fx := []) (w := []) (r := []) ufRun rfl ⟨rfl, rfl⟩ trivial (fun _ h ↦ no h) (fun _ h ↦ no h) .nil (fun _ h ↦ no h) ⟨M.r13, trivial⟩ trivial trivial trivial trivial fun T hTm s1 W1 p1 L1 ↦ ?_
  obtain rfl := List.mem_singleton.mp hTm
  have E1 : Eff (a.call rt S m0) (suK a i P ch tw pw eb sl) [(0, 16)] st.data.dmem s1.data.dmem := walk_eff he H.run L1 hKb fun _ h ↦ no h
  have q1 := W1.regs (.r13, .label "memcpy") (by simp [toUF, toCp])
  have q2 := W1.regs (.r15, .reg .r15) (by simp [toUF, toCp, keepRs])
  have q3 := (W1.regs (.rbx, .ptr 0 11472) (by simp [toUF, toCp])).trans ((ev_ptr0 (c := a.call rt S m0) 11472).trans (lf_eq (a.call rt S m0) 11456).symm)
  have q4 := (W1.regs (.r14, .ptr 0 3024) (by simp [toUF, toCp])).trans ((ev_ptr0 (c := a.call rt S m0) 3024).trans (lf_eq (a.call rt S m0) 3008).symm)
  have q5 := (W1.regs (.rdi, .ptr 0 11472) (by simp [toUF, toCp])).trans ((ev_ptr0 (c := a.call rt S m0) 11472).trans (lf_eq (a.call rt S m0) 11456).symm)
  have q6 := (W1.regs (.rsi, .ptr 0 3024) (by simp [toUF, toCp])).trans ((ev_ptr0 (c := a.call rt S m0) 3024).trans (lf_eq (a.call rt S m0) 3008).symm)
  have q7 := W1.regs (.rdx, .lit 576) (by simp [toUF, toCp])
  have M1 := M.step E1 (by decide) (by decide) q1 q2
  have s1' := SumsF.keep (c := a.call rt S m0) hs E1 (by decide)
  have t1' := SumsF.keep (c := a.call rt S m0) ht E1 (by decide)
  refine sum_copyF L he W1.reach ⟨p1, W1.stop.1, W1.stop.2⟩ hKb (od := 11456) (o := 3008) (n := 576) q5 q6 q7 (by decide) (by decide) (by decide) (by decide) fun s2 A2 h2 E2 c2 ↦ ?_
  have M2 := M1.step E2 (by decide) (by decide) ((h2 .r13 rfl).trans M1.r13) (h2 .r15 rfl)
  have s2' := s1'.move c2
  have t2' := SumsF.keep (c := a.call rt S m0) t1' E2 (by decide)
  refine A2.toBase.walkS hp he A2.pc 7255 (fx := []) (w := []) (r := []) ugRun rfl ⟨rfl, rfl⟩ trivial (fun _ h ↦ no h) (fun _ h ↦ no h) .nil (fun _ h ↦ no h) ⟨M2.r13, trivial⟩ trivial trivial trivial trivial fun T hTm s3 W3 p3 L3 ↦ ?_
  obtain rfl := List.mem_singleton.mp hTm
  have E3 : Eff (a.call rt S m0) (suK a i P ch tw pw eb sl) [(0, 16)] s2.data.dmem s3.data.dmem := walk_eff he A2.run L3 hKb fun _ h ↦ no h
  have u1 := W3.regs (.r13, .label "memcpy") (by simp [toUG, toCp])
  have u2 := W3.regs (.r15, .reg .r15) (by simp [toUG, toCp, keepRs])
  have u3 := (W3.regs (.rbx, .reg .rbx) (by simp [toUG, toCp, keepRs])).trans ((h2 .rbx rfl).trans q3)
  have u4 := (W3.regs (.r14, .reg .r14) (by simp [toUG, toCp, keepRs])).trans ((h2 .r14 rfl).trans q4)
  have u5 := (W3.regs (.rdi, .ptr 0 12048) (by simp [toUG, toCp])).trans ((ev_ptr0 (c := a.call rt S m0) 12048).trans (lf_eq (a.call rt S m0) 12032).symm)
  have u6 := (W3.regs (.rsi, .ptr 0 49880) (by simp [toUG, toCp])).trans ((ev_ptr0 (c := a.call rt S m0) 49880).trans (lf_eq (a.call rt S m0) 49864).symm)
  have u7 := W3.regs (.rdx, .lit 576) (by simp [toUG, toCp])
  have M3 := M2.step E3 (by decide) (by decide) u1 u2
  have s3' := SumsF.keep (c := a.call rt S m0) s2' E3 (by decide)
  have t3' := SumsF.keep (c := a.call rt S m0) t2' E3 (by decide)
  refine sum_copyF L he W3.reach ⟨p3, W3.stop.1, W3.stop.2⟩ hKb (od := 12032) (o := 49864) (n := 576) u5 u6 u7 (by decide) (by decide) (by decide) (by decide) fun s4 A4 h4 E4 c4 ↦ ?_
  exact (M3.step E4 (by decide) (by decide) ((h4 .r13 rfl).trans M3.r13) (h4 .r15 rfl)).xor L hp he hT hj A4 hv (SumsF.keep (c := a.call rt S m0) s3' E4 (by decide)) (t3'.move c4) ((h4 .rbx rfl).trans u3) ((h4 .r14 rfl).trans u4)

/-- **One slot** (`7325`). -/
theorem SumI.turn (L : Lib (a.call rt S m0) Sl) (hp : NativeRustcX64.Placed ProverProveLayer.code k) (he : LEntry (a.call rt S m0)) (hT : 640 * a.X.T < 2 ^ 63) (hg : 0 < (min (nextL tw.layout (tw.bound ++ [ch])).m 4)) (hg4 : (min (nextL tw.layout (tw.bound ++ [ch])).m 4) ≤ 4) (hj : j < a.X.T)
    (hsl : SlotIs (min (nextL tw.layout (tw.bound ++ [ch])).m 4) sl v bf j d) (H : SumI rt S a i m0 lines P ch tw sp pf pv pw eb sl v bf d j σ st.data) (hpc : st.pc = Host.addrOf (k + 7325)) :
    Eventually (step1 Host.exe) (fun st' ↦ st'.pc = Host.addrOf (k + if j + 1 = a.X.T then 7347 else 7325) ∧ ∃ σ', SumI rt S a i m0 lines P ch tw sp pf pv pw eb sl v bf d (j + 1) σ' st'.data) st := by
  have no : ∀ {α : Prop} {b : Region}, b ∈ ([] : List Region) → α := fun h ↦ absurd h List.not_mem_nil
  have hKb : ∀ b ∈ suK a i P ch tw pw eb sl, KeptB (a.call rt S m0) (bufL (min (nextL tw.layout (tw.bound ++ [ch])).m 4) v bf a.X.T j ++ (sl, 640 * a.X.T) :: foldBl a i P ch tw pw eb) b := suK_kept fun b hb ↦ List.mem_append_right _ hb
  have hsK : KeptB (a.call rt S m0) (bufL (min (nextL tw.layout (tw.bound ++ [ch])).m 4) v bf a.X.T j ++ (sl, 640 * a.X.T) :: foldBl a i P ch tw pw eb) (sl, 640 * a.X.T) := .inl (List.mem_append_right _ (List.mem_cons_self ..))
  have M : SumM rt S a i m0 P ch tw pw eb sl d j st.data := ⟨H.eff, H.last, H.r13, H.r15⟩
  have hR1 : Reg1 (a.call rt S m0).dc st.data (sl + BitVec.ofNat 64 (640 * j), 640) := hsK.sub he H.pt.run H.pt.rsp H.pt.df (by decide) (by show 640 * j + 640 ≤ 640 * a.X.T; omega)
  refine H.pt.walkS hp he hpc 7332 (fx := []) (w := []) (r := [(sl + BitVec.ofNat 64 (640 * j), 640)]) ucRun rfl ⟨rfl, rfl⟩ ⟨rfl, trivial⟩ (fun _ h ↦ no h) (fun b hb ↦ List.mem_singleton.mp hb ▸ hR1) .nil (fun _ h ↦ no h)
    ⟨M.r13, trivial⟩ ⟨?_, trivial⟩ trivial trivial trivial fun T hTm s1 W1 p1 L1 ↦ ?_
  · show reg st.data .r15 = Env.base _ 1 + BitVec.ofInt 64 0
    rw [H.r15, Env.base_eq (b := sl + BitVec.ofNat 64 (640 * j)) (n := 640) rfl]
    exact (BitVec.add_zero _).symm
  obtain rfl := List.mem_singleton.mp hTm
  have E1 : Eff (a.call rt S m0) (suK a i P ch tw pw eb sl) [(0, 16)] st.data.dmem s1.data.dmem := walk_eff he H.pt.run L1 hKb fun _ h ↦ no h
  have q1 := W1.regs (.r13, .label "memcpy") (by simp [toUC, toCp])
  have q2 := W1.regs (.r15, .reg .r15) (by simp [toUC, toCp, keepRs])
  have q3 := W1.regs (.r14, .load 1 0 8) (by simp [toUC, toCp])
  have q4 := W1.regs (.rbx, .load 1 8 8) (by simp [toUC, toCp])
  have q5 := (W1.regs (.rdi, .ptr 0 49872) (by simp [toUC, toCp])).trans ((ev_ptr0 (c := a.call rt S m0) 49872).trans (lf_eq (a.call rt S m0) 49856).symm)
  have q6 : reg s1.data .rsi = sl + BitVec.ofNat 64 (640 * j + 16) := (W1.regs (.rsi, .bin .add .W64 (.reg .r15) (.lit 16)) (by simp [toUC, toCp])).trans (by
    show reg st.data .r15 + BitVec.ofNat 64 16 = _
    rw [H.r15, Prove.add_add_ofNat])
  have q7 := W1.regs (.rdx, .lit 584) (by simp [toUC, toCp])
  have hb1 : (sE st.data (a.call rt S m0) [] [] [(sl + BitVec.ofNat 64 (640 * j), 640)] (Host.addrOf (k + 7332)).toBitVec).base 1 = sl + BitVec.ofNat 64 (640 * j) := Env.base_eq (n := 640) rfl
  have M1 := M.step E1 (by decide) (by decide) q1 q2
  have hSl : Same (InRange sl (640 * a.X.T)) d st.data.dmem := H.eff.blk (b := (sl, 640 * a.X.T)) (List.mem_cons_self ..)
  have hSl1 : Same (InRange sl (640 * a.X.T)) d s1.data.dmem := M1.eff.blk (b := (sl, 640 * a.X.T)) (List.mem_cons_self ..)
  have hwd : ∀ {u x : Nat}, u + 8 ≤ 640 → WordAt d (sl + BitVec.ofNat 64 (640 * j + u)) 8 x → (Sym.load 1 u 8).eval (sE st.data (a.call rt S m0) [] [] [(sl + BitVec.ofNat 64 (640 * j), 640)] (Host.addrOf (k + 7332)).toBitVec) = BitVec.ofNat 64 x := fun {u x} hu hx ↦
    ProverX64V3Clmul.Trace.eval_load (r := 1) (off := u) (by
      rw [hb1, Prove.add_add_ofNat]
      exact wordSame hSl hx fun t ht ↦ by rw [Prove.add_add_ofNat]; exact inRange_of_lt _ (by omega))
  have hR2 : Reg1 (a.call rt S m0).dc s1.data (sl + BitVec.ofNat 64 (640 * j + 16), 584) := hsK.sub he p1.run p1.rsp p1.df (by decide) (by show 640 * j + 16 + 584 ≤ 640 * a.X.T; omega)
  refine sum_copy L he W1.reach ⟨p1, W1.stop.1, W1.stop.2⟩ hKb (od := 49856) (n := 584) q5 q6 q7 (by decide) (by decide) hR2.2.1 hR2.2.2.1 (fun q h1 h2 ↦ ?_) fun s2 A2 h2 E2 c2 ↦ ?_
  · obtain ⟨u, hu, rfl⟩ := eq_add_of_inRange h1
    exact hR2.2.2.2 _ h2 (by rw [lf_eq, Prove.add_add_ofNat]; exact inRange_of_lt _ (by omega))
  have M2 := M1.step E2 (by decide) (by decide) ((h2 .r13 rfl).trans M1.r13) (h2 .r15 rfl)
  have a2 := (SumsF.keep (c := a.call rt S m0) (SumsF.keep (c := a.call rt S m0) H.sums E1 (by decide)) E2 (by decide))
  have r14 := (h2 .r14 rfl).trans q3
  have rbx := (h2 .rbx rfl).trans q4
  refine A2.toBase.walkS hp he A2.pc 0 (fx := []) (w := []) (r := []) udRun rfl ⟨rfl, rfl⟩ trivial (fun _ h ↦ no h) (fun _ h ↦ no h) .nil (fun _ h ↦ no h) ⟨M2.r13, trivial⟩ trivial trivial trivial trivial fun T hTm s3 W3 p3 L3 ↦ ?_
  have E3 : ∀ {u cs rs}, T = { stop := .at u, conds := cs, regs := rs } → Eff (a.call rt S m0) (suK a i P ch tw pw eb sl) [(0, 16)] s2.data.dmem s3.data.dmem := by
    rintro u cs rs rfl
    exact walk_eff he A2.run L3 hKb fun _ h ↦ no h
  have c1 : ∀ b, (emC, b) ∈ T.conds → decide (reg s2.data .r14 = BitVec.ofNat 64 18446744073709551615) = b := fun b hb ↦ W3.conds (emC, b) hb
  have c0 : ∀ b, (ncC, b) ∈ T.conds → decide (reg s2.data .r14 &&& reg s2.data .r14 = BitVec.ofNat 64 0) = b := fun b hb ↦ W3.conds (ncC, b) hb
  have hpl : ∀ b ∈ suK a i P ch tw pw eb sl, KeptB (a.call rt S m0) ((sl, 640 * a.X.T) :: foldBl a i P ch tw pw eb) b := suK_kept fun _ h ↦ h
  cases hv : v j with
  | none =>
    have e14 : reg s2.data .r14 = BitVec.ofNat 64 18446744073709551615 := r14.trans (hwd (u := 0) (by decide) (hsl.1 hv))
    simp only [toUD, List.mem_cons, List.not_mem_nil, or_false] at hTm
    rcases hTm with e | e | e
    rotate_left
    · subst e; have := c1 false (by simp); rw [e14] at this; exact absurd this (by decide)
    · subst e; have := c1 false (by simp); rw [e14] at this; exact absurd this (by decide)
    have e3 := E3 e
    subst e
    have M3 := M2.step e3 (by decide) (by decide) (W3.regs (.r13, .label "memcpy") (by simp)) (W3.regs (.r15, .reg .r15) (by simp [keepRs]))
    have a3 := SumsF.keep (c := a.call rt S m0) a2 e3 (by decide)
    have hbl : bufL (min (nextL tw.layout (tw.bound ++ [ch])).m 4) v bf a.X.T j = bufL (min (nextL tw.layout (tw.bound ++ [ch])).m 4) v bf a.X.T (j + 1) := by rw [bufL_step hj, hv]; rfl
    rw [hbl] at p3 hKb
    refine (p3.walkS hp he W3.stop 7317 (fx := []) (w := []) (r := []) umRun rfl ⟨rfl, rfl⟩ trivial (fun _ h ↦ no h) (fun _ h ↦ no h) .nil (fun _ h ↦ no h) ⟨M3.r13, trivial⟩ trivial trivial trivial trivial fun T hTm s4 W4 p4 L4 ↦ ?_)
    obtain rfl := List.mem_singleton.mp hTm
    have E4 : Eff (a.call rt S m0) (suK a i P ch tw pw eb sl) [(0, 16)] s3.data.dmem s4.data.dmem := walk_eff he p3.run L4 hKb fun _ h ↦ no h
    have u1 := W4.regs (.r13, .label "memcpy") (by simp [toUM, toCp])
    have u2 := W4.regs (.r15, .reg .r15) (by simp [toUM, toCp, keepRs])
    have u3 := (W4.regs (.rbx, .ptr 0 3024) (by simp [toUM, toCp])).trans ((ev_ptr0 (c := a.call rt S m0) 3024).trans (lf_eq (a.call rt S m0) 3008).symm)
    have u4 := (W4.regs (.r12, .ptr 0 5328) (by simp [toUM, toCp])).trans ((ev_ptr0 (c := a.call rt S m0) 5328).trans (lf_eq (a.call rt S m0) 5312).symm)
    have u5 := (W4.regs (.rdi, .ptr 0 5328) (by simp [toUM, toCp])).trans ((ev_ptr0 (c := a.call rt S m0) 5328).trans (lf_eq (a.call rt S m0) 5312).symm)
    have u6 := (W4.regs (.rsi, .ptr 0 3024) (by simp [toUM, toCp])).trans ((ev_ptr0 (c := a.call rt S m0) 3024).trans (lf_eq (a.call rt S m0) 3008).symm)
    have u7 := W4.regs (.rdx, .lit 576) (by simp [toUM, toCp])
    have M4 := M3.step E4 (by decide) (by decide) u1 u2
    have a4 := SumsF.keep (c := a.call rt S m0) a3 E4 (by decide)
    have hacc : accS v j = accS v (j + 1) := by rw [accS_succ, hv]; funext x y; exact (Nat.xor_zero _).symm
    refine sum_copyF L he W4.reach ⟨p4, W4.stop.1, W4.stop.2⟩ hKb (od := 5312) (o := 3008) (n := 576) u5 u6 u7 (by decide) (by decide) (by decide) (by decide) fun s5 A5 h5 E5 c5 ↦ ?_
    exact ((M4.step E5 (by decide) (by decide) ((h5 .r13 rfl).trans M4.r13) (h5 .r15 rfl)).finish L hp he hT hj A5 (hacc ▸ a4.move c5) ((h5 .rbx rfl).trans u3) ((h5 .r12 rfl).trans u4)).mono fun _ h ↦ ⟨h.1, _, h.2⟩
  | some s =>
    have hF := hsl.2 s hv
    have e14 : reg s2.data .r14 = BitVec.ofNat 64 (4800 * (min (nextL tw.layout (tw.bound ++ [ch])).m 4)) := r14.trans (hwd (u := 0) (by decide) hF.cap)
    have ebx : reg s2.data .rbx = bf j := (rbx.trans (hwd (u := 8) (by decide) hF.buf)).trans (by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq])
    simp only [toUD, List.mem_cons, List.not_mem_nil, or_false] at hTm
    rcases hTm with e | e | e
    · subst e; have := c1 true (by simp); rw [e14, decide_eq_true_eq, ← BitVec.toNat_inj, nat64 (by omega), nat64 (by decide)] at this; omega
    · subst e; have := c0 true (by simp); rw [BitVec.and_self, e14, decide_eq_true_eq, ← BitVec.toNat_inj, nat64 (by omega), nat64 (by decide)] at this; omega
    have e3 := E3 e
    subst e
    have M3 := M2.step e3 (by decide) (by decide) (W3.regs (.r13, .label "memcpy") (by simp)) (W3.regs (.r15, .reg .r15) (by simp [keepRs]))
    have a3 := SumsF.keep (c := a.call rt S m0) a2 e3 (by decide)
    have t2 : SumsF m0 s2.data.dmem 49864 s := fun n hn ↦ wordAt_of_digits (ProverX64V3Clmul.Pool.FillEq.WordAt.lt64 (hF.sums n hn)) fun t ht ↦ by
      have h1 := (hF.sums n hn).byte ht
      have h2 : s2.data.dmem.get? (lf m0 (49856 + (8 + 8 * n + t))) = _ := c2 (8 + 8 * n + t) (by omega)
      rw [Prove.add_add_ofNat] at h1 h2
      rw [lf_add, show 49864 + 8 * n + t = 49856 + (8 + 8 * n + t) by omega, h2, show 640 * j + 16 + (8 + 8 * n + t) = 640 * j + 24 + 8 * n + t by omega, hSl1 _ (inRange_of_lt _ (by omega))]
      exact h1
    have t3 := SumsF.keep (c := a.call rt S m0) t2 e3 (by decide)
    have hbl : bufL (min (nextL tw.layout (tw.bound ++ [ch])).m 4) v bf a.X.T j = (bf j, 38400 * (min (nextL tw.layout (tw.bound ++ [ch])).m 4)) :: bufL (min (nextL tw.layout (tw.bound ++ [ch])).m 4) v bf a.X.T (j + 1) := by rw [bufL_step hj, hv]; rfl
    rw [hbl] at p3 hKb
    have hKb2 : ∀ b ∈ suK a i P ch tw pw eb sl, KeptB (a.call rt S m0) (bufL (min (nextL tw.layout (tw.bound ++ [ch])).m 4) v bf a.X.T (j + 1) ++ (sl, 640 * a.X.T) :: foldBl a i P ch tw pw eb) b := suK_kept fun b hb ↦ List.mem_append_right _ hb
    refine (p3.walkS hp he W3.stop 7338 (fx := [.got "free"]) (w := []) (r := []) unRun rfl ⟨rfl, rfl⟩ trivial (fun _ h ↦ no h) (fun _ h ↦ no h) .nil (fun _ h ↦ no h) ⟨M3.r13, trivial⟩ trivial trivial trivial trivial fun T hTm s4 W4 p4 L4 ↦ ?_)
    obtain rfl := List.mem_singleton.mp hTm
    have E4 : Eff (a.call rt S m0) (suK a i P ch tw pw eb sl) [(0, 16)] s3.data.dmem s4.data.dmem := walk_eff he p3.run L4 hKb fun _ h ↦ no h
    have u1 := W4.regs (.r13, .label "memcpy") (by simp [toUN])
    have u2 := W4.regs (.r15, .reg .r15) (by simp [toUN, keepRs])
    have u3 := (W4.regs (.rdi, .reg .rbx) (by simp [toUN])).trans ((W3.regs (.rbx, .reg .rbx) (by simp [keepRs])).trans ebx)
    have M4 := M3.step E4 (by decide) (by decide) u1 u2
    have a4 := SumsF.keep (c := a.call rt S m0) a3 E4 (by decide)
    have t4 := SumsF.keep (c := a.call rt S m0) t3 E4 (by decide)
    have A4 : AtCall k (a.call rt S m0) lines ([] ++ (bf j, 38400 * (min (nextL tw.layout (tw.bound ++ [ch])).m 4)) :: (bufL (min (nextL tw.layout (tw.bound ++ [ch])).m 4) v bf a.X.T (j + 1) ++ (sl, 640 * a.X.T) :: foldBl a i P ch tw pw eb)) sp pf pv σ "free" 7338 s4 := ⟨p4, W4.stop.1, W4.stop.2⟩
    refine A4.freeMid L he W4.reach u3 fun s5 σ5 A5 K5 _ ↦ ?_
    have E5 : Eff (a.call rt S m0) (suK a i P ch tw pw eb sl) [(0, 16)] s4.data.dmem s5.data.dmem := K5.lst.eff fun b hb q hq ↦ by
      refine ⟨(hKb b hb).keep he p4.run hq, fun hin ↦ ?_, id⟩
      rcases hKb2 b hb with h' | h'
      · exact A4.run.head_off he h' hq hin
      · exact (A4.run.block_off he (List.mem_cons_self ..) hin).2.2 ⟨b, h', hq⟩
    have M5 := M4.step E5 (by decide) (by decide) ((K5.regs .r13 rfl).trans M4.r13) (K5.regs .r15 rfl)
    have a5 := SumsF.keep (c := a.call rt S m0) a4 E5 (by decide)
    have t5 := SumsF.keep (c := a.call rt S m0) t4 E5 (by decide)
    refine A5.toBase.walkS hp he A5.pc 0 (fx := []) (w := []) (r := []) ueRun rfl ⟨rfl, rfl⟩ trivial (fun _ h ↦ no h) (fun _ h ↦ no h) .nil (fun _ h ↦ no h) ⟨M5.r13, trivial⟩ trivial trivial trivial trivial fun T hTm s6 W6 p6 L6 ↦ ?_
    obtain rfl := List.mem_singleton.mp hTm
    have E6 : Eff (a.call rt S m0) (suK a i P ch tw pw eb sl) [(0, 16)] s5.data.dmem s6.data.dmem := walk_eff he A5.run L6 hKb2 fun _ h ↦ no h
    exact ((M5.step E6 (by decide) (by decide) (W6.regs (.r13, .label "memcpy") (by simp [toUE])) (W6.regs (.r15, .reg .r15) (by simp [toUE, keepRs]))).add L hp he hT hj ⟨p6, W6.stop⟩ hv
      (SumsF.keep (c := a.call rt S m0) a5 E6 (by decide)) (SumsF.keep (c := a.call rt S m0) t5 E6 (by decide))).mono fun _ h ↦ ⟨h.1, _, h.2⟩

/-- **All the slots** from the `j`th on. -/
theorem SumI.all (L : Lib (a.call rt S m0) Sl) (hp : NativeRustcX64.Placed ProverProveLayer.code k) (he : LEntry (a.call rt S m0)) (hT : 640 * a.X.T < 2 ^ 63) (hg : 0 < (min (nextL tw.layout (tw.bound ++ [ch])).m 4)) (hg4 : (min (nextL tw.layout (tw.bound ++ [ch])).m 4) ≤ 4)
    (hsl : ∀ w < a.X.T, SlotIs (min (nextL tw.layout (tw.bound ++ [ch])).m 4) sl v bf w d) (n : Nat) : ∀ {j : Nat} {σ : RtState} {st : MachineState}, a.X.T = j + n + 1 → SumI rt S a i m0 lines P ch tw sp pf pv pw eb sl v bf d j σ st.data → st.pc = Host.addrOf (k + 7325) →
    Eventually (step1 Host.exe) (fun st' ↦ st'.pc = Host.addrOf (k + 7347) ∧ ∃ σ', SumI rt S a i m0 lines P ch tw sp pf pv pw eb sl v bf d a.X.T σ' st'.data) st := by
  induction n with
  | zero =>
    intro j σ st h1 H hpc
    refine (H.turn L hp he hT hg hg4 (by omega) (hsl j (by omega)) hpc).mono fun s ⟨h2, σ', h3⟩ ↦ ?_
    rw [ite_eq_left (by omega)] at h2
    rw [show j + 1 = a.X.T by omega] at h3
    exact ⟨h2, σ', h3⟩
  | succ n ih =>
    intro j σ st h1 H hpc
    refine (H.turn L hp he hT hg hg4 (by omega) (hsl j (by omega)) hpc).bind fun s ⟨h2, σ', h3⟩ ↦ ?_
    rw [ite_eq_right (by omega)] at h2
    exact ih (by omega) h3 h2

/-- The buffer is cleared, and the loop starts. -/
theorem FoldedCut.start {h : Bool} {x : LayerState} {padsW : Array WRow} (L : Lib (a.call rt S m0) Sl) (hp : NativeRustcX64.Placed ProverProveLayer.code k) (he : LEntry (a.call rt S m0)) (hT : 640 * a.X.T < 2 ^ 63) (hT1 : 1 ≤ a.X.T)
    (H : FoldedCut rt S a i m0 lines P h x ch tw padsW sp pf pv σ pw eb sl v bf st.data) (hpc : st.pc = Host.addrOf (k + 7231)) :
    Eventually (step1 Host.exe) (fun st' ↦ st'.pc = Host.addrOf (k + 7325) ∧ SumI rt S a i m0 lines P ch tw sp pf pv pw eb sl v bf st.data.dmem 0 σ st'.data) st := by
  have no : ∀ {α : Prop} {b : Region}, b ∈ ([] : List Region) → α := fun h ↦ absurd h List.not_mem_nil
  have hKb : ∀ b ∈ suK a i P ch tw pw eb sl, KeptB (a.call rt S m0) (bufL (min (nextL tw.layout (tw.bound ++ [ch])).m 4) v bf a.X.T 0 ++ (sl, 640 * a.X.T) :: foldBl a i P ch tw pw eb) b := suK_kept fun b hb ↦ List.mem_append_right _ hb
  have hfr := he.frameOk.1
  have hcl : (a.call rt S m0).l.toNat + 74480 ≤ 2 ^ 64 := hfr.frame_nw
  have hb : ((a.call rt S m0).l + BitVec.ofNat 64 3024).toNat = (a.call rt S m0).l.toNat + 3024 := hfr.base_add (o := 3024) (by show 3024 < 74480; decide)
  refine H.pt.walkS hp he hpc 7236 (fx := [.got "memset"]) (w := []) (r := []) uaRun rfl ⟨rfl, rfl⟩ trivial (fun _ h ↦ no h) (fun _ h ↦ no h) .nil (fun _ h ↦ no h) trivial trivial trivial trivial trivial fun T hTm s1 W1 p1 L1 ↦ ?_
  obtain rfl := List.mem_singleton.mp hTm
  have E1 : Eff (a.call rt S m0) (suK a i P ch tw pw eb sl) [(0, 16)] st.data.dmem s1.data.dmem := walk_eff he H.pt.run L1 hKb fun _ h ↦ no h
  have q1 := (W1.regs (.r12, .reg .r12) (by simp [toUA, keepRs])).trans H.r12
  have q2 := (W1.regs (.r13, .reg .r13) (by simp [toUA, keepRs])).trans H.r13
  have q3 := (W1.regs (.rbx, .ptr 0 3024) (by simp [toUA])).trans ((ev_ptr0 (c := a.call rt S m0) 3024).trans (lf_eq (a.call rt S m0) 3008).symm)
  have q4 : reg s1.data .rsi = 0#64 := W1.regs (.rsi, .lit 0) (by simp [toUA])
  have stk : ∀ q, InRange ((a.call rt S m0).l + BitVec.ofNat 64 3024) 576 q → skipK.Stk (a.call rt S m0).dc q := fun q hq ↦ by
    obtain ⟨j, hj, rfl⟩ := eq_add_of_inRange hq
    rw [Prove.add_add_ofNat]
    exact hfr.frame_stack (o := 3024 + j) (show _ < 74480 by omega)
  refine p1.run.memset L.memset L.fits he p1.rsp p1.df W1.stop.1 (p := (a.call rt S m0).l + BitVec.ofNat 64 3024) (n := 576) ((W1.regs (.rdi, .ptr 0 3024) (by simp [toUA])).trans (ev_ptr0 3024))
    (by rw [W1.regs (.rdx, .lit 576) (by simp [toUA])]; rfl) (by decide) (by unfold NoWrap; omega) (dr := [(0, 16), (3024, 3600)]) (fun q hq ↦ ?_) (List.mem_cons_self ..) fun s2 h1 h2 h3 L2 h5 ↦ ?_
  · obtain ⟨j, hj, rfl⟩ := eq_add_of_inRange hq
    exact .inl ⟨(3024, 3600), by simp, 3024 + j, by omega, by omega, by simp, by simp only; omega, Prove.add_add_ofNat ..⟩
  have E2 : Eff (a.call rt S m0) (suK a i P ch tw pw eb sl) [(0, 16), (3024, 3600)] s1.data.dmem s2.data.dmem := L2.eff fun b hb q hq ↦ by
    have hk := (hKb b hb).keep he p1.run hq
    exact ⟨hk, id, fun h ↦ hk.2.2 (stk q h)⟩
  have p2 : Base (a.call rt S m0) lines (bufL (min (nextL tw.layout (tw.bound ++ [ch])).m 4) v bf a.X.T 0 ++ (sl, 640 * a.X.T) :: foldBl a i P ch tw pw eb) sp pf pv σ 16 s2.data :=
    ⟨L2.rsp, (h2 .rbp rfl).trans p1.rbp, L2.df, saved_keep' he p1.run p1.saved L2 fun q hq ↦ hq.elim False.elim fun hq ↦ .inr (sub_in (b := ((a.call rt S m0).l, 74480)) (o := 3024) (n := 576) (by show 3024 + 576 ≤ 74480; decide) hq), h3⟩
  rw [q4] at h5
  have hz : SumsF m0 s2.data.dmem 3008 (accS v 0) := fun n hn ↦ by
    have := wordAt_zero (o := 8 * n) h5 (by omega)
    rw [show (a.call rt S m0).l + BitVec.ofNat 64 3024 = lf m0 3008 from (lf_eq (a.call rt S m0) 3008).symm, lf_add] at this
    exact this
  refine p2.walkS hp he (h1.trans W1.stop.2) 0 (fx := [.got "memcpy"]) (w := []) (r := []) ubRun rfl ⟨rfl, rfl⟩ trivial (fun _ h ↦ no h) (fun _ h ↦ no h) .nil (fun _ h ↦ no h) trivial trivial trivial trivial trivial fun T hTm s3 W3 p3 L3 ↦ ?_
  simp only [toUB, List.mem_cons, List.not_mem_nil, or_false] at hTm
  rcases hTm with rfl | rfl
  · have hc : decide (reg s2.data .r13 &&& reg s2.data .r13 = BitVec.ofNat 64 0) = true := W3.conds (t0C, true) (by simp)
    rw [BitVec.and_self, h2 .r13 rfl, q2, decide_eq_true_eq, ← BitVec.toNat_inj, nat64 (by omega), nat64 (by decide)] at hc
    omega
  have E3 : Eff (a.call rt S m0) (suK a i P ch tw pw eb sl) [(0, 16), (112, 120)] s2.data.dmem s3.data.dmem := walk_eff he p2.run L3 hKb fun _ h ↦ no h
  have E12 : Eff (a.call rt S m0) (suK a i P ch tw pw eb sl) suW st.data.dmem s2.data.dmem := (E1.mono (fun _ h ↦ h) (by decide)).trans (E2.mono (fun _ h ↦ h) (by decide))
  have v2 : FW m0 s2.data 512 sl.toNat := fwSame (E12.fr (R := [(512, 520)]) (by decide)) (by decide) H.vec.2
  have e5 := fl_eval64 (c := a.call rt S m0) (rs := [(gotAddr "memcpy", 8)]) (ro := [1]) (ret := (Host.addrOf (k + 0)).toBitVec) v2
  have w1 := W3.wordS (r := 0) (o := 96 + 16) (v := .bin .add .W64 (fL 512) (.reg .r12)) (b := (a.call rt S m0).l) (y := sl + BitVec.ofNat 64 (640 * a.X.T)) (by simp) rfl (by
    show (fL 512).eval _ + reg s2.data .r12 = _
    rw [h2 .r12 rfl, q1]
    exact congrArg (· + _) e5)
  refine .done _ ⟨W3.stop, p3, E12.trans (E3.mono (fun _ h ↦ h) (by decide)), fw_of (c := a.call rt S m0) w1, SumsF.keep (c := a.call rt S m0) hz E3 (by decide), (W3.regs (.rbx, .reg .rbx) (by simp [keepRs])).trans ((h2 .rbx rfl).trans q3),
    W3.regs (.r13, .label "memcpy") (by simp), ((W3.regs (.r15, fL 512) (by simp)).trans e5).trans (BitVec.add_zero _).symm⟩

/-- **The slots' sums** (`7231` to `7357`). -/
theorem FoldedCut.sums {h : Bool} {x : LayerState} {padsW : Array WRow} (L : Lib (a.call rt S m0) Sl) (hp : NativeRustcX64.Placed ProverProveLayer.code k) (he : LEntry (a.call rt S m0)) (hT : 640 * a.X.T < 2 ^ 63)
    (hm : 0 < (nextL tw.layout (tw.bound ++ [ch])).m) (hlive : (nextL tw.layout (tw.bound ++ [ch])).live ≤ (nextL tw.layout (tw.bound ++ [ch])).m)
    (hroom : 4800 * ((nextL tw.layout (tw.bound ++ [ch])).m * (nextL tw.layout (tw.bound ++ [ch])).segments) ≤ (half a (!h)).2) (H : FoldedCut rt S a i m0 lines P h x ch tw padsW sp pf pv σ pw eb sl v bf st.data) (hpc : st.pc = Host.addrOf (k + 7231)) :
    Eventually (step1 Host.exe) (fun st' ↦ st'.pc = Host.addrOf (k + 7357) ∧ ∃ σ', SummedCut rt S a i m0 lines P h x ch tw padsW sp pf pv σ' pw eb st'.data) st := by
  have no : ∀ {α : Prop} {b : Region}, b ∈ ([] : List Region) → α := fun h ↦ absurd h List.not_mem_nil
  obtain ⟨_, _, _, _, _, _, hT1⟩ := H.pt.run.disp.pub.topo
  have hT1 : 1 ≤ a.X.T := hT1
  refine (H.start L hp he hT hT1 hpc).bind fun s1 ⟨g1, I1⟩ ↦ (I1.all L hp he hT (by omega) (Nat.min_le_right _ _) H.slots (a.X.T - 1) (by omega) g1).bind fun s2 ⟨g2, σ2, I2⟩ ↦ ?_
  have P2 := I2.pt
  rw [show bufL (min (nextL tw.layout (tw.bound ++ [ch])).m 4) v bf a.X.T a.X.T = [] by unfold bufL; rw [Nat.sub_self]; rfl, List.nil_append] at P2
  have hKb : ∀ b ∈ suK a i P ch tw pw eb sl, KeptB (a.call rt S m0) ((sl, 640 * a.X.T) :: foldBl a i P ch tw pw eb) b := suK_kept fun _ h ↦ h
  have hK2 : ∀ b ∈ foldK a i P ch tw pw eb, KeptB (a.call rt S m0) (foldBl a i P ch tw pw eb) b := foldK_kept fun _ h ↦ h
  refine P2.walkS hp he g2 7352 (fx := [.got "free"]) (w := []) (r := []) ukRun rfl ⟨rfl, rfl⟩ trivial (fun _ h ↦ no h) (fun _ h ↦ no h) .nil (fun _ h ↦ no h) ⟨I2.r13, trivial⟩ trivial trivial trivial trivial fun T hTm s3 W3 p3 L3 ↦ ?_
  have v2 : FW m0 s2.data 480 a.X.T ∧ FW m0 s2.data 512 sl.toNat := ⟨fwSame (I2.eff.fr (R := [(480, 488)]) (by decide)) (by decide) H.vec.1, fwSame (I2.eff.fr (R := [(512, 520)]) (by decide)) (by decide) H.vec.2⟩
  simp only [toUK, List.mem_cons, List.not_mem_nil, or_false] at hTm
  rcases hTm with rfl | rfl
  · have hc : decide ((fL 480).eval (sE s2.data (a.call rt S m0) [.got "free"] [] [] (Host.addrOf (k + 7352)).toBitVec) = BitVec.ofNat 64 0) = true := W3.conds (v0C, true) (by simp)
    rw [show (fL 480).eval (sE s2.data (a.call rt S m0) [.got "free"] [] [] (Host.addrOf (k + 7352)).toBitVec) = _ from fl_eval (c := a.call rt S m0) v2.1, decide_eq_true_eq, ← BitVec.toNat_inj, nat64 (by omega), nat64 (by decide)] at hc
    omega
  have E3 : Eff (a.call rt S m0) (suK a i P ch tw pw eb sl) [(0, 16)] s2.data.dmem s3.data.dmem := walk_eff he P2.run L3 hKb fun _ h ↦ no h
  have u1 := W3.regs (.r13, .label "memcpy") (by simp)
  have u2 := (W3.regs (.rbx, .reg .rbx) (by simp [keepRs])).trans I2.rbx
  have u3 := (W3.regs (.rdi, fL 512) (by simp)).trans (fl_eval64 (c := a.call rt S m0) v2.2)
  have A3 : AtCall k (a.call rt S m0) lines ([] ++ (sl, 640 * a.X.T) :: foldBl a i P ch tw pw eb) sp pf pv σ2 "free" 7352 s3 := ⟨p3, W3.stop.1, W3.stop.2⟩
  refine A3.freeMid L he W3.reach u3 fun s4 σ4 A4 K4 _ ↦ ?_
  have E4 : Eff (a.call rt S m0) (foldK a i P ch tw pw eb) [(0, 16)] s3.data.dmem s4.data.dmem := K4.lst.eff fun b hb q hq ↦ by
    refine ⟨(hKb b (List.mem_cons_of_mem _ hb)).keep he p3.run hq, fun hin ↦ ?_, id⟩
    rcases hK2 b hb with h' | h'
    · exact A3.run.head_off he h' hq hin
    · exact (A3.run.block_off he (List.mem_cons_self ..) hin).2.2 ⟨b, h', hq⟩
  refine A4.toBase.walkS hp he A4.pc 7357 (fx := []) (w := []) (r := []) ulRun rfl ⟨rfl, rfl⟩ trivial (fun _ h ↦ no h) (fun _ h ↦ no h) .nil (fun _ h ↦ no h) ⟨(K4.regs .r13 rfl).trans u1, trivial⟩ trivial trivial trivial trivial fun T hTm s5 W5 p5 L5 ↦ ?_
  obtain rfl := List.mem_singleton.mp hTm
  have E5 : Eff (a.call rt S m0) (foldK a i P ch tw pw eb) [(0, 16)] s4.data.dmem s5.data.dmem := walk_eff he A4.run L5 hK2 fun _ h ↦ no h
  have a5 := SumsF.keep (c := a.call rt S m0) (SumsF.keep (c := a.call rt S m0) (SumsF.keep (c := a.call rt S m0) I2.sums E3 (by decide)) E4 (by decide)) E5 (by decide)
  refine sum_copyF L he W5.reach ⟨p5, W5.stop.1, W5.stop.2⟩ hK2 (od := 2432) (o := 3008) (n := 576) ((W5.regs (.rdi, .ptr 0 2448) (by simp [toUL, toCp])).trans ((ev_ptr0 (c := a.call rt S m0) 2448).trans (lf_eq (a.call rt S m0) 2432).symm))
    ((W5.regs (.rsi, .reg .rbx) (by simp [toUL, toCp])).trans ((K4.regs .rbx rfl).trans u2)) (W5.regs (.rdx, .lit 576) (by simp [toUL, toCp])) (by decide) (by decide) (by decide) (by decide) fun s6 A6 h6 E6 c6 ↦ ?_
  have E : Eff (a.call rt S m0) (foldK a i P ch tw pw eb) suW st.data.dmem s6.data.dmem := (I2.eff.mono (fun _ h ↦ List.mem_cons_of_mem _ h) (by decide)).trans ((E3.mono (fun _ h ↦ List.mem_cons_of_mem _ h) (by decide)).trans
    ((E4.mono (fun _ h ↦ h) (by decide)).trans ((E5.mono (fun _ h ↦ h) (by decide)).trans (E6.mono (fun _ h ↦ h) (by decide)))))
  have hR := H.keep.held
  refine .done _ ⟨A6.pc, σ4, A6.toBase, H.keep.congr (E.fr (by decide)) (fun q hq ↦ ?_) (E.blk (b := (eb, 24 * 2 ^ (taskPt a i tw ch).length)) (List.mem_cons_self ..)), H.total ▸ a5.move c6, rowsSame (E.blk (b := (a.table.1, 8 * a.table.2)) (by simp [foldK, allK])) H.rows fun u hu ↦ ?_⟩
  · rcases hq with hq | hq | hq
    · exact E.bls (fun b hb ↦ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_left _ hb))) q hq
    · exact E.blk (b := (a.table.1, 8 * a.table.2)) (by simp [foldK, allK]) q (hR.half_sub hq)
    · refine E.blk (b := (a.pads.1, 8 * a.pads.2)) (by simp [foldK, allK]) q ?_
      show InRange a.pads.1 (8 * a.pads.2) q
      rw [hR.sizes.2]
      exact hq
  · refine half_in hR.sizes.1 (!h) (inRange_of_lt _ (Nat.lt_of_lt_of_le hu ?_))
    have := Nat.mul_le_mul_left (nextL tw.layout (tw.bound ++ [ch])).segments hlive
    show 38400 * ((nextL tw.layout (tw.bound ++ [ch])).segments * (nextL tw.layout (tw.bound ++ [ch])).live) ≤ _
    rw [Nat.mul_comm _ (nextL tw.layout (tw.bound ++ [ch])).m] at this
    omega

end

end

#guard_axioms SumI.turn
#guard_axioms FoldedCut.sums

end ProverX64V3Clmul.KeccakGkr.ProveLayer.Round
