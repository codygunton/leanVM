module

public import ProverAsm.Runtime.X64.Topology.Stops
public import ProverAsm.Heavy
public import ProverAsm.Runtime.X64.Topology.PerfCores.IoErr
public import ProverAsm.Runtime.X64.Topology.PerfCores.Quota1.Entry
public import ProverAsm.Runtime.X64.Topology.PerfCores.Quota2.Loop
public meta import Bridge.ProverX64V3Clmul.Code.Pool.TopologyPerfCores
public meta import Bridge.ProverAsm.Statement.Runtime.Libc
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Runtime.X64.Topology.PerfCores.WalkState
import all Kraken.X64.Semantics

/-!
# `quota_v2` in `perf_cores`, and the quota's segment

`quota2_run`: from directive `476`, two buffers are allocated, the path is `/sys/fs/cgroup`, a `/` and the cgroup's path
(`e498_run` to `e1693_run`), and `exists` is asked for `cgroup.controllers` in it. If there is one, the parents follow
(`parents2_run`); else the buffers are freed (`e2325_run`). `quota_seg`: both versions, as the field `quota` of
`Segments`.

`Pre` is the state before the path's length is in the frame.
-/

namespace ProverAsm.Runtime.Topo.PerfCores

open NativeRustcX64 NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Runtime.Hrk ProverX64V3Clmul.Runtime
open ProverAsm.Runtime.Topo.HashSet hiding mul8 and_high
open NativeRustcX64.Sym hiding toNat_sub_of_le
open ProverX64V3Clmul.Pool.TopologyPerfCores (code jumpTargets)

@[expose] public section

/-- The words before the path's length is in the frame. -/
abbrev preW (u : JU) (C P D Q N : BitVec 64) : List (Nat × BitVec 64) :=
  (24, C) :: (32, P) :: (vecW 72 D Q N ++ u.ws)

/-- **The state before the path's length is in the frame.** -/
def Pre [Kraken.Labels] (rt : Runtime) (S : Nat) (σ0 : RtState) (tb : BitVec 64) (R : List Blk) (m0 : MachineData)
    (u : JU) (C P D Q N : BitVec 64) (m : MachineData) : Prop :=
  N.toNat ≤ D.toNat ∧ ∃ σ, Cr rt S σ0 tb R m0 8 σ (pL C P D Q u.B) (preW u C P D Q N) m

/-- The name `cgroup.controllers`. -/
abbrev controllersLabel : Label := ".Lanon.d74135bdccc798679365a46b1d65ca28.483"

end

set_option Elab.async false

sym_walk w476 := run code jumpTargets [] 476 (slotS "malloc")
sym_walk w479 := run code jumpTargets [2741] 479 (slotS "malloc")
sym_walk w486 := run code jumpTargets [498, 1593, 2751] 486
  (wst [840, 16] [] [(.rsp, .ptr 0 8)] [] [] [(.reg .r15, 1, 0)])
sym_walk w498 := run code jumpTargets [1661, 1667, 2708] 498
  (wst [840, 1] [1] [(.rsp, .ptr 0 8)] [] [] [(.load 0 104 8, 1, 0)])
sym_walk w1593 := run code jumpTargets [1672] 1593
  (wst [840, 1] [] [(.rsp, .ptr 0 8)] [] [] [(.reg .r15, 1, -14)])
sym_walk w1661 := run code jumpTargets [1667, 2708] 1661
  (wst [840, 1] [] [(.rsp, .ptr 0 8)] [] [] [(.reg .r15, 1, -14)])
sym_walk w1667 := run code jumpTargets [] 1667 (slotS "memcpy")
sym_walk w1671 := run code jumpTargets [1672] 1671 frameS
sym_walk w1672 := run code jumpTargets [1676, 1686] 1672 frameS
sym_walk w1676 := run code jumpTargets [1681, 1689, 2718] 1676 (wst [840, 1] [1] [(.rsp, .ptr 0 8)] [] []
  [(.bin .add .W64 (.bin .add .W64 (.reg .r15) (.reg .rbx)) (.lit 18446744073709551615), 1, 0)])
sym_walk w1681 := run code jumpTargets [1689] 1681
  (wst [840, 1] [] [(.rsp, .ptr 0 8)] [] [] [(.bin .add .W64 (.reg .r15) (.reg .rbx), 1, 0)])
sym_walk w1686 := run code jumpTargets [1689] 1686 frameS
sym_walk w1689 := run code jumpTargets [1693, 2698] 1689 frameS
sym_walk w1693 := run code jumpTargets [] 1693 (wst [840, 18, 18] [2] [(.rsp, .ptr 0 8)] [(controllersLabel, 2)] []
  [(.bin .add .W64 (.reg .r15) (.reg .rbx), 1, 0)])
sym_walk w1704 := run code jumpTargets [2325] 1704 frameS
sym_walk w1711 := run code jumpTargets [1718] 1711 frameS
sym_walk w2325 := run code jumpTargets [2338] 2325 frameS
sym_walk w2338 := run code jumpTargets [2343] 2338 (slotS "free")
sym_walk w2343 := run code jumpTargets [2348] 2343 (slotS "free")
sym_walk w2348 := run code jumpTargets [2362] 2348 frameS
sym_walk w2698 := run code jumpTargets [] 2698 frameS
sym_walk w2705 := run code jumpTargets [1693] 2705 frameS
sym_walk w2708 := run code jumpTargets [] 2708 frameS
sym_walk w2714 := run code jumpTargets [1667] 2714 frameS
sym_walk w2718 := run code jumpTargets [] 2718 frameS
sym_walk w2725 := run code jumpTargets [1681] 2725 frameS
sym_walk w2741 := run code jumpTargets [] 2741 frameS
sym_walk w2751 := run code jumpTargets [] 2751 frameS

public section

section
variable [Kraken.Labels] {rt : Runtime} {S : Nat} {σ0 : RtState} {tb : BitVec 64} {R : List Blk} {m0 m : MachineData}
  {u : JU} {C P E D Q N : BitVec 64}

omit [Kraken.Labels] in
theorem in_preW : ∀ q ∈ preW u C P D Q N, q.1 ∈ [24, 32] ++ ([72, 80, 88] ++ PerfCores.wk) := fun q hq ↦ by
  rcases List.mem_cons.mp hq with rfl | hq
  · simp
  rcases List.mem_cons.mp hq with rfl | hq
  · simp
  · exact List.mem_append_right _ (in72 u.wk q hq)

/-- The state with the path's length. -/
theorem Pre.pv (h : Pre rt S σ0 tb R m0 u C P D Q N m)
    (hw : WordAt m.dmem (HashSet.fr fsz m0 + BitVec.ofNat 64 40) 8 E.toNat) (hle : E.toNat ≤ C.toNat) :
    PV rt S σ0 tb R m0 u.B u.ws 8 C P E D Q N m := by
  obtain ⟨h1, σ, hC⟩ := h
  have hC := hC.addW hw
  refine ⟨⟨σ, hC.withFr (hC.fr.sub fun q hq ↦ ?_)⟩, hle, h1, u.wk⟩
  simp only [pW, vecW, List.cons_append, List.nil_append, List.mem_cons] at hq ⊢
  rcases hq with h | h | h | h | h | h | h <;> simp only [h, true_or, or_true]

/-- The state without it. -/
theorem PV.pre (h : PV rt S σ0 tb R m0 u.B u.ws 8 C P E D Q N m) : Pre rt S σ0 tb R m0 u C P D Q N m := by
  obtain ⟨σ, hC⟩ := h.cr
  refine ⟨h.le2, σ, hC.withFr (hC.fr.sub fun q hq ↦ ?_)⟩
  simp only [pW, vecW, List.cons_append, List.nil_append, List.mem_cons] at hq ⊢
  rcases hq with h | h | h | h | h | h <;> simp only [h, true_or, or_true]

/-- The state with the aligned address and its distance. -/
theorem PV.addL {al dl : BitVec 64} (h : PV rt S σ0 tb R m0 u.B (endW u.cb u.pb u.cg u.ag) 8 C P E D Q N m)
    (w1 : WordAt m.dmem (HashSet.fr fsz m0 + BitVec.ofNat 64 56) 8 al.toNat)
    (w2 : WordAt m.dmem (HashSet.fr fsz m0 + BitVec.ofNat 64 64) 8 dl.toNat) :
    PV rt S σ0 tb R m0 (JL.B ⟨u.cb, u.pb, u.cg, u.ag, al, dl⟩) (JL.ws ⟨u.cb, u.pb, u.cg, u.ag, al, dl⟩) 8 C P E D Q N
      m := by
  obtain ⟨σ, hC⟩ := h.cr
  have hC := (hC.addW w2).addW w1
  refine ⟨⟨σ, hC.withFr (hC.fr.sub fun q hq ↦ ?_)⟩, h.le, h.le2, JL.wk _⟩
  simp only [pW, vecW, List.cons_append, List.nil_append, List.mem_cons] at hq ⊢
  rcases hq with h | h | h | h | h | h | h | h | h | h <;> simp only [h, true_or, or_true]

omit [Kraken.Labels] in
/-- The cgroup's path's block is one of the state's. -/
theorem mem_ag : ∀ b ∈ bufBlk u.ag u.cg.toNat, b ∈ pL C P D Q u.B := fun _ h ↦
  List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ h))

end

section
variable [Host] {rt : Runtime} {S S' k : Nat} {σ0 σ : RtState} {tb : BitVec 64} {R : List Blk} {m0 : MachineData}
  {u : JU} {C P E D Q N : BitVec 64} {st : MachineState}

/-- **There is no such file**: the error is dropped, and the text and the path are freed. -/
theorem e2325_run (hp : NativeRustcX64.Placed code k) (hd : QuotaDeps rt S' tb) (he : Ent rt S σ0 tb m0) (hS : fsz + S' ≤ S)
    (h : PV rt S σ0 tb R m0 u.B u.ws 8 C P E D Q N st.data) (h15 : reg st.data .r15 = P)
    (hx : reg st.data .rax = 0#64 ∨ ∃ x : BitVec 64, IoErrOk x ∧
      WordAt st.data.dmem (HashSet.fr fsz m0 + BitVec.ofNat 64 336) 8 x.toNat) (hpc : st.pc = Host.addrOf (k + 2325)) :
    Eventually (step1 Host.exe) (QuotaEnd rt S k σ0 tb R m0) st := by
  have hS1 : fsz ≤ S := by omega
  have key : ∀ st1 : MachineState, PV rt S σ0 tb R m0 u.B u.ws 8 C P E D Q N st1.data → reg st1.data .r15 = P →
      st1.pc = Host.addrOf (k + 2338) → Eventually (step1 Host.exe) (QuotaEnd rt S k σ0 tb R m0) st1 := by
    intro st1 h1 e15 hs
    obtain ⟨σ, hC⟩ := h1.cr
    have hin : ∀ q ∈ (24, C) :: endW u.cb u.pb u.cg u.ag, q.1 ∈ [24] ++ wk := fun q hq ↦ by
      rcases List.mem_cons.mp hq with rfl | hq
      · simp
      · exact List.mem_append_right _ (u.wk q (List.mem_cons_of_mem _ hq))
    have hend : ∀ q ∈ endW u.cb u.pb u.cg u.ag, q.1 ∈ wk := fun q hq ↦ u.wk q (List.mem_cons_of_mem _ hq)
    refine Eventually.bind (Cr.freeIf (L' := bufBlk P C.toNat ++ u.B) (ex' := (24, C) :: endW u.cb u.pb u.cg u.ag) hp
      w2338 hd.free he hS hC hs (List.perm_append_comm_assoc _ _ _) (fun _ ↦ cap_zero (h1.ld (x := D) (by simp)))
      (fun _ ↦ h1.ld (x := Q) (by simp)) rfl rfl rfl [.r15] (by decide) (by decide +kernel) (fun q hq ↦ ?_)
      (missOk_in hin (by decide +kernel)) (keptOk_in hin (by decide +kernel))) fun st2 ⟨g1, ⟨σ1, hC1⟩, g3, _⟩ ↦ ?_
    · rcases List.mem_cons.mp hq with rfl | hq
      · simp
      · exact List.mem_append_right _ (List.mem_append_right _ (List.mem_cons_of_mem _ hq))
    have e152 := (g3 .r15 (List.mem_singleton_self _)).trans e15
    refine Eventually.bind (Cr.freeIf (L' := u.B) (ex' := endW u.cb u.pb u.cg u.ag) (v := .reg .r15)
        hp w2343 hd.free he hS hC1
      (g1.elim id id) (.refl _) (fun _ ↦ cap_zero (hC1.fr.load (x := C) (by simp))) (fun _ ↦ e152) rfl rfl rfl []
      (by decide) (by decide +kernel) (fun q hq ↦ List.mem_cons_of_mem _ hq) (missOk_in hend (by decide +kernel))
      (keptOk_in hend (by decide +kernel))) fun st3 ⟨g4, ⟨σ2, hC2⟩, _, _⟩ ↦ ?_
    exact Cr.step0 (j := 0) (ex' := endW u.cb u.pb u.cg u.ag) hp w2348 he hS1 hC2 (g4.elim id id) (by decide +kernel)
      ⟨hC2.fr.rsp, trivial⟩ trivial [] (by decide +kernel) rfl (fun _ h ↦ h) (missOk_in hend (by decide +kernel))
      ⟨fun st4 h4 ↦ close_run hp hd.free he hS (h4.cr 8 rfl) h4.pc, trivial⟩
  refine h.go0 hp w2325 he hS1 hpc 0 (by decide +kernel) [] (by decide +kernel) rfl (by decide +kernel)
    ⟨fun st1 h1 ↦ ?_, fun st1 h1 ↦ ?_, fun st1 h1 ↦ ?_, fun st1 h1 ↦ ?_, trivial⟩
  · exact key st1 (h1.pv rfl 8 rfl) ((h1.hm.rg .r15 _ rfl).trans h15) h1.pc
  · exact key st1 (h1.pv rfl 8 rfl) ((h1.hm.rg .r15 _ rfl).trans h15) h1.pc
  · exact key st1 (h1.pv rfl 8 rfl) ((h1.hm.rg .r15 _ rfl).trans h15) h1.pc
  · -- The destructor of a boxed error: there is none.
    refine absurd (boxed h1.hc.2.1 h1.hc.1) ?_
    have h5 := h1.hc.2.2.1
    rcases hx with h0 | ⟨x, hx, hw⟩
    · exfalso
      have e : (cenv m0 [] [] st.data (Host.addrOf (k + 0)).toBitVec).regs .rax = 0#64 := h0
      simp only [SBool.eval, Sym.eval, e] at h5
      revert h5
      decide
    · rw [show (Sym.load 0 336 8).eval (cenv m0 [] [] st.data (Host.addrOf (k + 0)).toBitVec) = x from
        (load_word rfl hw).trans (ofNat_self x)]
      exact hx

/-- **The aligned address**: the words that the parents' loop keeps. -/
theorem e1711_run (hp : NativeRustcX64.Placed code k) (hd : QuotaDeps rt S' tb) (he : Ent rt S σ0 tb m0) (hS : fsz + S' ≤ S)
    (h : PV rt S σ0 tb R m0 u.B u.ws 8 C P E D Q N st.data)
    (h13 : reg st.data .r13 = HashSet.fr fsz m0 + BitVec.ofNat 64 328) (hpc : st.pc = Host.addrOf (k + 1711)) :
    Eventually (step1 Host.exe) (QuotaEnd rt S k σ0 tb R m0) st := by
  have hS1 : fsz ≤ S := by omega
  have hfz : fsz = 832 := rfl
  have e1 := fr_off he.stk hS1 (o := 328) (by omega)
  have hlt := (rspOf m0).isLt
  have hsp := he.stk.1
  have hv : PV rt S σ0 tb R m0 u.B (endW u.cb u.pb u.cg u.ag) 8 C P E D Q N st.data :=
    h.less fun q hq ↦ List.mem_cons_of_mem _ hq
  have hin : ∀ q ∈ endW u.cb u.pb u.cg u.ag, q.1 ∈ [48, 104, 112, 120] := fun q hq ↦ by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl <;> simp
  refine hv.go0' hin hp w1711 he hS1 hpc 0 (by decide +kernel) [(0, 56, 72)] (by decide +kernel) rfl
    (by decide +kernel) ⟨fun st1 h1 ↦ ?_, trivial⟩
  obtain ⟨al, hal⟩ : ∃ a : BitVec 64, a = (HashSet.fr fsz m0 + BitVec.ofNat 64 328 + BitVec.ofNat 64 7) &&&
    BitVec.ofNat 64 18446744073709551608 := ⟨_, rfl⟩
  have ea : ∀ {ret : BitVec 64}, (Sym.bin .and .W64 (.ptr 0 335) (.lit 18446744073709551608)).eval
      (cenv m0 [] [] st.data ret) = al := fun {_} ↦ by
    rw [hal, addr_add]
    simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]
    rfl
  have w1 := word_written h1.hm (r := 0) (o := 56) (n := 8) (b := HashSet.fr fsz m0) (sz := 840) rfl (by decide)
    (v := .bin .and .W64 (.ptr 0 335) (.lit 18446744073709551608)) (by decide +kernel)
    (Nat.lt_of_lt_of_eq (BitVec.isLt _) (by decide))
  have w2 := word_written h1.hm (r := 0) (o := 64) (n := 8) (b := HashSet.fr fsz m0) (sz := 840) rfl (by decide)
    (v := .bin .sub .W64 (.bin .and .W64 (.ptr 0 335) (.lit 18446744073709551608)) (.reg .r13)) (by decide +kernel)
    (Nat.lt_of_lt_of_eq (BitVec.isLt _) (by decide))
  rw [ea] at w1
  rw [sub64, ea, cenv_reg, h13] at w2
  refine parents2_run hp hd he hS (l := ⟨u.cb, u.pb, u.cg, u.ag, al, al - (HashSet.fr fsz m0 + BitVec.ofNat 64 328)⟩)
    ⟨?_, ?_⟩ ((h1.pv rfl 8 rfl).addL w1 w2) h1.pc
  · show (al - _).toNat ≤ 7
    rw [hal]
    exact up8 (by omega) rfl
  · show al = _ + (al - _)
    rw [BitVec.add_comm, BitVec.sub_add_cancel]

/-- **`exists`' answer.** -/
theorem e1704_run (hp : NativeRustcX64.Placed code k) (hd : QuotaDeps rt S' tb) (he : Ent rt S σ0 tb m0) (hS : fsz + S' ≤ S)
    (h : PV rt S σ0 tb R m0 u.B u.ws 8 C P E D Q N st.data) (h15 : reg st.data .r15 = P)
    (h13 : reg st.data .r13 = HashSet.fr fsz m0 + BitVec.ofNat 64 328)
    (ht : WordAt st.data.dmem (HashSet.fr fsz m0 + BitVec.ofNat 64 328) 1 0 ∨
      (WordAt st.data.dmem (HashSet.fr fsz m0 + BitVec.ofNat 64 328) 1 1 ∧
        ∃ x : BitVec 64, IoErrOk x ∧ WordAt st.data.dmem (HashSet.fr fsz m0 + BitVec.ofNat 64 336) 8 x.toNat))
    (hpc : st.pc = Host.addrOf (k + 1704)) :
    Eventually (step1 Host.exe) (QuotaEnd rt S k σ0 tb R m0) st := by
  have hx : ∀ {ret : BitVec 64}, (Sym.un (.zext .W8) .W32 (.load 0 328 1)).eval (cenv m0 [] [] st.data ret) = 0#64 ∨
      ∃ x : BitVec 64, IoErrOk x ∧ WordAt st.data.dmem (HashSet.fr fsz m0 + BitVec.ofNat 64 336) 8 x.toNat :=
    fun {ret} ↦ ht.imp (fun h0 ↦ by
      have e : (cenv m0 [] [] st.data ret).load 0 328 1 = 0#64 := load_word rfl h0
      simp only [Sym.eval, e]
      decide) And.right
  refine h.go0 hp w1704 he (by omega) hpc 1711 (by decide +kernel) [(0, 0, 8)] (by decide +kernel) rfl
    (by decide +kernel) ⟨fun st1 h1 ↦ ?_, fun st1 h1 ↦ ?_, fun st1 h1 ↦ ?_, trivial⟩
  · exact e2325_run hp hd he hS (h1.pv rfl 8 rfl) ((h1.hm.rg .r15 _ rfl).trans h15)
      (hx.imp (h1.hm.rg .rax _ rfl).trans (by rw [h1.ro rfl]; exact id)) h1.pc
  · exact e2325_run hp hd he hS (h1.pv rfl 8 rfl) ((h1.hm.rg .r15 _ rfl).trans h15)
      (hx.imp (h1.hm.rg .rax _ rfl).trans (by rw [h1.ro rfl]; exact id)) h1.pc
  · refine Eventually.bind ((h1.pv rfl 0 rfl).pop hd.pop he hS h1.pc (h1.hm.rg .rdi _ rfl)) fun st2 h2 ↦ ?_
    rcases h2 with ⟨g1, _, E2, g3, _⟩ | h2
    swap
    · exact .done _ (.inr h2)
    exact e1711_run hp hd he hS g3 ((g1.2 .r13 rfl).trans ((h1.hm.rg .r13 _ rfl).trans h13)) g1.1

/-- **`cgroup.controllers` is appended** to the path. -/
theorem e1693_run (hp : NativeRustcX64.Placed code k) (hd : QuotaDeps rt S' tb) (he : Ent rt S σ0 tb m0) (hS : fsz + S' ≤ S)
    (h : PV rt S σ0 tb R m0 u.B u.ws 8 C P E D Q N st.data) (h15 : reg st.data .r15 = P) (hbx : reg st.data .rbx = E)
    (hroom : E.toNat + 18 ≤ C.toNat) (hpc : st.pc = Host.addrOf (k + 1693)) :
    Eventually (step1 Host.exe) (QuotaEnd rt S k σ0 tb R m0) st := by
  have hS1 : fsz ≤ S := by omega
  have hCl := C.isLt
  obtain ⟨σ, hC⟩ := h.cr
  have hb : (P, C.toNat) ∈ pL C P D Q u.B := mem_path _ (mem_buf (by omega))
  have hwin := hC.blkWin he hb (k := 18) (by decide) hroom E.isLt
  have hin : ∀ p, InRange (P + BitVec.ofNat 64 E.toNat) 18 p → InBlks (pL C P D Q u.B) p := fun p hp ↦ by
    obtain ⟨x, hx, rfl⟩ := inRange_off hp
    exact ⟨_, hb, by rw [addr_add]; exact Hrk.inRange_at (hC.blkRd hb).2 (show E.toNat + x < C.toNat by omega)⟩
  have hc : ((Kraken.label! controllersLabel).toBitVec, 18) ∈ topoImageReads := own_img (by simp [topoImageOwn])
  have hwin2 : Win S m0 st.data ((Kraken.label! controllersLabel).toBitVec, 18) :=
    he.img_win hC.body.kept hc (Nat.succ_pos 17)
  have hap : Apart (P + BitVec.ofNat 64 E.toNat) 18 (Kraken.label! controllersLabel).toBitVec 18 :=
    apart_of_off (by decide) (by decide) hwin.2.2.1 hwin2.2.2.1 fun i hi hq ↦
      he.named_zone (.inl ⟨_, hc, hq⟩) (hC.body.zone _ (hin _ (Hrk.inRange_at hwin.2.2.1 hi)))
  have ev : ∀ Ws Rs ret, (Sym.bin .add .W64 (.lit 18) (.reg .rbx)).eval (cenv m0 Ws Rs st.data ret) =
      BitVec.ofNat 64 18 + E := fun _ _ _ ↦ add64.trans (congrArg (BitVec.ofNat 64 18 + ·) hbx)
  have nE : (BitVec.ofNat 64 18 + E).toNat = 18 + E.toNat := by
    rw [nadd (by rw [nlit (by decide)]; omega), nlit (by decide)]
  refine h.step u.wk hp w1693 he hS1 [(P + BitVec.ofNat 64 E.toNat, 18)] [((Kraken.label! controllersLabel).toBitVec,
    18)] hpc (j := 1704) (by decide +kernel) rfl ⟨rfl, rfl, rfl, trivial⟩ (fun r hr ↦ ?_) (List.pairwise_singleton _ _)
    (fun w hw r hr ↦ ?_) ⟨rfl, trivial⟩ (fun _ h ↦ nomatch h)
    ⟨alias0 (by rw [add64, cenv_reg, cenv_reg, h15, hbx, ofNat_self]; rfl), trivial⟩ trivial
    [(0, 0, 8), (0, 40, 48), (1, 0, 18)] (by decide +kernel) rfl (by decide +kernel) (fun w hw p hp ↦ ?_)
    ⟨fun st1 h1 ↦ ?_, trivial⟩
  · simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact hwin
    · exact hwin2
  · rw [List.mem_singleton] at hw hr
    subst hw hr
    exact hap
  · rw [List.mem_singleton] at hw
    subst hw
    exact hin p hp
  have hv := h1.pvE 0 (.bin .add .W64 (.lit 18) (.reg .rbx)) _ rfl (by decide +kernel) (ev _ _ _) (by rw [nE]; omega)
  refine Eventually.bind (hv.fsExists hd.fsExists he hS h1.pc (h1.hm.rg .rdi _ rfl)
    ((h1.hm.rg .rsi _ rfl).trans h15) ((h1.hm.rg .rdx _ rfl).trans (ev _ _ _))) fun st2 h2 ↦ ?_
  rcases h2 with ⟨g1, _, g3, g4⟩ | h2
  swap
  · exact .done _ (.inr h2)
  exact e1704_run hp hd he hS g3 ((g1.2 .r15 rfl).trans ((h1.hm.rg .r15 _ rfl).trans h15))
    ((g1.2 .r13 rfl).trans (h1.hm.rg .r13 _ rfl)) g4 g1.1

/-- **Room for `cgroup.controllers`.** -/
theorem e1689_run (hp : NativeRustcX64.Placed code k) (hd : QuotaDeps rt S' tb) (he : Ent rt S σ0 tb m0) (hS : fsz + S' ≤ S)
    (h : PV rt S σ0 tb R m0 u.B u.ws 8 C P E D Q N st.data) (h15 : reg st.data .r15 = P) (hbx : reg st.data .rbx = E)
    (hax : reg st.data .rax = C) (hpc : st.pc = Host.addrOf (k + 1689)) :
    Eventually (step1 Host.exe) (QuotaEnd rt S k σ0 tb R m0) st := by
  have hS1 : fsz ≤ S := by omega
  have hle := h.le
  have es : ∀ ret, ((Sym.bin .sub .W64 (.reg .rax) (.reg .rbx)).eval (cenv m0 [] [] st.data ret)).toNat =
      C.toNat - E.toNat := fun ret ↦ by rw [sub64, cenv_reg, cenv_reg, hax, hbx, nsub hle]
  refine h.go0 hp w1689 he hS1 hpc 0 (by decide +kernel) [] (by decide +kernel) rfl (by decide +kernel)
    ⟨fun st1 h1 ↦ ?_, fun st1 h1 ↦ ?_, trivial⟩
  all_goals
    have ebx := (h1.hm.rg .rbx _ rfl).trans hbx
    have e15 := (h1.hm.rg .r15 _ rfl).trans h15
  · have h2 := ule64 h1.hc.1
    rw [es] at h2
    have h2 : C.toNat - E.toNat ≤ 17 := h2
    refine (h1.pv rfl 8 rfl).go0 hp w2698 he hS1 h1.pc 2705 (by decide +kernel) [(0, 0, 8)] (by decide +kernel) rfl
      (by decide +kernel) ⟨fun st2 h3 ↦ ?_, trivial⟩
    refine Eventually.bind ((h3.pv rfl 0 rfl).reserve (n := 18) hd.reserve he hS h3.pc (h3.hm.rg .rdi _ rfl)
      ((h3.hm.rg .rsi _ rfl).trans ebx) (congrArg BitVec.toNat (h3.hm.rg .rdx _ rfl)) (h3.hm.rg .rcx _ rfl)
      (h3.hm.rg .r8 _ rfl) (by omega) fun h ↦ absurd h (by decide)) fun st3 h4 ↦ ?_
    rcases h4 with ⟨g1, _, C', P', g3, g4, _⟩ | h4
    swap
    · exact .done _ (.inr h4)
    exact g3.go0 hp w2705 he hS1 g1.1 0 (by decide +kernel) [] (by decide +kernel) rfl (by decide +kernel)
      ⟨fun st4 h5 ↦ e1693_run hp hd he hS (h5.pv rfl 8 rfl) ((h5.hm.rg .r15 _ rfl).trans (g3.ld (by simp)))
        ((h5.hm.rg .rbx _ rfl).trans (g3.ld (by simp))) g4 h5.pc, trivial⟩
  · have h2 := ugt64 h1.hc.1
    rw [es] at h2
    have h2 : 17 < C.toNat - E.toNat := h2
    exact e1693_run hp hd he hS (h1.pv rfl 8 rfl) e15 ebx (by omega) h1.pc

/-- **A `/` is written.** -/
theorem e1681_run (hp : NativeRustcX64.Placed code k) (hd : QuotaDeps rt S' tb) (he : Ent rt S σ0 tb m0) (hS : fsz + S' ≤ S)
    (h : PV rt S σ0 tb R m0 u.B u.ws 8 C P E D Q N st.data) (h15 : reg st.data .r15 = P) (hbx : reg st.data .rbx = E)
    (hax : reg st.data .rax = C) (hlt : E.toNat < C.toNat) (hpc : st.pc = Host.addrOf (k + 1681)) :
    Eventually (step1 Host.exe) (QuotaEnd rt S k σ0 tb R m0) st := by
  have hCl := C.isLt
  have nE : (E + BitVec.ofNat 64 1).toNat = E.toNat + 1 := ninc (by omega)
  have ev : ∀ Ws ret, (Sym.bin .add .W64 (.reg .rbx) (.lit 1)).eval (cenv m0 Ws [] st.data ret) =
      E + BitVec.ofNat 64 1 := fun _ _ ↦ add64.trans (congrArg (· + BitVec.ofNat 64 1) hbx)
  refine h.goW hp w1681 he (by omega) hpc 0 (by decide +kernel) (by decide) (o := E.toNat) hlt (fun ret ↦ alias0 (by
    rw [add64, cenv_reg, cenv_reg, h15, hbx, ofNat_self])) [(0, 40, 48), (1, 0, 1)] (by decide +kernel) rfl
    (by decide +kernel) ⟨fun st1 h1 ↦ ?_, trivial⟩
  exact e1689_run hp hd he hS (h1.pvE 8 (.bin .add .W64 (.reg .rbx) (.lit 1)) _ rfl (by decide +kernel) (ev _ _)
    (by rw [nE]; exact hlt)) ((h1.hm.rg .r15 _ rfl).trans h15) ((h1.hm.rg .rbx _ rfl).trans (ev _ _))
    ((h1.hm.rg .rax _ rfl).trans hax) h1.pc

/-- **The path's end**: `E` bytes, a `/` last or not. -/
theorem e1672_run (hp : NativeRustcX64.Placed code k) (hd : QuotaDeps rt S' tb) (he : Ent rt S σ0 tb m0) (hS : fsz + S' ≤ S)
    (h : Pre rt S σ0 tb R m0 u C P D Q N st.data) (h15 : reg st.data .r15 = P)
    (hE : reg st.data .rdx + reg st.data .rbx = E) (hle : E.toNat ≤ C.toNat) (hpc : st.pc = Host.addrOf (k + 1672)) :
    Eventually (step1 Host.exe) (QuotaEnd rt S k σ0 tb R m0) st := by
  have hS1 : fsz ≤ S := by omega
  obtain ⟨hN, σ, hC⟩ := h
  have ev : ∀ {ret : BitVec 64}, (Sym.bin .add .W64 (.reg .rdx) (.reg .rbx)).eval (cenv m0 [] [] st.data ret) = E :=
    fun {_} ↦ add64.trans hE
  refine Cr.step0 (j := 0) (ex' := preW u C P D Q N) hp w1672 he hS1 hC hpc (by decide +kernel) ⟨hC.fr.rsp, trivial⟩
    trivial [(0, 40, 48)] (by decide +kernel) rfl (fun _ h ↦ h) (missOk_in in_preW (by decide +kernel))
    ⟨fun st1 h1 ↦ ?_, fun st1 h1 ↦ ?_, trivial⟩
  all_goals
    have hv : PV rt S σ0 tb R m0 u.B u.ws 8 C P E D Q N st1.data := Pre.pv ⟨hN, σ, h1.cr 8 rfl⟩ (h1.word (o := 40)
      (v := .bin .add .W64 (.reg .rdx) (.reg .rbx)) (by decide) (by decide +kernel) ev) hle
    have e15 := (h1.hm.rg .r15 _ rfl).trans h15
    have ebx : reg st1.data .rbx = E := (h1.hm.rg .rbx _ rfl).trans ev
  · -- No path at all.
    have h0 : E = 0#64 := ev.symm.trans (of_decide_eq_true (eq64.symm.trans h1.hc.1))
    exact hv.go0 hp w1686 he hS1 h1.pc 0 (by decide +kernel) [] (by decide +kernel) rfl (by decide +kernel)
      ⟨fun st2 h2 ↦ e1689_run hp hd he hS (h2.pv rfl 8 rfl) ((h2.hm.rg .r15 _ rfl).trans e15)
        ((h2.hm.rg .rbx _ rfl).trans h0.symm) ((h2.hm.rg .rax _ rfl).trans (hv.ld (by simp))) h2.pc, trivial⟩
  have h0 : 0 < E.toNat := Nat.pos_of_ne_zero fun h0 ↦ of_decide_eq_false (eq64.symm.trans h1.hc.1)
    (ev.trans (BitVec.eq_of_toNat_eq h0))
  have hEl := E.isLt
  have hE1 : BitVec.ofNat 64 (E.toNat - 1) = E + 18446744073709551615#64 := by
    apply BitVec.eq_of_toNat_eq
    rw [nlit (by omega), nneg (N := 18446744073709551615) (j := 1) (by decide) (by decide) h0]
  have hin : InBlks (pL C P D Q u.B) (P + BitVec.ofNat 64 (E.toNat - 1)) := by
    obtain ⟨σ, hC⟩ := hv.cr
    obtain ⟨b, h4, h5⟩ := hC.in_buf (P := P) (c := C.toNat) (i := E.toNat - 1) mem_path (by omega)
    exact ⟨b, mem_path _ h4, h5⟩
  refine hv.goR hp w1676 he hS1 h1.pc 0 (by decide +kernel) hin (fun ret ↦ alias0 (by
    rw [add64, add64, cenv_reg, cenv_reg, e15, ebx, hE1, BitVec.add_assoc]
    rfl)) [] (by decide +kernel) rfl (by decide +kernel) ⟨fun st4 h4 ↦ ?_, fun st4 h4 ↦ ?_, fun st4 h4 ↦ ?_, trivial⟩
  all_goals
    have hv4 := h4.pv rfl 8 rfl
    have ebx4 := (h4.hm.rg .rbx _ rfl).trans ebx
    have e154 := (h4.hm.rg .r15 _ rfl).trans e15
    have eax4 := (h4.hm.rg .rax _ rfl).trans (hv.ld (o := 24) (x := C) (by simp))
  · exact e1689_run hp hd he hS hv4 e154 ebx4 eax4 h4.pc
  · -- The buffer is full.
    have h5 : C = E := (hv.ld (o := 24) (x := C) (by simp)).symm.trans
      ((of_decide_eq_true (eq64.symm.trans h4.hc.1)).trans ebx)
    refine hv4.go0 hp w2718 he hS1 h4.pc 2725 (by decide +kernel) [(0, 0, 8)] (by decide +kernel) rfl
      (by decide +kernel) ⟨fun st5 h6 ↦ ?_, trivial⟩
    refine Eventually.bind ((h6.pv rfl 0 rfl).reserve (n := 1) hd.reserve he hS h6.pc (h6.hm.rg .rdi _ rfl)
      ((h6.hm.rg .rsi _ rfl).trans ebx4) (congrArg BitVec.toNat (h6.hm.rg .rdx _ rfl)) (h6.hm.rg .rcx _ rfl)
      (h6.hm.rg .r8 _ rfl) (by rw [h5]; exact Nat.lt_succ_self _) fun h ↦ absurd h (by decide)) fun st6 h7 ↦ ?_
    rcases h7 with ⟨f1, _, C', P', f3, f4, _⟩ | h7
    swap
    · exact .done _ (.inr h7)
    exact f3.go0 hp w2725 he hS1 f1.1 0 (by decide +kernel) [] (by decide +kernel) rfl (by decide +kernel)
      ⟨fun st7 h8 ↦ e1681_run hp hd he hS (h8.pv rfl 8 rfl) ((h8.hm.rg .r15 _ rfl).trans (f3.ld (by simp)))
        ((h8.hm.rg .rbx _ rfl).trans (f3.ld (by simp))) ((h8.hm.rg .rax _ rfl).trans (f3.ld (by simp))) f4 h8.pc,
        trivial⟩
  · refine e1681_run hp hd he hS hv4 e154 ebx4 eax4 (Nat.lt_of_le_of_ne hle fun h5 ↦ ?_) h4.pc
    exact of_decide_eq_false (eq64.symm.trans h4.hc.1) ((hv.ld (o := 24) (x := C) (by simp)).trans
      ((BitVec.eq_of_toNat_eq h5).symm.trans ebx.symm))

/-- **The cgroup's path is appended.** -/
theorem e1667_run (hp : NativeRustcX64.Placed code k) (hd : QuotaDeps rt S' tb) (he : Ent rt S σ0 tb m0) (hS : fsz + S' ≤ S)
    (hu : u.len.toNat ≤ u.cg.toNat) (h0 : 0 < u.len.toNat) (h : PV rt S σ0 tb R m0 u.B u.ws 8 C P E D Q N st.data)
    (h15 : reg st.data .r15 = P) (hbx : reg st.data .rbx = E) (hdx : reg st.data .rdx = u.len)
    (hroom : E.toNat + u.len.toNat ≤ C.toNat) (hpc : st.pc = Host.addrOf (k + 1667)) :
    Eventually (step1 Host.exe) (QuotaEnd rt S k σ0 tb R m0) st := by
  have hS1 : fsz ≤ S := by omega
  have hCl := C.isLt
  refine h.goS hp w1667 he hS1 hpc (.inl (by simp [runtimeSyms])) 1671 (by decide +kernel) [(0, 0,
    8)] (by decide +kernel) rfl (by decide +kernel) ⟨fun st1 h1 ↦ ?_, trivial⟩
  have hv := h1.pv rfl 0 rfl
  have esi : reg st1.data .rsi = u.ag := (h1.hm.rg .rsi _ rfl).trans (h.ld (by simp))
  refine Eventually.bind (hv.cpy hd.memcpy he hS h1.pc (o := E.toNat) (n := u.len.toNat) h0 hroom
    ((h1.hm.rg .rdi _ rfl).trans (by rw [add64, cenv_reg, cenv_reg, h15, hbx, ofNat_self]))
    (congrArg BitVec.toNat ((h1.hm.rg .rdx _ rfl).trans hdx)) (fun σ hC ↦ ?_) (fun i hi hq ↦ ?_))
    fun st2 ⟨g1, _, g3⟩ ↦ ?_
  · have := (hC.bufC (o := 0) (n := u.len.toNat) he hS mem_ag (by omega)).1
    rw [BitVec.add_zero] at this
    rwa [esi]
  · obtain ⟨σ, hC⟩ := hv.cr
    rw [esi] at hq
    refine hC.apart2 (tk := bufBlk P C.toNat) (.refl _) hq ?_
    obtain ⟨b, h3, h4⟩ := hC.in_buf (P := u.ag) (c := u.cg.toNat) (i := i) mem_ag (by omega)
    exact ⟨b, List.mem_append_right _ (List.mem_append_right _ h3), h4⟩
  refine g3.go0 hp w1671 he hS1 g1.1 0 (by decide +kernel) [] (by decide +kernel) rfl (by decide +kernel)
    ⟨fun st3 h3 ↦ ?_, trivial⟩
  refine e1672_run hp hd he hS (h3.pv rfl 8 rfl).pre
    ((h3.hm.rg .r15 _ rfl).trans ((g1.2 .r15 rfl).trans ((h1.hm.rg .r15 _ rfl).trans h15))) (E := u.len + E) ?_
    (by rw [nadd (by omega)]; omega) h3.pc
  rw [show reg st3.data .rdx = _ from (h3.hm.rg .rdx _ rfl).trans (g3.ld (x := u.len) (by simp)),
    show reg st3.data .rbx = _ from (h3.hm.rg .rbx _ rfl).trans ((g1.2 .rbx rfl).trans ((h1.hm.rg .rbx _ rfl).trans
      hbx))]

/-- **Room for the cgroup's path.** -/
theorem e2708_run (hp : NativeRustcX64.Placed code k) (hd : QuotaDeps rt S' tb) (he : Ent rt S σ0 tb m0) (hS : fsz + S' ≤ S)
    (hu : u.len.toNat ≤ u.cg.toNat) (h0 : 0 < u.len.toNat) (h : PV rt S σ0 tb R m0 u.B u.ws 8 C P E D Q N st.data)
    (hbx : reg st.data .rbx = E) (hdx : reg st.data .rdx = u.len) (hroom : C.toNat < E.toNat + u.len.toNat)
    (hpc : st.pc = Host.addrOf (k + 2708)) : Eventually (step1 Host.exe) (QuotaEnd rt S k σ0 tb R m0) st := by
  have hS1 : fsz ≤ S := by omega
  refine h.go0 hp w2708 he hS1 hpc 2714 (by decide +kernel) [(0, 0, 8)] (by decide +kernel) rfl
    (by decide +kernel) ⟨fun st5 h6 ↦ ?_, trivial⟩
  refine Eventually.bind ((h6.pv rfl 0 rfl).reserve (n := u.len.toNat) hd.reserve he hS h6.pc (h6.hm.rg .rdi _ rfl)
    ((h6.hm.rg .rsi _ rfl).trans hbx) (congrArg BitVec.toNat ((h6.hm.rg .rdx _ rfl).trans hdx))
    (h6.hm.rg .rcx _ rfl) (h6.hm.rg .r8 _ rfl) hroom fun h ↦ ⟨(u.ag, u.cg.toNat), mem_ag _ (mem_buf (by omega)),
      by simp only; omega⟩) fun st6 h7 ↦ ?_
  rcases h7 with ⟨f1, _, C', P', f3, f4, _⟩ | h7
  swap
  · exact .done _ (.inr h7)
  exact f3.go0 hp w2714 he hS1 f1.1 0 (by decide +kernel) [] (by decide +kernel) rfl (by decide +kernel)
    ⟨fun st7 h8 ↦ e1667_run hp hd he hS hu h0 (h8.pv rfl 8 rfl) ((h8.hm.rg .r15 _ rfl).trans (f3.ld (by simp)))
      ((h8.hm.rg .rbx _ rfl).trans (f3.ld (by simp))) ((h8.hm.rg .rdx _ rfl).trans (f3.ld (by simp))) f4 h8.pc,
      trivial⟩

omit [Host] in
/-- `r15` and `14(%r15)`. -/
theorem alias14 : P = P + BitVec.ofNat 64 14 + BitVec.ofInt 64 (-14) := by
  rw [show BitVec.ofInt 64 (-14) = 18446744073709551602#64 by decide]
  bv_omega

/-- **Is the cgroup's path absolute?** -/
theorem e498_run (hp : NativeRustcX64.Placed code k) (hd : QuotaDeps rt S' tb) (he : Ent rt S σ0 tb m0) (hS : fsz + S' ≤ S)
    (hu : u.len.toNat ≤ u.cg.toNat) (h0 : 0 < u.len.toNat) (h : Pre rt S σ0 tb R m0 u 128#64 P D Q N st.data)
    (h15 : reg st.data .r15 = P) (hdx : reg st.data .rdx = u.len) (hpc : st.pc = Host.addrOf (k + 498)) :
    Eventually (step1 Host.exe) (QuotaEnd rt S k σ0 tb R m0) st := by
  have hS1 : fsz ≤ S := by omega
  obtain ⟨hN, σ, hC⟩ := h
  have n128 : (128#64).toNat = 128 := rfl
  have hwin := hC.blkWin he (mem_ag _ (mem_buf (p := u.ag) (by omega : 0 < u.cg.toNat))) (k := 1) (o := 0) (by decide)
    (by omega) (by decide)
  refine Cr.rd1 (j := 0) (ex' := preW u 128#64 P D Q N) hp w498 he hS1 hC hpc (by decide +kernel) hwin
    (alias0 ((hC.fr.load (x := u.ag) (by simp)).trans (BitVec.add_zero _).symm)) [(0, 40, 48)] (by decide +kernel) rfl
    (fun _ h ↦ h) (missOk_in in_preW (by decide +kernel)) ⟨fun st1 h1 ↦ ?_, fun st1 h1 ↦ ?_, fun st1 h1 ↦ ?_, trivial⟩
  all_goals
    have hC1 := h1.cr 8 rfl
    have e15 := (h1.hm.rg .r15 _ rfl).trans h15
    have edx := (h1.hm.rg .rdx _ rfl).trans hdx
  · -- It is not: a `/` goes before it.
    have hb : (P, 128) ∈ pL 128#64 P D Q u.B := mem_path _ (mem_buf (by decide))
    have hwin2 := hC1.blkWin he hb (k := 1) (o := 14) (by decide) (by decide) (by decide)
    refine Cr.wr1 (j := 0) (ex' := preW u 128#64 P D Q N) hp w1661 he hS1 hC1 h1.pc (by decide +kernel) hwin2
      (fun p hp ↦ ⟨_, hb, inRange_piece (show 14 + 1 ≤ 128 by decide) hp⟩) (by rw [cenv_reg, e15]; exact alias14)
      [(0, 40, 48), (1, 0, 1)] (by decide +kernel) rfl (fun _ h ↦ h) (missOk_in in_preW (by decide +kernel))
      ⟨fun st2 h2 ↦ ?_, fun st2 h2 ↦ ?_, trivial⟩
    all_goals
      have hv : PV rt S σ0 tb R m0 u.B u.ws 8 128#64 P 15#64 D Q N st2.data := Pre.pv ⟨hN, σ, h2.cr 8 rfl⟩
        (h2.word (o := 40) (v := .lit 15) (by decide) (by decide +kernel) rfl) (by decide)
      have edx2 := (h2.hm.rg .rdx _ rfl).trans edx
      have n15 : (15#64).toNat = 15 := rfl
    · have h3 := gt64 h2.hc.1
      rw [cenv_reg, edx] at h3
      have h3 : 113 < u.len.toNat := h3
      exact e2708_run hp hd he hS hu h0 hv (h2.hm.rg .rbx _ rfl) edx2 (by omega) h2.pc
    · have h3 := le_max h2.hc.1
      rw [cenv_reg, edx] at h3
      have h3 : u.len.toNat ≤ 113 := h3
      exact e1667_run hp hd he hS hu h0 hv ((h2.hm.rg .r15 _ rfl).trans e15) (h2.hm.rg .rbx _ rfl) edx2 (by omega)
        h2.pc
  all_goals
    have hv : PV rt S σ0 tb R m0 u.B u.ws 8 128#64 P 0#64 D Q N st1.data := Pre.pv ⟨hN, σ, hC1⟩
      (h1.word (o := 40) (v := .lit 0) (by decide) (by decide +kernel) rfl) (by decide)
    have n0 : (0#64).toNat = 0 := rfl
  · have h3 := of_decide_eq_true (ult64.symm.trans h1.hc.1)
    rw [cenv_reg, hdx] at h3
    have h3 : u.len.toNat < 129 := h3
    exact e1667_run hp hd he hS hu h0 hv e15 (h1.hm.rg .rbx _ rfl) edx (by omega) h1.pc
  · have h3 := le64 h1.hc.1
    rw [cenv_reg, hdx] at h3
    have h3 : 129 ≤ u.len.toNat := h3
    exact e2708_run hp hd he hS hu h0 hv (h1.hm.rg .rbx _ rfl) edx (by omega) h1.pc

/-- **cgroup v2's quota**, from directive `476`. -/
theorem quota2_run (hp : NativeRustcX64.Placed code k) (hd : QuotaDeps rt S' tb) (he : Ent rt S σ0 tb m0) (hS : fsz + S' ≤ S)
    (hu : u.len.toNat ≤ u.cg.toNat) (hC : Cr rt S σ0 tb R m0 8 σ u.B u.ws st.data)
    (hpc : st.pc = Host.addrOf (k + 476)) : Eventually (step1 Host.exe) (QuotaEnd rt S k σ0 tb R m0) st := by
  have hS1 : fsz ≤ S := by omega
  refine Cr.slot (j := 479) (ex' := u.ws) hp w476 he hS1 hC (.inl (by simp [runtimeSyms])) hpc (by decide +kernel)
    [(0, 0, 8)] (by decide +kernel) rfl (fun _ h ↦ h) (missOk_in u.wk (by decide +kernel)) ⟨fun st1 h1 ↦ ?_, trivial⟩
  refine Eventually.bind ((h1.cr 0 rfl).malloc hd.malloc he hS h1.pc (n := 128) (congrArg BitVec.toNat
    (h1.hm.rg .rdi _ rfl)) (by decide) (pcOk_in u.wk (by decide +kernel))) fun st2 ⟨g1, _, σ2, g2⟩ ↦ ?_
  have ms : missOk (kept u.ws) [(0, 0, 8), (0, 24, 40)] = true := missOk_in u.wk (by decide +kernel)
  rcases g2 with ⟨h0, hC2⟩ | ⟨h0, hC2⟩
  · refine Cr.slot (j := 486) (ex' := u.ws) hp w479 he hS1 hC2 (.inl (by simp [runtimeSyms])) g1 (by decide +kernel)
      [(0, 0, 8), (0, 24, 40)] (by decide +kernel) rfl (fun _ h ↦ h) ms ⟨fun st3 h3 ↦ ?_, fun st3 h3 ↦ ?_, trivial⟩
    · exact (stop_run .quota2Path rfl (fun _ h ↦ h) hp w2741 he hS1 (h3.cr 8 rfl) h3.pc rfl (by decide +kernel)).mono
        fun _ h ↦ .inr h
    · exact absurd h0 (ne64 h3.hc.1)
  refine Cr.slot (j := 486) (ex' := u.ws) hp w479 he hS1 hC2 (.inl (by simp [runtimeSyms])) g1 (by decide +kernel)
    [(0, 0, 8), (0, 24, 40)] (by decide +kernel) rfl (fun _ h ↦ h) ms ⟨fun st3 h3 ↦ ?_, fun st3 h3 ↦ ?_, trivial⟩
  · exact absurd (zero64 h3.hc.1) h0
  have hC3 := ((h3.cr 0 rfl).addW (h3.word (o := 32) (v := .reg .rax) (x := reg st2.data .rax) (by decide)
    (by decide +kernel) rfl)).addW (h3.word (o := 24) (v := .lit 128) (x := 128#64) (by decide) (by decide +kernel) rfl)
  have hin : ∀ q ∈ (24, 128#64) :: (32, reg st2.data .rax) :: u.ws, q.1 ∈ [24, 32] ++ wk := fun q hq ↦ by
    rcases List.mem_cons.mp hq with rfl | hq
    · simp
    rcases List.mem_cons.mp hq with rfl | hq
    · simp
    · exact List.mem_append_right _ (u.wk q hq)
  refine Eventually.bind (hC3.malloc hd.malloc he hS h3.pc (n := 20) (congrArg BitVec.toNat (h3.hm.rg .rdi _ rfl))
    (by decide) (pcOk_in hin (by decide +kernel))) fun st4 ⟨d1, d2, σ4, d3⟩ ↦ ?_
  have ms4 : missOk (kept ((24, 128#64) :: (32, reg st2.data .rax) :: u.ws)) [(0, 72, 96), (1, 0, 16)] = true :=
    missOk_in hin (by decide +kernel)
  have e15 : reg st4.data .r15 = reg st2.data .rax := (d2 .r15 rfl).trans (h3.hm.rg .r15 _ rfl)
  have ha : ∀ {ret : BitVec 64}, (Sym.reg .r15).eval (cenv m0 [(reg st2.data .rax + BitVec.ofNat 64 0, 16)] [] st4.data
      ret) = reg st2.data .rax + BitVec.ofNat 64 0 + BitVec.ofInt 64 0 := fun {_} ↦
    alias0 (e15.trans (BitVec.add_zero _).symm)
  rcases d3 with ⟨e0, hC4⟩ | ⟨e0, hC4⟩
  · have hb : (reg st2.data .rax, 128) ∈ (reg st2.data .rax, 128) :: u.B := List.mem_cons_self
    refine Cr.wr1 (j := 0) (ex' := _) hp w486 he hS1 hC4 d1 (by decide +kernel)
      (hC4.blkWin he hb (k := 16) (o := 0) (by decide) (by decide) (by decide))
      (fun p hp ↦ ⟨_, hb, inRange_piece (show 0 + 16 ≤ 128 by decide) hp⟩) ha [(0, 72, 96), (1, 0,
      16)] (by decide +kernel) rfl
      (fun _ h ↦ h) ms4 ⟨fun st5 h5 ↦ ?_, fun st5 h5 ↦ ?_, fun st5 h5 ↦ ?_, trivial⟩
    · exact (stop_run .quota2Mount rfl (fun _ h ↦ h) hp w2751 he hS1 (h5.cr 8 rfl) h5.pc rfl (by decide +kernel)).mono
        fun _ h ↦ .inr h
    · exact absurd e0 (ne64 h5.hc.2.1)
    · exact absurd e0 (ne64 h5.hc.2.1)
  have hb : (reg st2.data .rax, 128) ∈ (reg st4.data .rax, 20) :: (reg st2.data .rax, 128) :: u.B :=
    List.mem_cons_of_mem _ List.mem_cons_self
  refine Cr.wr1 (j := 0) (ex' := (24, 128#64) :: (32, reg st2.data .rax) :: u.ws) hp w486 he hS1 hC4 d1
    (by decide +kernel) (hC4.blkWin he hb (k := 16) (o := 0) (by decide) (by decide) (by decide))
    (fun p hp ↦ ⟨_, hb, inRange_piece (show 0 + 16 ≤ 128 by decide) hp⟩) ha [(0, 72, 96), (1, 0,
    16)] (by decide +kernel) rfl
    (fun _ h ↦ h) ms4 ⟨fun st5 h5 ↦ ?_, fun st5 h5 ↦ ?_, fun st5 h5 ↦ ?_, trivial⟩
  · exact absurd (zero64 h5.hc.1) e0
  all_goals
    have hC5 := ((h5.cr 8 rfl).addW (h5.word (o := 88) (v := .lit 0) (x := 0#64) (by decide) (by decide +kernel)
      rfl)).addW (h5.word (o := 80) (v := .reg .rax) (x := reg st4.data .rax) (by decide) (by decide +kernel) rfl)
    have hC5 := hC5.addW (h5.word (o := 72) (v := .lit 20) (x := 20#64) (by decide) (by decide +kernel) rfl)
    have hv : Pre rt S σ0 tb R m0 u 128#64 (reg st2.data .rax) 20#64 (reg st4.data .rax) 0#64 st5.data := by
      refine ⟨by decide, σ4, (hC5.withFr (hC5.fr.sub fun q hq ↦ ?_)).reorder (List.Perm.swap _ _ _)⟩
      simp only [preW, vecW, List.cons_append, List.nil_append, List.mem_cons] at hq ⊢
      rcases hq with h | h | h | h | h | h <;> simp only [h, true_or, or_true]
    have e155 := (h5.hm.rg .r15 _ rfl).trans e15
    have elen : ∀ {Ws : List Blk} {ret : BitVec 64}, (Sym.load 0 16 8).eval (cenv m0 Ws [] st4.data ret) = u.len :=
      fun {_ _} ↦ hC4.fr.load (x := u.len) (by simp)
    have edx : reg st5.data .rdx = u.len := (h5.hm.rg .rdx _ rfl).trans elen
  · -- An empty path.
    have hl : u.len = 0#64 := elen.symm.trans (zero64 h5.hc.1)
    obtain ⟨hN, σ, hC6⟩ := hv
    have hb : (reg st2.data .rax, 128) ∈ pL 128#64 (reg st2.data .rax) 20#64 (reg st4.data .rax) u.B :=
      mem_path _ (mem_buf (by decide))
    refine Cr.wr1 (j := 0) (ex' := preW u 128#64 (reg st2.data .rax) 20#64 (reg st4.data .rax) 0#64) hp w1593 he hS1 hC6
      h5.pc (by decide +kernel) (hC6.blkWin he hb (k := 1) (o := 14) (by decide) (by decide) (by decide))
      (fun p hp ↦ ⟨_, hb, inRange_piece (show 14 + 1 ≤ 128 by decide) hp⟩) (by rw [cenv_reg, e155]; exact alias14)
      [(1, 0, 1)] (by decide +kernel) rfl (fun _ h ↦ h) (missOk_in in_preW (by decide +kernel))
      ⟨fun st6 h6 ↦ ?_, trivial⟩
    refine e1672_run hp hd he hS ⟨hN, σ, h6.cr 8 rfl⟩ ((h6.hm.rg .r15 _ rfl).trans e155) (E := 15#64) ?_ (by decide)
      h6.pc
    rw [show reg st6.data .rdx = _ from (h6.hm.rg .rdx _ rfl).trans (edx.trans hl),
      show reg st6.data .rbx = 15#64 from h6.hm.rg .rbx _ rfl]
    rfl
  · refine e498_run hp hd he hS hu (Nat.pos_of_ne_zero fun h0 ↦ ne64 h5.hc.1 ?_) hv e155 edx h5.pc
    rw [elen]
    exact BitVec.eq_of_toNat_eq h0

/-- **The quota's segment**, `Segments.quota`. -/
theorem quota_seg (hp : NativeRustcX64.Placed code k) (hd : QuotaDeps rt S' tb) (hS : fsz + S' ≤ S) :
    Seg rt S tb (fun σ0 R m0 ↦ QuotaIn rt S k σ0 tb R m0) (fun σ0 R m0 ↦ QuotaEnd rt S k σ0 tb R m0) := by
  rintro σ0 R m0 he - st ⟨j, hj, cap, p, c, q, len, ⟨hpc, σ, hC⟩, hlen⟩
  let u : JU := ⟨len, cap, p, c, q⟩
  have hC1 : Cr rt S σ0 tb R m0 8 σ u.B u.ws st.data := hC.withFr (hC.fr.sub fun x hx ↦ by
    simp only [JU.ws, endW, List.mem_cons, List.not_mem_nil, or_false] at hx ⊢
    rcases hx with h | h | h | h | h <;> simp only [h, u, true_or, or_true])
  rcases hj with rfl | rfl
  · exact quota2_run hp hd he hS (u := u) hlen hC1 hpc
  · have hstr := he.img.2.2.2.2.2.2.2.2.2.2.2.2.1
    exact quota1_run hp hd.malloc hd.free hd.fsExists hd.memcpy hd.reserve hd.mount0 hd.mount1 hd.findMount hd.pop
      hd.startsWith hd.quotaRead (hstr (_, quotaName) (by simp [topoStrings, quotaName]))
      (hstr (_, periodName) (by simp [topoStrings, periodName])) he hS (u := u) hlen hC1 hpc

end

end

#guard_axioms quota_seg

end ProverAsm.Runtime.Topo.PerfCores
