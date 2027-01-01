module

public import ProverAsm.Runtime.X64.Topology.PerfCores.Quota1.State
public import ProverAsm.Runtime.X64.Topology.PerfCores.IoErr
public meta import Bridge.ProverX64V3Clmul.Code.Pool.TopologyPerfCores
public meta import Bridge.ProverAsm.Statement.Runtime.Libc
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Runtime.X64.Topology.PerfCores.WalkState
import all Kraken.X64.Semantics

/-!
# `quota_v1` in `perf_cores`: one place

From directive `1468` or `1570`, with the mount point in the registers, to the call of `exists` and its answer
(`TryEnd`): the mount point is copied into the path, then a `/` if it does not end in one, then the rest of the
cgroup's path, which replaces it if it starts with a `/`. `eN_run` starts at directive `N`; the last one is first.
-/

namespace ProverAsm.Runtime.Topo.PerfCores

open NativeRustcX64 NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Runtime.Hrk ProverX64V3Clmul.Runtime
open ProverAsm.Runtime.Topo.HashSet hiding mul8 and_high
open NativeRustcX64.Sym hiding toNat_sub_of_le
open ProverX64V3Clmul.Pool.TopologyPerfCores (code jumpTargets)

set_option Elab.async false

sym_walk w1468 := run code jumpTargets [1474] 1468 (slotS "memcpy")
sym_walk w1474 := run code jumpTargets [1477, 1498] 1474 frameS
sym_walk w1477 := run code jumpTargets [1483, 1502] 1477
  (wst [840, 1] [1] [(.rsp, .ptr 0 8)] [] []
    [(.bin .add .W64 (.bin .add .W64 (.load 0 32 8) (.reg .r13)) (.lit 18446744073709551615), 1, 0)])
sym_walk w1483 := run code jumpTargets [1488, 1504] 1483
  (wst [840, 1] [1] [(.rsp, .ptr 0 8)] [] [] [(.load 0 56 8, 1, 0)])
sym_walk w1488 := run code jumpTargets [1520, 1561] 1488 frameS
sym_walk w1498 := run code jumpTargets [1483, 1504] 1498 frameS
sym_walk w1502 := run code jumpTargets [1504] 1502 frameS
sym_walk w1504 := run code jumpTargets [1509, 1514, 1580] 1504 frameS
sym_walk w1509 := run code jumpTargets [1514] 1509
  (wst [840, 1] [] [(.rsp, .ptr 0 8)] [] [] [(.bin .add .W64 (.load 0 32 8) (.reg .r13), 1, 0)])
sym_walk w1514 := run code jumpTargets [1520, 1528, 1561] 1514 frameS
sym_walk w1520 := run code jumpTargets [] 1520 (slotS "memcpy")
sym_walk w1527 := run code jumpTargets [1530] 1527 frameS
sym_walk w1528 := run code jumpTargets [1530] 1528 frameS
sym_walk w1530 := run code jumpTargets [] 1530 frameS
sym_walk w1537 := run code jumpTargets [1555, 1597] 1537 frameS
sym_walk w1555 := run code jumpTargets [1442] 1555 (slotS "free")
sym_walk w1560 := run code jumpTargets [1442] 1560 frameS
sym_walk w1561 := run code jumpTargets [] 1561 frameS
sym_walk w1568 := run code jumpTargets [1520] 1568 frameS
sym_walk w1570 := run code jumpTargets [] 1570 frameS
sym_walk w1577 := run code jumpTargets [1468] 1577 frameS
sym_walk w1580 := run code jumpTargets [] 1580 frameS
sym_walk w1587 := run code jumpTargets [1509] 1587 frameS

public section

section
variable [Host] {rt : Runtime} {S S' k : Nat} {σ0 : RtState} {tb : BitVec 64} {R : List Blk} {m0 : MachineData} {u : JU}
  {v : JV} {C P E D Q N : BitVec 64} {st : MachineState}

/-- **The place is done**: the mount point's block is freed. -/
theorem e1555_run (hp : NativeRustcX64.Placed code k) (hfr : FreeSpec rt S') (he : Ent rt S σ0 tb m0) (hS : fsz + S' ≤ S)
    (h : JB rt S σ0 tb R m0 u v 8 C P E D Q N st.data) (hb : reg st.data .rbp = P) (hpc : st.pc = Host.addrOf (k +
    1555)) :
    Eventually (step1 Host.exe) (Miss rt S k σ0 tb R m0 u v.i) st := by
  obtain ⟨σ, hC⟩ := h.1.pv.cr
  refine Eventually.bind (Cr.freeIf (L' := pL C P D Q u.B) (ex' := pW C P E D Q N u.ws) hp w1555 hfr he hS hC hpc
    mnt_perm (fun _ ↦ mnt_cap h.1.mt.cap h.1.r14) (fun _ ↦ h.1.pv.ld (by simp)) rfl rfl rfl [.r15, .rbp] (by decide)
    (by decide +kernel) (pW_sub fun _ h ↦ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h))
    (missOk_in (in24 u.wk) (by decide +kernel)) (keptOk_in (in24 u.wk) (by decide +kernel)))
    fun st1 ⟨g1, g2, g3, _⟩ ↦ ?_
  have e1 := (g3 .r15 (by simp)).trans h.2.2
  have e2 := (g3 .rbp (by simp)).trans hb
  have hv : PV rt S σ0 tb R m0 u.B u.ws 8 C P E D Q N st1.data := ⟨g2, h.1.pv.le, h.1.pv.le2, u.wk⟩
  rcases g1 with g1 | g1
  · exact .done _ ⟨g1, e1, C, P, E, D, Q, N, hv, e2⟩
  · exact hv.go0 hp w1560 he (by omega) g1 0 (by decide +kernel) [] (by decide +kernel) rfl (by decide +kernel)
      ⟨fun st2 h2 ↦ .done _ ⟨h2.pc, (h2.hm.regs .r15 _ rfl).trans e1, C, P, E, D, Q, N, h2.pv rfl 8 rfl,
        (h2.hm.regs .rbp _ rfl).trans e2⟩, trivial⟩

/-- **`exists`' answer.** -/
theorem e1537_run (hp : NativeRustcX64.Placed code k) (hfr : FreeSpec rt S') (he : Ent rt S σ0 tb m0) (hS : fsz + S' ≤ S)
    (h : JB rt S σ0 tb R m0 u v 8 C P E D Q N st.data) (hb : reg st.data .rbp = P)
    (ht : WordAt st.data.dmem (HashSet.fr fsz m0 + BitVec.ofNat 64 328) 1 0 ∨
      (WordAt st.data.dmem (HashSet.fr fsz m0 + BitVec.ofNat 64 328) 1 1 ∧
        ∃ x : BitVec 64, IoErrOk x ∧ WordAt st.data.dmem (HashSet.fr fsz m0 + BitVec.ofNat 64 336) 8 x.toNat))
    (hpc : st.pc = Host.addrOf (k + 1537)) : Eventually (step1 Host.exe) (TryEnd rt S k σ0 tb R m0 u v.i) st := by
  refine h.1.pv.go0 hp w1537 he (by omega) hpc 0 (by decide +kernel) [] (by decide +kernel) rfl (by decide +kernel)
    ⟨fun st1 h1 ↦ ?_, fun st1 h1 ↦ ?_, fun st1 h1 ↦ ?_, fun st1 h1 ↦ ?_, fun st1 h1 ↦ ?_, fun st1 h1 ↦ ?_,
      fun st1 h1 ↦ ?_, fun st1 h1 ↦ ?_, fun st1 h1 ↦ ?_, trivial⟩
  all_goals first
    | exact (e1555_run hp hfr he hS (h.walk h1 (fun _ ↦ rfl) (h1.pv rfl 8 rfl) (by decide)) ((h1.hm.regs .rbp _ rfl).trans hb) h1.pc).mono
          fun _ h ↦ .inr (.inl h)
    | exact .done _ (.inl ⟨h1.pc, v, C, P, E, D, Q, N, (h.walk h1 (fun _ ↦ rfl) (h1.pv rfl 8 rfl) (by decide)).1⟩)
    | -- The destructor of a boxed error: there is none.
      refine absurd (boxed h1.hc.2.1 h1.hc.1) ?_
      have h5 := h1.hc.2.2.1
      rcases ht with h0 | ⟨_, x, hx, hw⟩
      · exfalso
        have e : (cenv m0 [] [] st.data (Host.addrOf (k + 0)).toBitVec).load 0 328 1 = 0#64 := load_word rfl h0
        simp only [SBool.eval, Sym.eval, e] at h5
        revert h5
        decide
      · rw [show (Sym.load 0 336 8).eval (cenv m0 [] [] st.data (Host.addrOf (k + 0)).toBitVec) = x from
          (load_word rfl hw).trans (ofNat_self x)]
        exact hx

/-- **The call of `exists`**, for the whole path. -/
theorem e1530_run (hp : NativeRustcX64.Placed code k) (hfr : FreeSpec rt S') (hex : FsExistsSpec rt S' tb) (he : Ent rt S σ0 tb m0)
    (hS : fsz + S' ≤ S) (h : JB rt S σ0 tb R m0 u v 8 C P E D Q N st.data) (hb : reg st.data .rbp = P)
    (h13 : reg st.data .r13 = E) (hle : E.toNat + v.rl.toNat ≤ C.toNat) (hpc : st.pc = Host.addrOf (k + 1530)) :
    Eventually (step1 Host.exe) (TryEnd rt S k σ0 tb R m0 u v.i) st := by
  have hC := C.isLt
  have e1 : (v.rl + E).toNat ≤ C.toNat := by rw [nadd (by omega)]; omega
  have ev : ∀ ret, (Sym.bin .add .W64 (.reg .rbx) (.reg .r13)).eval (cenv m0 [] [] st.data ret) = v.rl + E := fun ret ↦
    add64.trans (by
      show reg st.data .rbx + reg st.data .r13 = _
      rw [h.2.1, h13])
  refine h.1.pv.go0 hp w1530 he (by omega) hpc 1537 (by decide +kernel) [(0, 0, 8), (0, 40, 48)] (by decide +kernel) rfl
    (by decide +kernel) ⟨fun st1 h1 ↦ ?_, trivial⟩
  have hv := h1.pvE 0 (.bin .add .W64 (.reg .rbx) (.reg .r13)) _ rfl (by decide +kernel) (ev _) e1
  have hJ := h.walk h1 (fun _ ↦ rfl) hv (by decide)
  refine Eventually.bind (hv.fsExists hex he hS h1.pc (h1.hm.regs .rdi _ rfl) ((h1.hm.regs .rsi _ rfl).trans hb)
    ((h1.hm.regs .rdx _ rfl).trans (ev _))) fun st2 h2 ↦ ?_
  rcases h2 with ⟨g1, g2, g3, g4⟩ | h2
  · exact e1537_run hp hfr he hS (hJ.ret g1 g3)
      ((g1.2 .rbp rfl).trans ((h1.hm.regs .rbp _ rfl).trans hb)) g4 g1.1
  · exact .done _ (.inr (.inr h2))

/-- **The rest of the cgroup's path is copied.** -/
theorem e1520_run (hp : NativeRustcX64.Placed code k) (hfr : FreeSpec rt S') (hex : FsExistsSpec rt S' tb) (hcp : MemcpySpec rt S')
    (he : Ent rt S σ0 tb m0) (hS : fsz + S' ≤ S) (h : JB rt S σ0 tb R m0 u v 8 C P E D Q N st.data)
    (h13 : reg st.data .r13 = E) (h0 : 0 < v.rl.toNat) (hle : E.toNat + v.rl.toNat ≤ C.toNat)
    (hpc : st.pc = Host.addrOf (k + 1520)) : Eventually (step1 Host.exe) (TryEnd rt S k σ0 tb R m0 u v.i) st := by
  refine h.1.pv.goS hp w1520 he (by omega) hpc (.inl (by simp [runtimeSyms])) 1527 (by decide +kernel) [(0, 0, 8)]
    (by decide +kernel) rfl (by decide +kernel) ⟨fun st1 h1 ↦ ?_, trivial⟩
  have hv := h1.pv rfl 0 rfl
  have hJ := h.walk h1 (fun _ ↦ rfl) hv (by decide)
  have hsi : reg st1.data .rsi = v.rp := (h1.hm.regs .rsi _ rfl).trans (h.1.pv.ld (by simp))
  have hbp : reg st1.data .rbp = P := (h1.hm.regs .rbp _ rfl).trans (h.1.pv.ld (by simp))
  have hdi : reg st1.data .rdi = P + BitVec.ofNat 64 E.toNat := by
    refine (h1.hm.regs .rdi _ rfl).trans (add64.trans ?_)
    rw [h.1.pv.ld (o := 32) (x := P) (by simp), cenv_reg, h13, ofNat_self, BitVec.add_comm]
  refine Eventually.bind (hv.cpy hcp he hS h1.pc h0 hle hdi (congrArg BitVec.toNat ((h1.hm.regs .rdx _ rfl).trans
    h.2.1)) (fun σ hC ↦ ?_) (fun i hi hq ↦ ?_)) fun st2 ⟨g1, g2, g3⟩ ↦ ?_
  · obtain ⟨o, h2, h3⟩ := h.1.rest
    rw [hsi, h2]
    exact (hC.bufC he hS (fun _ h ↦ List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _
      (List.mem_append_right _ h)))) h3).1
  · obtain ⟨σ, hC⟩ := hv.cr
    rw [hsi] at hq
    obtain ⟨b, h2, h3⟩ := h.1.rest_in hi
    exact hC.apart2 (tk := bufBlk P C.toNat) (.refl _) hq ⟨b, List.mem_append_right _ (List.mem_append_right _
      (List.mem_append_right _ h2)), h3⟩
  · have hJ2 := hJ.ret g1 g3
    refine g3.go0 hp w1527 he (by omega) g1.1 0 (by decide +kernel) [] (by decide +kernel) rfl (by decide +kernel)
      ⟨fun st3 h3 ↦ ?_, trivial⟩
    exact e1530_run hp hfr hex he hS (hJ2.walk h3 (fun _ ↦ rfl) (h3.pv rfl 8 rfl) (by decide))
      ((h3.hm.regs .rbp _ rfl).trans ((g1.2 .rbp rfl).trans hbp))
      ((h3.hm.regs .r13 _ rfl).trans ((g1.2 .r13 rfl).trans ((h1.hm.regs .r13 _ rfl).trans h13))) hle h3.pc

/-- **The path grows** for the rest of the cgroup's path. -/
theorem e1561_run (hp : NativeRustcX64.Placed code k) (hfr : FreeSpec rt S') (hex : FsExistsSpec rt S' tb) (hcp : MemcpySpec rt S')
    (hre : ReserveStdSpec rt S') (he : Ent rt S σ0 tb m0) (hS : fsz + S' ≤ S)
    (h : JB rt S σ0 tb R m0 u v 8 C P E D Q N st.data) (h13 : reg st.data .r13 = E)
    (hlt : C.toNat < E.toNat + v.rl.toNat) (hpc : st.pc = Host.addrOf (k + 1561)) :
    Eventually (step1 Host.exe) (TryEnd rt S k σ0 tb R m0 u v.i) st := by
  have hle := h.1.pv.le
  refine h.1.pv.go0 hp w1561 he (by omega) hpc 1568 (by decide +kernel) [(0, 0, 8)] (by decide +kernel) rfl
    (by decide +kernel) ⟨fun st1 h1 ↦ ?_, trivial⟩
  have hv := h1.pv rfl 0 rfl
  have hJ := h.walk h1 (fun _ ↦ rfl) hv (by decide)
  refine Eventually.bind (hv.reserve hre he hS h1.pc (h1.hm.regs .rdi _ rfl) ((h1.hm.regs .rsi _ rfl).trans h13)
    (congrArg BitVec.toNat ((h1.hm.regs .rdx _ rfl).trans h.2.1)) (h1.hm.regs .rcx _ rfl) (h1.hm.regs .r8 _ rfl) hlt
    (JS.big_rest h.1)) fun st2 h2 ↦ ?_
  rcases h2 with ⟨g1, g2, C', P', g3, g4, _⟩ | h2
  · have hJ2 := hJ.ret g1 g3
    refine g3.go0 hp w1568 he (by omega) g1.1 0 (by decide +kernel) [] (by decide +kernel) rfl (by decide +kernel)
      ⟨fun st3 h3 ↦ ?_, trivial⟩
    exact e1520_run hp hfr hex hcp he hS (hJ2.walk h3 (fun _ ↦ rfl) (h3.pv rfl 8 rfl) (by decide))
      ((h3.hm.regs .r13 _ rfl).trans (g3.ld (by simp))) (by omega) g4 h3.pc
  · exact .done _ (.inr (.inr h2))

/-- **Room for the rest.** -/
theorem e1514_run (hp : NativeRustcX64.Placed code k) (hfr : FreeSpec rt S') (hex : FsExistsSpec rt S' tb) (hcp : MemcpySpec rt S')
    (hre : ReserveStdSpec rt S') (he : Ent rt S σ0 tb m0) (hS : fsz + S' ≤ S)
    (h : JB rt S σ0 tb R m0 u v 8 C P E D Q N st.data) (h13 : reg st.data .r13 = E) (hax : reg st.data .rax = C)
    (hpc : st.pc = Host.addrOf (k + 1514)) : Eventually (step1 Host.exe) (TryEnd rt S k σ0 tb R m0 u v.i) st := by
  have hle := h.1.pv.le
  have es : ∀ ret, ((Sym.bin .sub .W64 (.reg .rax) (.reg .r13)).eval (cenv m0 [] [] st.data ret)).toNat =
      C.toNat - E.toNat := fun ret ↦ by
    rw [sub64]
    show (reg st.data .rax - reg st.data .r13).toNat = _
    rw [hax, h13, nsub hle]
  have eb : ∀ ret, ((Sym.reg .rbx).eval (cenv m0 [] [] st.data ret)).toNat = v.rl.toNat := fun _ ↦
    congrArg BitVec.toNat h.2.1
  refine h.1.pv.go0 hp w1514 he (by omega) hpc 0 (by decide +kernel) [] (by decide +kernel) rfl (by decide +kernel)
    ⟨fun st1 h1 ↦ ?_, fun st1 h1 ↦ ?_, fun st1 h1 ↦ ?_, trivial⟩
  all_goals
    have hJ := h.walk h1 (fun _ ↦ rfl) (h1.pv rfl 8 rfl)
      (by decide)
    have e13 := (h1.hm.regs .r13 _ rfl).trans h13
  · have h2 := gt64 h1.hc.1
    rw [es, eb] at h2
    exact e1561_run hp hfr hex hcp hre he hS hJ e13 (by omega) h1.pc
  · have h2 := le_max h1.hc.2.1
    rw [es, eb] at h2
    refine hJ.1.pv.go0 hp w1528 he (by omega) h1.pc 0 (by decide +kernel) [] (by decide +kernel) rfl (by decide +kernel)
      ⟨fun st3 h3 ↦ ?_, trivial⟩
    exact e1530_run hp hfr hex he hS (hJ.walk h3 (fun _ ↦ rfl) (h3.pv rfl 8 rfl) (by decide)) ((h3.hm.regs .rbp _ rfl).trans (hJ.1.pv.ld (by
      simp)))
      ((h3.hm.regs .r13 _ rfl).trans e13) (by omega) h3.pc
  · have h2 := le_max h1.hc.2.1
    rw [es, eb] at h2
    have h0 : v.rl ≠ 0 := fun h0 ↦ ne64 h1.hc.1 (h.2.1.trans h0)
    exact e1520_run hp hfr hex hcp he hS hJ e13 (Nat.pos_of_ne_zero fun h3 ↦ h0 (BitVec.eq_of_toNat_eq h3)) (by omega)
        h1.pc

/-- **A `/` is written.** -/
theorem e1509_run (hp : NativeRustcX64.Placed code k) (hfr : FreeSpec rt S') (hex : FsExistsSpec rt S' tb) (hcp : MemcpySpec rt S')
    (hre : ReserveStdSpec rt S') (he : Ent rt S σ0 tb m0) (hS : fsz + S' ≤ S)
    (h : JB rt S σ0 tb R m0 u v 8 C P E D Q N st.data) (h13 : reg st.data .r13 = E) (hax : reg st.data .rax = C)
    (hlt : E.toNat < C.toNat) (hpc : st.pc = Host.addrOf (k + 1509)) :
    Eventually (step1 Host.exe) (TryEnd rt S k σ0 tb R m0 u v.i) st := by
  have hC := C.isLt
  have e1 : (E + BitVec.ofNat 64 1).toNat ≤ C.toNat := by rw [ninc (by omega)]; exact hlt
  have ev : ∀ Ws ret, (Sym.bin .add .W64 (.reg .r13) (.lit 1)).eval (cenv m0 Ws [] st.data ret) =
      E + BitVec.ofNat 64 1 := fun _ _ ↦ add64.trans (congrArg (· + BitVec.ofNat 64 1) h13)
  refine h.1.pv.goW hp w1509 he (by omega) hpc 0 (by decide +kernel) (by decide) (o := E.toNat) hlt (fun ret ↦ alias0
    ?_) [(0, 40, 48), (1, 0, 1)] (by decide +kernel) rfl (by decide +kernel) ⟨fun st1 h1 ↦ ?_, trivial⟩
  · rw [add64, h.1.pv.ld (o := 32) (x := P) (by simp), ofNat_self]
    exact congrArg (P + ·) h13
  · exact e1514_run hp hfr hex hcp hre he hS (h.walk h1 (fun _ ↦ rfl) (h1.pvE 8 (.bin .add .W64 (.reg .r13) (.lit 1))
      _ rfl (by decide +kernel) (ev _ _) e1) (by decide)) ((h1.hm.regs .r13 _ rfl).trans (ev _ _))
      ((h1.hm.regs .rax _ rfl).trans hax) h1.pc

/-- **Is a `/` needed?** -/
theorem e1504_run (hp : NativeRustcX64.Placed code k) (hfr : FreeSpec rt S') (hex : FsExistsSpec rt S' tb) (hcp : MemcpySpec rt S')
    (hre : ReserveStdSpec rt S') (he : Ent rt S σ0 tb m0) (hS : fsz + S' ≤ S)
    (h : JB rt S σ0 tb R m0 u v 8 C P E D Q N st.data) (h13 : reg st.data .r13 = E) (hax : reg st.data .rax = C)
    (hpc : st.pc = Host.addrOf (k + 1504)) : Eventually (step1 Host.exe) (TryEnd rt S k σ0 tb R m0 u v.i) st := by
  have hle := h.1.pv.le
  refine h.1.pv.go0 hp w1504 he (by omega) hpc 0 (by decide +kernel) [] (by decide +kernel) rfl (by decide +kernel)
    ⟨fun st1 h1 ↦ ?_, fun st1 h1 ↦ ?_, fun st1 h1 ↦ ?_, trivial⟩
  all_goals
    have hJ := h.walk h1 (fun _ ↦ rfl) (h1.pv rfl 8 rfl)
      (by decide)
    have e13 := (h1.hm.regs .r13 _ rfl).trans h13
    have eax := (h1.hm.regs .rax _ rfl).trans hax
  · exact e1514_run hp hfr hex hcp hre he hS hJ e13 eax h1.pc
  · have h2 : C = E := hax.symm.trans ((of_decide_eq_true (eq64.symm.trans h1.hc.1)).trans h13)
    refine hJ.1.pv.go0 hp w1580 he (by omega) h1.pc 1587 (by decide +kernel) [(0, 0, 8)] (by decide +kernel) rfl
      (by decide +kernel) ⟨fun st2 h3 ↦ ?_, trivial⟩
    have hv := h3.pv rfl 0 rfl
    have hJ1 := hJ.walk h3 (fun _ ↦ rfl) hv (by decide)
    refine Eventually.bind (hv.reserve (n := 1) hre he hS h3.pc (h3.hm.regs .rdi _ rfl) ((h3.hm.regs .rsi _ rfl).trans
      e13) (congrArg BitVec.toNat (h3.hm.regs .rdx _ rfl)) (h3.hm.regs .rcx _ rfl) (h3.hm.regs .r8 _ rfl)
      (by rw [h2]; exact Nat.lt_succ_self _) fun h ↦ absurd h (by decide)) fun st3 h4 ↦ ?_
    rcases h4 with ⟨g1, g2, C', P', g3, g4, _⟩ | h4
    · have hJ2 := hJ1.ret g1 g3
      refine g3.go0 hp w1587 he (by omega) g1.1 0 (by decide +kernel) [] (by decide +kernel) rfl (by decide +kernel)
        ⟨fun st4 h5 ↦ ?_, trivial⟩
      exact e1509_run hp hfr hex hcp hre he hS (hJ2.walk h5 (fun _ ↦ rfl) (h5.pv rfl 8 rfl) (by decide))
        ((h5.hm.regs .r13 _ rfl).trans (g3.ld (by simp))) ((h5.hm.regs .rax _ rfl).trans (g3.ld (by simp))) (by omega)
            h5.pc
    · exact .done _ (.inr (.inr h4))
  · refine e1509_run hp hfr hex hcp hre he hS hJ e13 eax (Nat.lt_of_le_of_ne hle fun h2 ↦ ?_) h1.pc
    exact of_decide_eq_false (eq64.symm.trans h1.hc.1) (hax.trans ((BitVec.eq_of_toNat_eq h2).symm.trans h13.symm))

/-- **Does the rest start with a `/`?** Then the path starts anew. -/
theorem e1483_run (hp : NativeRustcX64.Placed code k) (hfr : FreeSpec rt S') (hex : FsExistsSpec rt S' tb) (hcp : MemcpySpec rt S')
    (hre : ReserveStdSpec rt S') (he : Ent rt S σ0 tb m0) (hS : fsz + S' ≤ S)
    (h : JB rt S σ0 tb R m0 u v 8 C P E D Q N st.data) (h13 : reg st.data .r13 = E) (hn : 0 < v.rl.toNat)
    (hpc : st.pc = Host.addrOf (k + 1483)) : Eventually (step1 Host.exe) (TryEnd rt S k σ0 tb R m0 u v.i) st := by
  have hrp : InBlks (pL C P D Q (v.B u)) v.rp := by
    obtain ⟨b, h2, h3⟩ := h.1.rest_in hn
    rw [show v.rp + BitVec.ofNat 64 0 = v.rp from BitVec.add_zero _] at h3
    exact ⟨b, List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _
      (List.mem_append_right _ h2))), h3⟩
  refine h.1.pv.goR hp w1483 he (by omega) hpc 0 (by decide +kernel) hrp
    (fun ret ↦ alias0 (h.1.pv.ld (by simp))) [] (by decide +kernel) rfl (by decide +kernel)
    ⟨fun st2 h3 ↦ ?_, fun st2 h3 ↦ ?_, trivial⟩
  all_goals
    have hJ1 := h.walk h3 (fun _ ↦ rfl) (h3.pv rfl 8 rfl)
      (by decide)
    have eax := (h3.hm.regs .rax _ rfl).trans (h.1.pv.ld (o := 24) (x := C) (by simp))
  · exact e1504_run hp hfr hex hcp hre he hS hJ1 ((h3.hm.regs .r13 _ rfl).trans h13) eax h3.pc
  -- It does: the path starts anew.
  refine hJ1.1.pv.go0 hp w1488 he (by omega) h3.pc 0 (by decide +kernel) [(0, 40, 48)] (by decide +kernel) rfl
    (by decide +kernel) ⟨fun st3 h4 ↦ ?_, fun st3 h4 ↦ ?_, trivial⟩
  all_goals
    have hJ2 := hJ1.walk h4 (fun _ ↦ rfl) (h4.pvE 8 (.lit 0) 0#64 rfl (by decide +kernel) rfl (Nat.zero_le _)) (by decide)
    have ea : ∀ ret, ((Sym.reg .rax).eval (cenv m0 [] [] st2.data ret)).toNat = C.toNat := fun _ ↦
      congrArg BitVec.toNat eax
    have eb : ∀ ret, ((Sym.reg .rbx).eval (cenv m0 [] [] st2.data ret)).toNat = v.rl.toNat := fun _ ↦
      congrArg BitVec.toNat hJ1.2.1
  · have h5 := ule64 h4.hc.1
    rw [ea, eb] at h5
    exact e1520_run hp hfr hex hcp he hS hJ2 (h4.hm.regs .r13 _ rfl) hn
      (by rw [show (0#64).toNat = 0 from rfl, Nat.zero_add]; exact h5) h4.pc
  · have h5 := ugt64 h4.hc.1
    rw [ea, eb] at h5
    exact e1561_run hp hfr hex hcp hre he hS hJ2 (h4.hm.regs .r13 _ rfl)
      (by rw [show (0#64).toNat = 0 from rfl, Nat.zero_add]; exact h5) h4.pc

/-- **After an empty mount point**: the path is empty. -/
theorem e1498_run (hp : NativeRustcX64.Placed code k) (hfr : FreeSpec rt S') (hex : FsExistsSpec rt S' tb) (hcp : MemcpySpec rt S')
    (hre : ReserveStdSpec rt S') (he : Ent rt S σ0 tb m0) (hS : fsz + S' ≤ S)
    (h : JB rt S σ0 tb R m0 u v 8 C P E D Q N st.data) (h13 : reg st.data .r13 = E)
    (hpc : st.pc = Host.addrOf (k + 1498)) : Eventually (step1 Host.exe) (TryEnd rt S k σ0 tb R m0 u v.i) st := by
  refine h.1.pv.go0 hp w1498 he (by omega) hpc 0 (by decide +kernel) [] (by decide +kernel) rfl (by decide +kernel)
    ⟨fun st1 h1 ↦ ?_, fun st1 h1 ↦ ?_, trivial⟩
  all_goals
    have hJ := h.walk h1 (fun _ ↦ rfl) (h1.pv rfl 8 rfl) (by decide)
    have e13 := (h1.hm.regs .r13 _ rfl).trans h13
  · have hn : v.rl ≠ 0 := fun h2 ↦ ne64 (not_true h1.hc.1) (h.2.1.trans h2)
    exact e1483_run hp hfr hex hcp hre he hS hJ e13
      (Nat.pos_of_ne_zero fun h3 ↦ hn (BitVec.eq_of_toNat_eq h3)) h1.pc
  · exact e1504_run hp hfr hex hcp hre he hS hJ e13 ((h1.hm.regs .rax _ rfl).trans (h.1.pv.ld (by simp))) h1.pc

/-- **After a mount point that is not empty.** -/
theorem e1477_run (hp : NativeRustcX64.Placed code k) (hfr : FreeSpec rt S') (hex : FsExistsSpec rt S' tb) (hcp : MemcpySpec rt S')
    (hre : ReserveStdSpec rt S') (he : Ent rt S σ0 tb m0) (hS : fsz + S' ≤ S)
    (h : JB rt S σ0 tb R m0 u v 8 C P E D Q N st.data) (h13 : reg st.data .r13 = E) (h0 : 0 < E.toNat)
    (hpc : st.pc = Host.addrOf (k + 1477)) : Eventually (step1 Host.exe) (TryEnd rt S k σ0 tb R m0 u v.i) st := by
  have hle := h.1.pv.le
  have hE : BitVec.ofNat 64 (E.toNat - 1) = E + 18446744073709551615#64 := by
    apply BitVec.eq_of_toNat_eq
    have := E.isLt
    rw [nlit (by omega), nneg (N := 18446744073709551615) (j := 1) (by decide) (by decide) h0]
  refine h.1.pv.goR hp w1477 he (by omega) hpc 0 (by decide +kernel) (a := P + BitVec.ofNat 64 (E.toNat - 1)) ?_
    (fun ret ↦ alias0 ?_) [] (by decide +kernel) rfl (by decide +kernel) ⟨fun st1 h1 ↦ ?_, fun st1 h1 ↦ ?_, trivial⟩
  · obtain ⟨σ, hC⟩ := h.1.pv.cr
    obtain ⟨b, h2, h3⟩ := hC.in_buf (P := P) (c := C.toNat) (i := E.toNat - 1) mem_path (by omega)
    exact ⟨b, mem_path _ h2, h3⟩
  · rw [add64, add64, h.1.pv.ld (o := 32) (x := P) (by simp), cenv_reg, h13, hE,
      BitVec.add_assoc]
    rfl
  all_goals
    have hJ := h.walk h1 (fun _ ↦ rfl) (h1.pv rfl 8 rfl)
      (by decide)
    have e13 := (h1.hm.regs .r13 _ rfl).trans h13
  · refine hJ.1.pv.go0 hp w1502 he (by omega) h1.pc 0 (by decide +kernel) [] (by decide +kernel) rfl (by decide +kernel)
      ⟨fun st2 h3 ↦ ?_, trivial⟩
    exact e1504_run hp hfr hex hcp hre he hS (hJ.walk h3 (fun _ ↦ rfl) (h3.pv rfl 8 rfl) (by decide)) ((h3.hm.regs .r13 _ rfl).trans e13)
      ((h3.hm.regs .rax _ rfl).trans (hJ.1.pv.ld (by simp))) h3.pc
  · have hn : v.rl ≠ 0 := fun h2 ↦ ne64 h1.hc.1 (h.2.1.trans h2)
    have hn : 0 < v.rl.toNat := Nat.pos_of_ne_zero fun h3 ↦ hn (BitVec.eq_of_toNat_eq h3)
    exact e1483_run hp hfr hex hcp hre he hS hJ e13 hn h1.pc

/-- **The mount point is copied** into the empty path. -/
theorem e1468_run (hp : NativeRustcX64.Placed code k) (hfr : FreeSpec rt S') (hex : FsExistsSpec rt S' tb) (hcp : MemcpySpec rt S')
    (hre : ReserveStdSpec rt S') (he : Ent rt S σ0 tb m0) (hS : fsz + S' ≤ S)
    (h : JB rt S σ0 tb R m0 u v 8 C P 0#64 D Q N st.data) (h13 : reg st.data .r13 = 0#64) (hb : reg st.data .rbp = P)
    (h0 : 0 < v.K.toNat) (hK : v.K.toNat ≤ C.toNat) (hpc : st.pc = Host.addrOf (k + 1468)) :
    Eventually (step1 Host.exe) (TryEnd rt S k σ0 tb R m0 u v.i) st := by
  refine h.1.pv.goS hp w1468 he (by omega) hpc (.inl (by simp [runtimeSyms])) 1474 (by decide +kernel) [(0, 0, 8)]
    (by decide +kernel) rfl (by decide +kernel) ⟨fun st1 h1 ↦ ?_, trivial⟩
  have hv := h1.pv rfl 0 rfl
  have hJ := h.walk h1 (fun _ ↦ rfl) hv (by decide)
  have hsi : reg st1.data .rsi = v.M := (h1.hm.regs .rsi _ rfl).trans (h.1.pv.ld (by simp))
  have hdi : reg st1.data .rdi = P + BitVec.ofNat 64 0 := by
    refine (h1.hm.regs .rdi _ rfl).trans (add64.trans ?_)
    show reg st.data .r13 + reg st.data .rbp = _
    rw [h13, hb, BitVec.add_comm]
  refine Eventually.bind (hv.cpy hcp he hS h1.pc (o := 0) h0 (by omega) hdi
    (congrArg BitVec.toNat ((h1.hm.regs .rdx _ rfl).trans h.1.r12)) (fun σ hC ↦ by
      rw [hsi]
      exact hJ.1.mt.caller he hS hC fun _ h ↦ List.mem_append_right _ (List.mem_append_right _
        (List.mem_append_left _ h))) (fun i hi ↦ by rw [hsi]; exact hJ.1.mnt_off he i hi))
    fun st2 ⟨g1, g2, g3⟩ ↦ ?_
  have hJ2 := hJ.ret g1 g3
  have h13' : reg st2.data .r13 = 0#64 := (g1.2 .r13 rfl).trans ((h1.hm.regs .r13 _ rfl).trans h13)
  have ev : ∀ ret, (Sym.bin .add .W64 (.reg .r12) (.reg .r13)).eval (cenv m0 [] [] st2.data ret) = v.K := fun ret ↦
    add64.trans (by
      show reg st2.data .r12 + reg st2.data .r13 = _
      rw [hJ2.1.r12, h13', BitVec.add_zero])
  refine g3.go0 hp w1474 he (by omega) g1.1 0 (by decide +kernel) [(0, 40, 48)] (by decide +kernel) rfl
    (by decide +kernel) ⟨fun st3 h3 ↦ ?_, fun st3 h3 ↦ ?_, trivial⟩
  · have h4 : v.K = 0 := (ev _).symm.trans (of_decide_eq_true (eq64.symm.trans h3.hc.1))
    rw [h4] at h0
    exact absurd h0 (Nat.lt_irrefl _)
  · exact e1477_run hp hfr hex hcp hre he hS (hJ2.walk h3 (fun _ ↦ rfl)
      (h3.pvE 8 (.bin .add .W64 (.reg .r12) (.reg .r13)) _ rfl (by decide +kernel) (ev _) hK) (by decide)) ((h3.hm.regs .r13 _ rfl).trans (ev _)) h0 h3.pc

/-- **The path grows** for the mount point. -/
theorem e1570_run (hp : NativeRustcX64.Placed code k) (hfr : FreeSpec rt S') (hex : FsExistsSpec rt S' tb) (hcp : MemcpySpec rt S')
    (hre : ReserveStdSpec rt S') (he : Ent rt S σ0 tb m0) (hS : fsz + S' ≤ S)
    (h : JB rt S σ0 tb R m0 u v 8 C P 0#64 D Q N st.data) (hK : C.toNat < v.K.toNat)
    (hpc : st.pc = Host.addrOf (k + 1570)) : Eventually (step1 Host.exe) (TryEnd rt S k σ0 tb R m0 u v.i) st := by
  have hz : (0#64).toNat = 0 := rfl
  refine h.1.pv.go0 hp w1570 he (by omega) hpc 1577 (by decide +kernel) [(0, 0, 8)] (by decide +kernel) rfl
    (by decide +kernel) ⟨fun st1 h1 ↦ ?_, trivial⟩
  have hv := h1.pv rfl 0 rfl
  have hJ := h.walk h1 (fun _ ↦ rfl) hv (by decide)
  refine Eventually.bind (hv.reserve hre he hS h1.pc (h1.hm.regs .rdi _ rfl) (h1.hm.regs .rsi _ rfl)
    (congrArg BitVec.toNat ((h1.hm.regs .rdx _ rfl).trans h.1.r12)) (h1.hm.regs .rcx _ rfl) (h1.hm.regs .r8 _ rfl)
    (by omega) (Mnt.big h.1.mt)) fun st2 h2 ↦ ?_
  rcases h2 with ⟨g1, g2, C', P', g3, g4, _⟩ | h2
  · have hJ2 := hJ.ret g1 g3
    refine g3.go0 hp w1577 he (by omega) g1.1 0 (by decide +kernel) [] (by decide +kernel) rfl (by decide +kernel)
      ⟨fun st3 h3 ↦ ?_, trivial⟩
    exact e1468_run hp hfr hex hcp hre he hS (hJ2.walk h3 (fun _ ↦ rfl) (h3.pv rfl 8 rfl) (by decide)) ((h3.hm.regs .r13 _ rfl).trans (g3.ld (by
            simp)))
      ((h3.hm.regs .rbp _ rfl).trans (g3.ld (by simp))) (by omega) (by omega) h3.pc
  · exact .done _ (.inr (.inr h2))

end

end

end ProverAsm.Runtime.Topo.PerfCores
