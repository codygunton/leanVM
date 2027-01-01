module

public import ProverAsm.Runtime.X64.Topology.PerfCores.IoErr
public import ProverAsm.Runtime.X64.Topology.PerfCores.Loops.ZeroByte
public import ProverAsm.Runtime.X64.Topology.PerfCores.Quota2.State
public meta import Bridge.ProverAsm.Statement.Runtime.Setup
public meta import Bridge.ProverX64V3Clmul.Code.Pool.TopologyPerfCores
public meta import Bridge.ProverAsm.Statement.Runtime.Libc
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Runtime.X64.Topology.PerfCores.WalkState
public meta import ProverAsm.Runtime.X64.Topology.PerfCores.WriteKit
import all Kraken.X64.Semantics

/-!
# `quota_v2` in `perf_cores`: a file is opened and read

`file_run`: from directive `1759` to `FileEnd`. A path of fewer than 384 bytes is copied into the frame and gets a zero
byte; if that is its first one, `open_c` opens it. A longer path goes through the heap. Then the file is read into the
text and closed; an error is dropped. `eN_run` starts at directive `N`; the last one is first.
-/

namespace ProverAsm.Runtime.Topo.PerfCores

open NativeRustcX64 NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Runtime.Hrk ProverX64V3Clmul.Runtime
open ProverAsm.Runtime.Topo.HashSet hiding mul8 and_high
open NativeRustcX64.Sym hiding toNat_sub_of_le
open ProverAsm.Runtime.Topo.PathBack (PathOrd bt)
open ProverX64V3Clmul.Pool.TopologyPerfCores (code jumpTargets)

@[expose] public section

/-- **The path in the frame**, its zero byte written: RBP holds its length. -/
def Nul [Kraken.Labels] (rt : Runtime) (S : Nat) (σ0 : RtState) (tb : BitVec 64) (R : List Blk) (m0 : MachineData)
    (l : JL) (C P E D Q : BitVec 64) (e : Nat) (m : MachineData) : Prop :=
  FB rt S σ0 tb R m0 l (l.fs m0) 8 C P E D Q 0#64 e m ∧ reg m .rbp = E ∧
    m.dmem.get? (HashSet.fr fsz m0 + BitVec.ofNat 64 (328 + E.toNat)) = some 0

end

set_option Elab.async false

sym_walk w1759 := run code jumpTargets [2202] 1759 (slotS "memcpy")
sym_walk w1766 := run code jumpTargets [1767] 1766
  (wrS 1 [(.bin .add .W64 (.bin .add .W64 (.reg .rsp) (.reg .rbx)) (.lit 327), 0, 0)] [])
sym_walk w1767 := run code jumpTargets [1772, 1779] 1767 frameS
sym_walk w1779 := run code jumpTargets [1782, 1799] 1779 frameS
sym_walk w1782 := run code jumpTargets [1784] 1782 frameS
sym_walk w1799 := run code jumpTargets [1802] 1799 frameS
sym_walk w1808 := run code jumpTargets [1784, 1812] 1808 frameS
sym_walk w1812 := run code jumpTargets [1818, 1835] 1812 frameS
sym_walk w1825 := run code jumpTargets [1827] 1825 frameS
sym_walk w1827 := run code jumpTargets [1835] 1827 frameS
sym_walk w1834 := run code jumpTargets [1839] 1834 frameS
sym_walk w1835 := run code jumpTargets [1839] 1835 frameS
sym_walk w1839 := run code jumpTargets [1856] 1839 frameS
sym_walk w1850 := run code jumpTargets [] 1850 (slotS "close")
sym_walk w1854 := run code jumpTargets [1856, 1872] 1854 frameS
sym_walk w1856 := run code jumpTargets [1866] 1856 frameS
sym_walk w2202 := run code jumpTargets [] 2202 frameS
sym_walk w2208 := run code jumpTargets [1839] 2208 frameS

public section

section
variable [Host] {rt : Runtime} {S S' k : Nat} {σ0 : RtState} {tb : BitVec 64} {R : List Blk} {m0 : MachineData} {l : JL}
  {C P E D Q N : BitVec 64} {e : Nat} {ws : List (Nat × BitVec 64)} {st : MachineState}

/-- The path's block through a walk that writes none. -/
theorem PLf.path {B : List Blk} {lim : List (Nat × Nat × Nat)} {env : Env} {m : MachineData} {lf : Leaf}
    (h : PLf rt S σ0 tb R m0 B ws C P E D Q N [] lim env k m lf st) : SameB (bufBlk P C.toNat) m st.data :=
  h.same0.sub mem_path

/-- **An error is dropped.** -/
theorem e1856_run (hp : NativeRustcX64.Placed code k) (he : Ent rt S σ0 tb m0) (hS : fsz ≤ S)
    (h : FB rt S σ0 tb R m0 l l.ws 8 C P E D Q N e st.data) (hx : IoErrOk (reg st.data .rbx))
    (hpc : st.pc = Host.addrOf (k + 1856)) : Eventually (step1 Host.exe) (FileEnd rt S k σ0 tb R m0 l C P E e) st := by
  refine h.pv.go0 hp w1856 he hS hpc 0 (by decide +kernel) [] (by decide +kernel) rfl (by decide +kernel)
    ⟨fun st1 h1 ↦ ?_, fun st1 h1 ↦ ?_, fun st1 h1 ↦ absurd (boxed h1.hc.2.1 h1.hc.1) hx, trivial⟩
  all_goals exact .done _ (.inl ⟨.inl h1.pc, D, Q, N, h.move (h1.pv rfl 8 rfl) h1.path⟩)

/-- **The file is open, or not**: it is read and closed. -/
theorem e1839_run (hp : NativeRustcX64.Placed code k) (hrd : FileReadSpec rt S' tb) (hcl : CloseSpec rt S') (he : Ent rt S σ0 tb m0)
    (hS : fsz + S' ≤ S) (h : FB rt S σ0 tb R m0 l l.ws 8 C P E D Q 0#64 e st.data)
    (hf : FileRes st.data.dmem (HashSet.fr fsz m0 + BitVec.ofNat 64 136)) (hpc : st.pc = Host.addrOf (k + 1839)) :
    Eventually (step1 Host.exe) (FileEnd rt S k σ0 tb R m0 l C P E e) st := by
  have hS1 : fsz ≤ S := by omega
  refine h.pv.go0 hp w1839 he hS1 hpc 1850 (by decide +kernel) [(0, 0, 8), (0, 328, 332)] (by decide +kernel) rfl
    (by decide +kernel) ⟨fun st1 h1 ↦ ?_, fun st1 h1 ↦ ?_, trivial⟩
  swap
  · -- It could not be opened.
    refine e1856_run hp he hS1 (h.move (h1.pv rfl 8 rfl) h1.path) ?_ h1.pc
    rcases hf with h0 | ⟨_, x, hx, hw⟩
    · have h5 := h1.hc.1
      have e1 : (cenv m0 [] [] st.data (Host.addrOf (k + 1850)).toBitVec).load 0 136 4 = 0#64 := load_word rfl h0
      simp only [SBool.eval, Sym.eval, e1] at h5
      exact absurd h5 (by decide)
    · rw [addr_add] at hw
      rw [show reg st1.data .rbx = x from (h1.hm.rg .rbx _ rfl).trans ((load_word rfl hw).trans (ofNat_self x))]
      exact hx
  have hv := h1.pv rfl 0 rfl
  obtain ⟨σ, hC⟩ := hv.cr
  have hdi : reg st1.data .rdi = HashSet.fr fsz m0 + BitVec.ofNat 64 328 := h1.hm.rg .rdi _ rfl
  have hsi : reg st1.data .rsi = HashSet.fr fsz m0 + BitVec.ofNat 64 72 := h1.hm.rg .rsi _ rfl
  have hpm : (pL C P D Q l.B).Perm (bufBlk Q D.toNat ++ (bufBlk P C.toNat ++ l.B)) := List.perm_append_comm_assoc _ _ _
  have hsb : ∀ p, InBlks (bufBlk Q D.toNat) p → InBlks (pL C P D Q l.B) p := fun p ⟨b, hb, hp⟩ ↦ ⟨b, mem_line b hb, hp⟩
  refine Eventually.bind (TopoOrOut.call (hrd σ Q D.toNat) h1.pc.1 ⟨⟨hC.io he hS hpm,
    by rw [hsi]; exact hC.outN he hS (by decide) (by decide), by rw [hsi]; exact hC.offB he hS1 hsb (by decide),
    by rw [hsi]; exact hC.vecAt (fun _ h ↦ List.mem_append_right _ (List.mem_append_left _ h)) hv.le2⟩,
    by rw [hdi]; exact (hC.outOk he hS (by decide) (by decide)).1, ?_,
    by rw [hdi]; exact hC.offB he hS1 hsb (by decide),
    by rw [hdi]; exact (hC.outN he hS (o := 328) (n := 4) (by decide) (by decide)).2⟩) fun st2 h2 ↦ ?_
  · rw [hdi, hsi]
    have e1 := fr_off he.stk hS1 (o := 72) (by decide)
    have e2 := fr_off he.stk hS1 (o := 328) (by decide)
    unfold Apart
    omega
  rcases h2 with ⟨g1, g2, σ', Q', cap', n', ef, hv2, _, hx⟩ | h2
  swap
  · exact .done _ (.inr h2)
  rw [hsi] at ef hv2
  have hin : ∀ q ∈ vecW 24 C P E ++ l.ws, q.1 ∈ [24, 32, 40] ++ wk := fun q hq ↦ by
    rw [List.mem_append] at hq ⊢
    refine hq.imp (fun hq ↦ ?_) (l.wk q)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl <;> simp
  obtain ⟨hC1, hk⟩ := hC.callF he hS ef g2 hpm (ex' := vecW 24 C P E ++ l.ws) [(72, 24)]
    (fun p hp ↦ hp.imp (fun hp ↦ ⟨_, List.mem_singleton_self _, hp⟩) id) (fun q hq ↦ by
      rw [List.mem_append] at hq
      exact hq.elim (fun h ↦ List.mem_append_left _ h) fun h ↦ List.mem_append_right _ (List.mem_append_right _ h))
    (pcOk_in hin (by decide +kernel))
  obtain ⟨D', N', rfl, -, e3, hC2⟩ := hC1.withVec hv2
  have hv3 : PV rt S σ0 tb R m0 l.B l.ws 8 C P E D' Q' N' st2.data := by
    refine ⟨⟨σ', (hC2.withFr (hC2.fr.sub fun q hq ↦ ?_)).reorder (List.perm_append_comm_assoc _ _ _)⟩, hv.le, e3, l.wk⟩
    simp only [pW, vecW, List.cons_append, List.nil_append, List.mem_cons] at hq ⊢
    rcases hq with h | h | h | h | h | h | h <;> simp only [h, true_or, or_true]
  have hF := (h.move hv h1.path).move hv3 (hk.sub fun _ h ↦ List.mem_append_left _ h)
  -- It is closed.
  refine hv3.goS hp w1850 he hS1 (g1.trans h1.pc.2) (.inr (by simp [topoLibcSyms])) 1854 (by decide +kernel) [(0, 0, 8)]
    (by decide +kernel) rfl (by decide +kernel) ⟨fun st3 h3 ↦ ?_, trivial⟩
  have hv4 := h3.pv rfl 0 rfl
  obtain ⟨σ4, hC4⟩ := hv4.cr
  refine CallSpec.go (hcl σ4) h3.pc.1 (hC4.callPre he hS) (fun _ ↦ .inr) fun st4 ⟨g3, g4, g5⟩ ↦ ?_
  obtain ⟨σ5, ec⟩ := g5.eff
  obtain ⟨hC5, hk5⟩ := hC4.callF he hS ec g4 (.refl _) [] (fun _ h ↦ h.elim) (fun _ h ↦ h)
    (pcOk_in (in24 l.wk) (by decide +kernel))
  have hF5 : FB rt S σ0 tb R m0 l l.ws 8 C P E D' Q' N' e st4.data := (hF.move hv4 h3.path).move ⟨⟨σ5, hC5⟩, hv4.le,
    hv4.le2, l.wk⟩ (hk5.sub mem_path)
  have e15 : reg st4.data .r15 = reg st2.data .rax := (ec.post.1.1 .r15 rfl).trans (h3.hm.rg .r15 _ rfl)
  have ebx : reg st4.data .rbx = reg st2.data .rdx := (ec.post.1.1 .rbx rfl).trans (h3.hm.rg .rbx _ rfl)
  refine hF5.pv.go0 hp w1854 he hS1 (g3.trans h3.pc.2) 0 (by decide +kernel) [] (by decide +kernel)
      rfl (by decide +kernel)
    ⟨fun st5 h5 ↦ .done _ (.inl ⟨.inr h5.pc, D', Q', N', hF5.move (h5.pv rfl 8 rfl) h5.path⟩), fun st5 h5 ↦ ?_, trivial⟩
  refine e1856_run hp he hS1 (hF5.move (h5.pv rfl 8 rfl) h5.path) ?_ h5.pc
  rw [show reg st5.data .rbx = reg st4.data .rbx from h5.hm.rg .rbx _ rfl, ebx]
  exact hx fun h0 ↦ ne64 h5.hc.1 (e15.trans h0)

/-- **A path with a zero byte in it**: a constant error. -/
theorem e1835_run (hp : NativeRustcX64.Placed code k) (hrd : FileReadSpec rt S' tb) (hcl : CloseSpec rt S') (he : Ent rt S σ0 tb m0)
    (hS : fsz + S' ≤ S) (h : FB rt S σ0 tb R m0 l l.ws 8 C P E D Q 0#64 e st.data)
    (hpc : st.pc = Host.addrOf (k + 1835)) : Eventually (step1 Host.exe) (FileEnd rt S k σ0 tb R m0 l C P E e) st := by
  refine h.pv.go0 hp w1835 he (by omega) hpc 0 (by decide +kernel) [(0, 136, 140), (0, 144, 152)] (by decide +kernel)
    rfl (by decide +kernel) ⟨fun st1 h1 ↦ ?_, trivial⟩
  refine e1839_run hp hrd hcl he hS (h.move (h1.pv rfl 8 rfl) h1.path) (.inr ⟨?_, (Kraken.label! nulMsgLabel).toBitVec,
    ?_, ?_⟩) h1.pc
  · exact word_written h1.hm (r := 0) (o := 136) (n := 4) (b := HashSet.fr fsz m0) (sz := 840) rfl (by decide)
      (v := .lit 1) (by decide +kernel) (show (BitVec.ofNat 64 1).toNat < 256 ^ 4 by decide)
  · unfold IoErrOk
    rw [he.img.2.2.2.2.2.2.1 _ (by simp [topoMessages, nulMsgLabel])]
    decide
  · rw [addr_add]
    exact word_written h1.hm (r := 0) (o := 144) (n := 8) (b := HashSet.fr fsz m0) (sz := 840) rfl (by decide)
      (v := .label nulMsgLabel) (by decide +kernel) (Nat.lt_of_lt_of_eq (BitVec.isLt _) (by decide))

/-- The options in the frame, for `open_c` and its result at `136`. -/
theorem opts_ok {σ : RtState} {L : List Blk} {ex : List (Nat × BitVec 64)} {m : MachineData} (he : Ent rt S σ0 tb m0)
    (hS : fsz + S' ≤ S) (hC : Cr rt S σ0 tb R m0 0 σ L ex m) (h1 : (280, 1881195675648#64) ∈ ex) (h2 : (288, 1#64) ∈ ex)
    :
    OptsOk σ S' tb m (HashSet.fr fsz m0 + BitVec.ofNat 64 280) (HashSet.fr fsz m0 + BitVec.ofNat 64 136) := by
  have hS1 : fsz ≤ S := by omega
  have hO := hC.outN he hS (o := 280) (n := 16) (by decide) (by decide)
  have e1 := fr_off he.stk hS1 (o := 136) (by decide)
  have e2 := fr_off he.stk hS1 (o := 280) (by decide)
  have w := WordAt.bytes (hC.fr.saved (288, 1#64) (List.mem_append_left _ h2))
  refine ⟨hO.1.1, hO.2, by unfold Apart; omega, hC.fr.saved (280, _) (List.mem_append_left _ h1), ?_, fun i h9 h14 ↦ ?_⟩
  · rw [addr_add]
    exact wordAt_of_bytes (x := 1#64) (by decide) fun i hi ↦ by
      rw [addr_add]
      exact w i (by omega)
  · have h3 : m.dmem.get? (HashSet.fr fsz m0 + BitVec.ofNat 64 (288 + (i - 8))) = some (byteOf 1#64 (i - 8)) :=
      w (i - 8) (by omega)
    rw [show 288 + (i - 8) = 280 + i by omega] at h3
    rw [addr_add, h3]
    obtain rfl | rfl | rfl | rfl | rfl : i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 := by omega
    all_goals rfl

/-- **The zero byte's position**, in RDX: if it is the path's length, the file is opened. -/
theorem e1827_run (hp : NativeRustcX64.Placed code k) (hop : OpenCSpec rt S' tb) (hrd : FileReadSpec rt S' tb) (hcl : CloseSpec rt S')
    (he : Ent rt S σ0 tb m0) (hS : fsz + S' ≤ S) (h : Nul rt S σ0 tb R m0 l C P E D Q e st.data) (hE : E.toNat < 384)
    (hpc : st.pc = Host.addrOf (k + 1827)) : Eventually (step1 Host.exe) (FileEnd rt S k σ0 tb R m0 l C P E e) st := by
  obtain ⟨h, hbp, hz⟩ := h
  have hS1 : fsz ≤ S := by omega
  have hfz : fsz = 832 := rfl
  have less : ∀ q ∈ l.ws, q ∈ l.fs m0 := fun _ h ↦ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem
      _ h))
  refine h.pv.go0 hp w1827 he hS1 hpc 1834 (by decide +kernel) [(0, 0, 8)] (by decide +kernel) rfl
    (by decide +kernel) ⟨fun st1 h1 ↦ e1835_run hp hrd hcl he hS (h.move ((h1.pv rfl 8 rfl).less less) h1.path) h1.pc,
      fun st1 h1 ↦ ?_, trivial⟩
  have hv := h1.pv rfl 0 rfl
  obtain ⟨σ, hC⟩ := hv.cr
  have hdi : reg st1.data .rdi = HashSet.fr fsz m0 + BitVec.ofNat 64 136 := h1.hm.rg .rdi _ rfl
  have hsi : reg st1.data .rsi = HashSet.fr fsz m0 + BitVec.ofNat 64 328 := h1.hm.rg .rsi _ rfl
  have hdx : reg st1.data .rdx = HashSet.fr fsz m0 + BitVec.ofNat 64 280 := h1.hm.rg .rdx _ rfl
  have hOp := hC.outN he hS (o := 328) (n := E.toNat + 1) (by decide) (by omega)
  -- The zero byte is still there: the walk wrote a return address only.
  have hz1 : st1.data.dmem.get? (HashSet.fr fsz m0 + BitVec.ofNat 64 328 + BitVec.ofNat 64 E.toNat) = some 0 := by
    rw [addr_add, ← hz]
    exact h1.fr rfl _ (by omega) fun q hq ↦ by
      rw [List.mem_singleton] at hq
      subst hq
      exact .inr (show 8 ≤ 328 + E.toNat by omega)
  refine Eventually.bind (TopoOrOut.call (hop σ) h1.pc.1 ⟨hC.io he hS (tk := []) (.refl _),
    by rw [hdi]; exact hC.outN he hS (by decide) (by decide),
    by rw [hdi, hdx]; exact opts_ok he hS hC (by simp) (by simp), E.toNat, by rw [hsi]; exact hOp.1.1,
    by rw [hsi]; exact hOp.2, by rw [hsi]; exact hz1⟩) fun st2 h2 ↦ ?_
  rcases h2 with ⟨g1, g2, σ', ef, hf⟩ | h2
  swap
  · exact .done _ (.inr h2)
  rw [hdi] at ef hf
  obtain ⟨hC2, hk⟩ := hC.callF he hS ef g2 (.refl _) [(136, 16)]
    (fun p hp ↦ hp.imp (fun hp ↦ ⟨_, List.mem_singleton_self _, hp⟩) .inl) (fun _ h ↦ h)
    (pcOk_in (in24 (l.fsk m0)) (by decide +kernel))
  have hF : FB rt S σ0 tb R m0 l l.ws 8 C P E D Q 0#64 e st2.data := (h.move hv h1.path).move
    ((⟨⟨σ', hC2⟩, hv.le, hv.le2, l.fsk m0⟩ : PV rt S σ0 tb R m0 l.B (l.fs m0) 8 C P E D Q 0#64 st2.data).less less)
    (hk.sub mem_path)
  refine hF.pv.go0 hp w1834 he hS1 (g1.trans h1.pc.2) 0 (by decide +kernel) [] (by decide +kernel)
    rfl (by decide +kernel) ⟨fun st3 h3 ↦ ?_, trivial⟩
  exact e1839_run hp hrd hcl he hS (hF.move (h3.pv rfl 8 rfl) h3.path) (by rw [h3.ro rfl]; exact hf) h3.pc

/-- **A long path** goes through the heap. -/
theorem e2202_run (hp : NativeRustcX64.Placed code k) (hcs : CStrOpenSpec rt S' tb) (hrd : FileReadSpec rt S' tb)
    (hcl : CloseSpec rt S')
    (he : Ent rt S σ0 tb m0) (hS : fsz + S' ≤ S) (h : FB rt S σ0 tb R m0 l (l.fs m0) 8 C P E D Q 0#64 e st.data)
    (hbp : reg st.data .rbp = E) (h15 : reg st.data .r15 = P) (hE : 384 ≤ E.toNat) (hpc : st.pc = Host.addrOf (k +
    2202)) :
    Eventually (step1 Host.exe) (FileEnd rt S k σ0 tb R m0 l C P E e) st := by
  have hS1 : fsz ≤ S := by omega
  have less : ∀ q ∈ l.ws, q ∈ l.fs m0 := fun _ h ↦ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem
      _ h))
  refine h.pv.go0 hp w2202 he hS1 hpc 2208 (by decide +kernel) [(0, 0, 8)] (by decide +kernel) rfl
    (by decide +kernel) ⟨fun st1 h1 ↦ ?_, trivial⟩
  have hv := h1.pv rfl 0 rfl
  obtain ⟨σ, hC⟩ := hv.cr
  have hdi : reg st1.data .rdi = HashSet.fr fsz m0 + BitVec.ofNat 64 136 := h1.hm.rg .rdi _ rfl
  have hsi : reg st1.data .rsi = P := (h1.hm.rg .rsi _ rfl).trans h15
  have hdx : reg st1.data .rdx = E := (h1.hm.rg .rdx _ rfl).trans hbp
  have hcx : reg st1.data .rcx = HashSet.fr fsz m0 + BitVec.ofNat 64 320 := h1.hm.rg .rcx _ rfl
  have hle := hv.le
  have hc := (hC.bufC (o := 0) (n := E.toNat) he hS mem_path (by omega)).1
  rw [BitVec.add_zero] at hc
  have hOe := hC.outN he hS (o := 320) (n := 8) (by decide) (by decide)
  refine Eventually.bind (TopoOrOut.call (hcs σ (HashSet.fr fsz m0 + BitVec.ofNat 64 280)) h1.pc.1 ⟨hC.io he hS (tk := [])
    (.refl _), by rw [hdi]; exact hC.outN he hS (by decide) (by decide), by rw [hdx]; exact hE,
    by rw [hsi, hdx]; exact hc, by rw [hcx]; exact hOe.1.1, ?_, by rw [hcx]; exact hOe.2,
    by rw [hcx]; exact hC.fr.saved (320, _) (List.mem_append_left _ (by simp)),
    by rw [hdi]; exact opts_ok he hS hC (by simp) (by simp)⟩) fun st2 h2 ↦ ?_
  · rw [hdi, hcx]
    have e1 := fr_off he.stk hS1 (o := 136) (by decide)
    have e2 := fr_off he.stk hS1 (o := 320) (by decide)
    unfold Apart
    omega
  rcases h2 with ⟨g1, g2, σ', ef, hf⟩ | h2
  swap
  · exact .done _ (.inr h2)
  rw [hdi] at ef hf
  obtain ⟨hC2, hk⟩ := hC.callF he hS ef g2 (.refl _) [(136, 16)]
    (fun p hp ↦ hp.imp (fun hp ↦ ⟨_, List.mem_singleton_self _, hp⟩) .inl) (fun _ h ↦ h)
    (pcOk_in (in24 (l.fsk m0)) (by decide +kernel))
  have hF : FB rt S σ0 tb R m0 l l.ws 8 C P E D Q 0#64 e st2.data := (h.move hv h1.path).move
    ((⟨⟨σ', hC2⟩, hv.le, hv.le2, l.fsk m0⟩ : PV rt S σ0 tb R m0 l.B (l.fs m0) 8 C P E D Q 0#64 st2.data).less less)
    (hk.sub mem_path)
  refine hF.pv.go0 hp w2208 he hS1 (g1.trans h1.pc.2) 0 (by decide +kernel) [] (by decide +kernel)
    rfl (by decide +kernel) ⟨fun st3 h3 ↦ ?_, trivial⟩
  exact e1839_run hp hrd hcl he hS (hF.move (h3.pv rfl 8 rfl) h3.path) (by rw [h3.ro rfl]; exact hf) h3.pc

/-- The state of the search through a loop. -/
theorem Nul.kp {m m' : MachineData} {cl : List Reg64} (h : Nul rt S σ0 tb R m0 l C P E D Q e m) (hk : Kp cl m m')
    (h1 : cl.contains .rsp = false) (h2 : cl.contains .rbp = false) : Nul rt S σ0 tb R m0 l C P E D Q e m' :=
  ⟨h.1.move (h.1.pv.kp hk h1) fun _ _ ↦ by rw [hk.mem], (hk.regs .rbp h2).trans h.2.1, by rw [hk.mem]; exact h.2.2⟩

/-- The state of the search through a walk that writes nothing. -/
theorem Nul.walk {lim : List (Nat × Nat × Nat)} {ret : BitVec 64} {lf : Leaf} {st1 : MachineState}
    (h : Nul rt S σ0 tb R m0 l C P E D Q e st.data)
    (h1 : PLf rt S σ0 tb R m0 l.B (l.fs m0) C P E D Q 0#64 [] lim (cenv m0 [] [] st.data ret) k st.data lf st1)
    (hr : lf.S.mem = []) (h2 : lf.S.reg .rbp = some (.reg .rbp))
    (hv : PV rt S σ0 tb R m0 l.B (l.fs m0) 8 C P E D Q 0#64 st1.data) : Nul rt S σ0 tb R m0 l C P E D Q e st1.data :=
  ⟨h.1.move hv h1.path, (h1.hm.rg .rbp _ h2).trans h.2.1, by rw [h1.ro hr]; exact h.2.2⟩

/-- **The last bytes of the search**: `c` of `n` bytes are done. -/
theorem e1812_run (hp : NativeRustcX64.Placed code k) (hop : OpenCSpec rt S' tb) (hrd : FileReadSpec rt S' tb) (hcl : CloseSpec rt S')
    (he : Ent rt S σ0 tb m0) (hS : fsz + S' ≤ S) (h : Nul rt S σ0 tb R m0 l C P E D Q e st.data) (hE : E.toNat < 384)
    (hax : (reg st.data .rax).toNat = E.toNat + 1) (hcx : (reg st.data .rcx).toNat ≤ E.toNat + 1)
    (hpc : st.pc = Host.addrOf (k + 1812)) : Eventually (step1 Host.exe) (FileEnd rt S k σ0 tb R m0 l C P E e) st := by
  have hS1 : fsz ≤ S := by omega
  have hfz : fsz = 832 := rfl
  have less : ∀ q ∈ l.ws, q ∈ l.fs m0 := fun _ h ↦ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem
      _ h))
  refine h.1.pv.go0 hp w1812 he hS1 hpc 0 (by decide +kernel) [] (by decide +kernel) rfl (by decide +kernel)
    ⟨fun st1 h1 ↦ e1835_run hp hrd hcl he hS (h.1.move ((h1.pv rfl 8 rfl).less less) h1.path) h1.pc,
      fun st1 h1 ↦ ?_, trivial⟩
  have h2 := h.walk h1 rfl rfl (h1.pv rfl 8 rfl)
  have hne : reg st.data .rax ≠ reg st.data .rcx := of_decide_eq_false (eq64.symm.trans h1.hc.1)
  have hlt : (reg st.data .rcx).toNat < E.toNat + 1 := Nat.lt_of_le_of_ne hcx fun h3 ↦
    hne (BitVec.eq_of_toNat_eq (hax.trans h3.symm))
  have eax : reg st1.data .rax = reg st.data .rax - reg st.data .rcx := (h1.hm.rg .rax _ rfl).trans sub64
  have nax : (reg st1.data .rax).toNat = E.toNat + 1 - (reg st.data .rcx).toNat := by
    rw [eax, nsub (by omega), hax]
  have ecx : reg st1.data .rcx = reg st.data .rcx := h1.hm.rg .rcx _ rfl
  obtain ⟨σ, hC⟩ := h2.1.pv.cr
  have esi : reg st1.data .rsi = HashSet.fr fsz m0 + BitVec.ofNat 64 (328 + (reg st.data .rcx).toNat) := by
    refine (h1.hm.rg .rsi _ rfl).trans (add64.trans ?_)
    rw [add64, cenv_reg, ← addr_add, ofNat_self]
    show BitVec.ofNat 64 320 + (HashSet.fr fsz m0 + BitVec.ofNat 64 8 + reg st.data .rcx) = _
    generalize HashSet.fr fsz m0 = f
    generalize reg st.data .rcx = c
    bv_omega
  refine Eventually.bind (nulTail_run hp (n := (reg st1.data .rax).toNat) (i0 := 0) (C0 := 0#64)
    (A := reg st1.data .rsi) (BitVec.isLt _) (by rw [esi]; exact hC.frameRd he hS1 (by omega)) (by omega) (by
      rw [show reg st1.data .rdx = 0#64 from h1.hm.rg .rdx _ rfl]) (h1.hm.rg .rdx _ rfl)
    (by rw [ofNat_self, BitVec.zero_add]) h1.pc) fun st2 ⟨hk, h3⟩ ↦ ?_
  have h4 := h2.kp hk rfl rfl
  rcases h3 with ⟨h3, -⟩ | ⟨h3, -⟩
  · exact e1835_run hp hrd hcl he hS (h4.1.move (h4.1.pv.less less) fun _ _ ↦ rfl) h3
  · refine h4.1.pv.go0 hp w1825 he hS1 h3 0 (by decide +kernel) [] (by decide +kernel) rfl (by decide +kernel)
      ⟨fun st3 h5 ↦ ?_, trivial⟩
    exact e1827_run hp hop hrd hcl he hS (h4.walk h5 rfl rfl (h5.pv rfl 8 rfl)) hE h5.pc

/-- **Sixteen bytes at a time.** -/
theorem e1784_run (hp : NativeRustcX64.Placed code k) (hop : OpenCSpec rt S' tb) (hrd : FileReadSpec rt S' tb) (hcl : CloseSpec rt S')
    (he : Ent rt S σ0 tb m0) (hS : fsz + S' ≤ S) (h : Nul rt S σ0 tb R m0 l C P E D Q e st.data) (hE : E.toNat < 384)
    (h16 : 16 ≤ E.toNat + 1) (hax : (reg st.data .rax).toNat = E.toNat + 1)
    (hbx : (reg st.data .rbx).toNat = E.toNat + 1 - 16) (hcx : (reg st.data .rcx).toNat ≤ E.toNat + 1 - 16)
    (hpc : st.pc = Host.addrOf (k + 1784)) : Eventually (step1 Host.exe) (FileEnd rt S k σ0 tb R m0 l C P E e) st := by
  have hfz : fsz = 832 := rfl
  obtain ⟨σ, hC⟩ := h.1.pv.cr
  refine Eventually.bind (nulVec_run hp h16 (by omega) (hC.frameRd he (by omega) (o := 328) (n := E.toNat + 1)
      (by omega))
    (by rw [show reg st.data .rsp = _ from hC.fr.rsp, addr_add]) (he.own_rd hC.body.kept (by simp [topoImageOwn]))
    (he.img.2.2.2.2.1 _ (by simp [topoAligned16])) hbx hcx hpc) fun st1 ⟨hk, h1, h2⟩ ↦ ?_
  exact e1812_run hp hop hrd hcl he hS (h.kp hk rfl rfl) hE (by rw [hk.regs .rax rfl]; exact hax) h2 h1

/-- **The search for a zero byte**, from its start: RBX is the path's length less seven. -/
theorem e1767_run (hp : NativeRustcX64.Placed code k) (hop : OpenCSpec rt S' tb) (hrd : FileReadSpec rt S' tb) (hcl : CloseSpec rt S')
    (he : Ent rt S σ0 tb m0) (hS : fsz + S' ≤ S) (hl : l.Ok m0) (h : Nul rt S σ0 tb R m0 l C P E D Q e st.data)
    (hE : E.toNat < 384) (hbx : (reg st.data .rbx).toNat + 7 = E.toNat)
    (h12 : reg st.data .r12 = HashSet.fr fsz m0 + BitVec.ofNat 64 328) (hpc : st.pc = Host.addrOf (k + 1767)) :
    Eventually (step1 Host.exe) (FileEnd rt S k σ0 tb R m0 l C P E e) st := by
  have hS1 : fsz ≤ S := by omega
  have hfz : fsz = 832 := rfl
  have less : ∀ q ∈ l.ws, q ∈ l.fs m0 := fun _ h ↦ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem
      _ h))
  have hrsp : ∀ {m : MachineData}, Nul rt S σ0 tb R m0 l C P E D Q e m → reg m .rsp + BitVec.ofNat 64 320 =
      HashSet.fr fsz m0 + BitVec.ofNat 64 328 := fun h ↦ by
    obtain ⟨σ, hC⟩ := h.1.pv.cr
    rw [show reg _ .rsp = _ from hC.fr.rsp, addr_add]
  have hbuf : ∀ {m : MachineData} {n : Nat}, Nul rt S σ0 tb R m0 l C P E D Q e m → n ≤ 384 →
      Rd m.dmem (HashSet.fr fsz m0 + BitVec.ofNat 64 328) n := fun h hn ↦ by
    obtain ⟨σ, hC⟩ := h.1.pv.cr
    exact hC.frameRd he hS1 (by omega)
  have eax : ∀ ret, ((Sym.bin .add .W64 (.reg .rbx) (.lit 8)).eval (cenv m0 [] [] st.data ret)).toNat = E.toNat + 1 :=
      fun ret ↦ by
    rw [add64, cenv_reg]
    show (reg st.data .rbx + BitVec.ofNat 64 8).toNat = _
    rw [nadd (by rw [nlit (by decide)]; omega), nlit (by decide)]
    omega
  -- Eight less.
  have m8 : ∀ {m : MachineData} (ret : BitVec 64), reg m .rbx = reg st.data .rbx → 7 < (reg st.data .rbx).toNat →
      ((Sym.bin .add .W64 (.lit 18446744073709551608) (.reg .rbx)).eval (cenv m0 [] [] m ret)).toNat =
        E.toNat + 1 - 16 := fun {m} ret e1 h7 ↦ by
    rw [add64, cenv_reg, e1, BitVec.add_comm]
    show (reg st.data .rbx + BitVec.ofNat 64 18446744073709551608).toNat = _
    rw [nneg (N := 18446744073709551608) (j := 8) (by decide) (by decide) (by omega)]
    omega
  refine h.1.pv.go0 hp w1767 he hS1 hpc 0 (by decide +kernel) [] (by decide +kernel) rfl (by decide +kernel)
    ⟨fun st1 h1 ↦ ?_, fun st1 h1 ↦ ?_, trivial⟩
  all_goals
    have h2 := h.walk h1 rfl rfl (h1.pv rfl 8 rfl)
    have nax : (reg st1.data .rax).toNat = E.toNat + 1 := (congrArg BitVec.toNat (h1.hm.rg .rax _ rfl)).trans (eax _)
    have ebx : reg st1.data .rbx = reg st.data .rbx := h1.hm.rg .rbx _ rfl
    have e12 : reg st1.data .r12 = HashSet.fr fsz m0 + BitVec.ofNat 64 328 := (h1.hm.rg .r12 _ rfl).trans h12
  swap
  · -- At most fifteen bytes.
    refine Eventually.bind (nulShort_run hp (n := E.toNat + 1) (i0 := 0) (by omega) (hbuf h2 (by omega)) (by omega)
      (hrsp h2) (h1.hm.rg .rdx _ rfl) (word_eq nax) h1.pc) fun st2 ⟨hk, h3⟩ ↦ ?_
    have h4 := h2.kp hk rfl rfl
    rcases h3 with ⟨h3, -⟩ | ⟨h3, -⟩
    · exact e1835_run hp hrd hcl he hS (h4.1.move (h4.1.pv.less less) fun _ _ ↦ rfl) h3
    · exact e1827_run hp hop hrd hcl he hS h4 hE h3
  have h7 : 7 < (reg st.data .rbx).toNat := gt64 h1.hc.1
  refine h2.1.pv.go0 hp w1779 he hS1 h1.pc 0 (by decide +kernel) [] (by decide +kernel) rfl (by decide +kernel)
    ⟨fun st2 h3 ↦ ?_, fun st2 h3 ↦ ?_, trivial⟩
  all_goals
    have h4 := h2.walk h3 rfl rfl (h3.pv rfl 8 rfl)
    have nax2 : (reg st2.data .rax).toNat = E.toNat + 1 := (congrArg BitVec.toNat (h3.hm.rg .rax _ rfl)).trans nax
    have ebx2 : reg st2.data .rbx = reg st.data .rbx := (h3.hm.rg .rbx _ rfl).trans ebx
  swap
  · -- The path is at an aligned address.
    refine h4.1.pv.go0 hp w1782 he hS1 h3.pc 0 (by decide +kernel) [] (by decide +kernel) rfl (by decide +kernel)
      ⟨fun st3 h5 ↦ ?_, trivial⟩
    exact e1784_run hp hop hrd hcl he hS (h4.walk h5 rfl rfl (h5.pv rfl 8 rfl)) hE (by omega)
      ((congrArg BitVec.toNat (h5.hm.rg .rax _ rfl)).trans nax2)
      ((congrArg BitVec.toNat (h5.hm.rg .rbx _ rfl)).trans (m8 _ ebx2 h7))
      (by rw [show reg st3.data .rcx = 0#64 from h5.hm.rg .rcx _ rfl]; exact Nat.zero_le _) h5.pc
  · -- The bytes up to an aligned address first.
    have hd : 0 < l.dl.toNat := Nat.pos_of_ne_zero fun h0 ↦ by
      have h5 := of_decide_eq_false (eq64.symm.trans (not_true h3.hc.1))
      refine h5 ((h2.1.pv.ld (o := 56) (x := l.al) (by simp)).trans (Eq.trans ?_ e12.symm))
      rw [hl.2, show l.dl = 0#64 from BitVec.eq_of_toNat_eq h0, BitVec.add_zero]
    have hd7 := hl.1
    refine h4.1.pv.go0 hp w1799 he hS1 h3.pc 0 (by decide +kernel) [] (by decide +kernel) rfl (by decide +kernel)
      ⟨fun st3 h5 ↦ ?_, trivial⟩
    have h6 := h4.walk h5 rfl rfl (h5.pv rfl 8 rfl)
    have e123 : reg st3.data .r12 = l.dl := (h5.hm.rg .r12 _ rfl).trans (h4.1.pv.ld (by simp))
    refine Eventually.bind (nulHead_run hp (n := l.dl.toNat) (i0 := 0) (BitVec.isLt _) (hbuf h6 (by omega)) hd (hrsp h6)
      (h5.hm.rg .rdx _ rfl) (by rw [e123, ofNat_self, BitVec.zero_add]) h5.pc) fun st4 ⟨hk, h8⟩ ↦ ?_
    have h9 := h6.kp hk rfl rfl
    rcases h8 with ⟨h8, -⟩ | ⟨h8, -⟩
    swap
    · exact e1827_run hp hop hrd hcl he hS h9 hE h8
    have nax4 : (reg st4.data .rax).toNat = E.toNat + 1 := by
      rw [hk.regs .rax rfl]
      exact (congrArg BitVec.toNat (h5.hm.rg .rax _ rfl)).trans nax2
    have ebx4 : reg st4.data .rbx = reg st.data .rbx := (hk.regs .rbx rfl).trans ((h5.hm.rg .rbx _ rfl).trans ebx2)
    have e124 : reg st4.data .r12 = l.dl := (hk.regs .r12 rfl).trans e123
    refine h9.1.pv.go0 hp w1808 he hS1 h8 0 (by decide +kernel) [] (by decide +kernel) rfl (by decide +kernel)
      ⟨fun st5 h10 ↦ ?_, fun st5 h10 ↦ ?_, trivial⟩
    all_goals
      have h11 := h9.walk h10 rfl rfl (h10.pv rfl 8 rfl)
      have nax5 := (congrArg BitVec.toNat (h10.hm.rg .rax _ rfl)).trans nax4
      have ecx5 : reg st5.data .rcx = l.dl := (h10.hm.rg .rcx _ rfl).trans e124
    · have h12 := ule64 h10.hc.1
      rw [m8 _ ebx4 h7, cenv_reg, e124] at h12
      exact e1784_run hp hop hrd hcl he hS h11 hE (by omega) nax5
        ((congrArg BitVec.toNat (h10.hm.rg .rbx _ rfl)).trans (m8 _ ebx4 h7)) (by rw [ecx5]; exact h12) h10.pc
    · exact e1812_run hp hop hrd hcl he hS h11 hE nax5 (by rw [ecx5]; omega) h10.pc

omit [Host] in
/-- Where the zero byte after the path goes. -/
theorem nul_off {a b : Nat} (h : a + 7 = b) : 8 + (a + 327) = 328 + b := by omega

/-- **A file is opened and read**, from directive `1759`. -/
theorem file_run (hp : NativeRustcX64.Placed code k) (hcp : MemcpySpec rt S') (hop : OpenCSpec rt S' tb) (hcs : CStrOpenSpec rt S' tb)
    (hrd : FileReadSpec rt S' tb) (hcl : CloseSpec rt S') (he : Ent rt S σ0 tb m0) (hS : fsz + S' ≤ S) (hl : l.Ok m0)
    (h : FB rt S σ0 tb R m0 l (l.fs m0) 8 C P E D Q 0#64 e st.data) (hbp : reg st.data .rbp = E)
    (hbx : (reg st.data .rbx).toNat + 7 = E.toNat) (h15 : reg st.data .r15 = P) (hpc : st.pc = Host.addrOf (k + 1759)) :
    Eventually (step1 Host.exe) (FileEnd rt S k σ0 tb R m0 l C P E e) st := by
  have hS1 : fsz ≤ S := by omega
  have hfz : fsz = 832 := rfl
  have nbx : ∀ {Rs : List Blk} {ret : BitVec 64}, ((Sym.reg .rbx).eval (cenv m0 [] Rs st.data ret)).toNat + 7 = E.toNat
    := hbx
  refine h.pv.goS hp w1759 he hS1 hpc (.inl (by simp [runtimeSyms])) 1766 (by decide +kernel) [(0, 0, 8)]
    (by decide +kernel) rfl (by decide +kernel) ⟨fun st1 h1 ↦ ?_, fun st1 h1 ↦ ?_, trivial⟩
  · have h2 : 376 < _ := gt64 h1.hc.1
    have h3 := nbx (Rs := [(gotAddr "memcpy", 8)]) (ret := (Host.addrOf (k + 1766)).toBitVec)
    exact e2202_run hp hcs hrd hcl he hS (h.move (h1.pv rfl 8 rfl) h1.path) ((h1.hm.rg .rbp _ rfl).trans hbp)
      ((h1.hm.rg .r15 _ rfl).trans h15) (by omega) h1.pc
  have h2 : _ ≤ 376 := le_max h1.hc.1
  have h3 := nbx (Rs := [(gotAddr "memcpy", 8)]) (ret := (Host.addrOf (k + 1766)).toBitVec)
  have hE : E.toNat < 384 := by omega
  refine Eventually.bind ((h1.pv rfl 0 rfl).cpyF hcp he hS h1.pc (o := 328) (len := 383) (n := E.toNat) (by omega)
    (by omega) (Nat.le_refl _) (by decide) (by decide) (h1.hm.rg .rdi _ rfl) ((h1.hm.rg .rsi _ rfl).trans h15)
    (congrArg BitVec.toNat ((h1.hm.rg .rdx _ rfl).trans hbp)) (by decide +kernel)) fun st2 ⟨g1, g2, g3⟩ ↦ ?_
  have hF := (h.move (h1.pv rfl 0 rfl) h1.path).move g3 (g2.sub mem_path)
  have ebx : reg st2.data .rbx = reg st.data .rbx := (g1.2 .rbx rfl).trans (h1.hm.rg .rbx _ rfl)
  have ebp : reg st2.data .rbp = E := (g1.2 .rbp rfl).trans ((h1.hm.rg .rbp _ rfl).trans hbp)
  have e12 : reg st2.data .r12 = HashSet.fr fsz m0 + BitVec.ofNat 64 328 := (g1.2 .r12 rfl).trans (h1.hm.rg .r12 _
      rfl)
  obtain ⟨σ, hC⟩ := g3.cr
  -- The zero byte.
  have hR := hC.frameRd he hS1 (o := 328 + E.toNat) (n := 1) (by omega)
  have hal : ((Sym.bin .add .W64 (.bin .add .W64 (.reg .rsp) (.reg .rbx)) (.lit 327)).eval (wrE st2.data
      (HashSet.fr fsz m0 + BitVec.ofNat 64 (328 + E.toNat)) 1)) = HashSet.fr fsz m0 +
      BitVec.ofNat 64 (328 + E.toNat) := by
    rw [add64, add64]
    show reg st2.data .rsp + reg st2.data .rbx + BitVec.ofNat 64 327 = _
    rw [show reg st2.data .rsp = _ from hC.fr.rsp, ebx, ← ofNat_self (reg st.data .rbx), addr_add, addr_add]
    rw [nul_off hbx]
  refine walk_cases hp w1766 (wrE_wf hR) (fun lf hlf ↦ ?_) g1.1 (wrE_match ⟨alias0 hal, trivial⟩)
    fun lf hlf st3 h4 ↦ ?_ <;> (rw [List.mem_singleton] at hlf; subst hlf)
  · trivial
  obtain ⟨hm, -, hpc3⟩ := h4
  have hwr : Wr [] (InRange (HashSet.fr fsz m0 + BitVec.ofNat 64 (328 + E.toNat)) 1) st2.data st3.data := by
    refine ⟨hm.kept_ro (wrE_wf hR), (hm.sameOutside_within (lim := [(0, 0, 1)]) (wrE_wf hR) (by decide +kernel)).mono
      fun p ⟨q, hq, b, sz, hb, h1, h2⟩ ↦ ?_, hm.df, fun r _ ↦ ?_⟩
    · rw [List.mem_singleton] at hq
      subst hq
      obtain ⟨-, rfl, rfl⟩ := wrE_region hb
      exact (Sym.inRange_iff hR.2).mpr ⟨by simpa using h1, by simpa using h2⟩
    · exact hm.regs r (.reg r) (by cases r <;> rfl)
  obtain ⟨hC3, hk3⟩ := hC.wrF he hS1 hwr rfl (o := 328) (len := 384) (fun p hp ↦ by
      rw [← addr_add] at hp
      exact inRange_piece (by omega) hp) (pcOk_in (in24 (l.fsk m0)) (by decide +kernel))
  have hz := byte_written hm (r := 0) (o := 0) (n := 1) (i := 0) (sz := 1) rfl (by decide) (v := .lit 0)
    (by decide +kernel) (by decide)
  rw [show HashSet.fr fsz m0 + BitVec.ofNat 64 (328 + E.toNat) + BitVec.ofNat 64 (0 + 0) = _ from BitVec.add_zero _]
    at hz
  exact e1767_run hp hop hrd hcl he hS hl ⟨hF.move ⟨⟨σ, hC3⟩, g3.le, g3.le2, l.fsk m0⟩ (hk3.sub mem_path),
    (hwr.regs .rbp rfl).trans ebp,
    hz.trans (congrArg some (by decide : byteOf (BitVec.ofNat 64 0) 0 = 0))⟩ hE
    ((congrArg (·.toNat + 7) ((hwr.regs .rbx rfl).trans ebx)).trans hbx) ((hwr.regs .r12 rfl).trans e12) hpc3

end

end

end ProverAsm.Runtime.Topo.PerfCores
