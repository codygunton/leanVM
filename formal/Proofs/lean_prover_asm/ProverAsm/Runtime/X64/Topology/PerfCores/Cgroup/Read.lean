module

public import ProverAsm.Runtime.X64.Topology.Stops
public import Bridge.ProverX64V3Clmul.Code.Pool.TopologyPerfCores
public meta import Bridge.ProverX64V3Clmul.Code.Pool.TopologyPerfCores
public import Bridge.ProverAsm.Statement.Runtime.Libc
public meta import Bridge.ProverAsm.Statement.Runtime.Libc
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public import ProverAsm.Runtime.X64.Topology.PerfCores.IoErr
public import ProverAsm.Runtime.X64.Topology.PerfCores.IoKit
public import ProverAsm.Runtime.X64.Topology.PerfCores.WalkState
public meta import ProverAsm.Runtime.X64.Topology.PerfCores.WalkState
public import ProverAsm.Runtime.X64.Topology.Read.IoBridge
public import ProverAsm.Runtime.X64.Topology.Read.ReadSpecs
public import ProverAsm.Runtime.X64.Topology.Stat.Contract
public import ProverAsm.Runtime.X64.CallRule
import all Kraken.X64.Semantics
import ProverAsm.Runtime.X64.CallRuleTac

/-!
# `perf_cores`: `/proc/self/cgroup` is read (x86-64)

Directives `0` to `144`: a buffer of 128 bytes, the file opened, the buffer grown to its size, the text read into it.
`read_seg`: to `144` with the text, to `511` with an error in RDX, or to `524` if the file was not opened. The path is
copied to the frame and looked through for a zero byte, which must be its last; nothing is assumed of its bytes, so the
walk has a leaf for each place of one (`okLeaf`).

The frame's words here are the buffer's `Vec`: its capacity, address and length at `112`, `120` and `128` (`bufW`).
-/

namespace ProverAsm.Runtime.Topo.PerfCores

open NativeRustcX64 NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Runtime.Hrk ProverX64V3Clmul.Runtime
open ProverAsm.Runtime.Topo.HashSet hiding mul8 and_high
open NativeRustcX64.Sym hiding toNat_sub_of_le
open ProverX64V3Clmul.Pool.TopologyPerfCores (code jumpTargets)

namespace Cgroup

@[expose] public section

/-- The buffer's `Vec`. -/
abbrev bufW (cap p len : BitVec 64) : List (Nat × BitVec 64) := [(112, cap), (120, p), (128, len)]

/-- The file's path, `/proc/self/cgroup` and a zero byte but for the last one. -/
def pathL : Label := ".Lanon.d74135bdccc798679365a46b1d65ca28.478"

/-- The message of a path with a zero byte in it. -/
def nulL : Label := ".Lanon.d74135bdccc798679365a46b1d65ca28.74"

/-- The test of `malloc`'s result. -/
def nullC : SBool := .cmp .eq .W64 (.bin .and .W64 (.reg .rax) (.reg .rax)) (.lit 0)

/-- The `n` bytes at `o` of the frame hold `v`. -/
def wrote (S1 : SState) (o n : Nat) (v : Sym) : Bool :=
  (List.range n).all fun i ↦ decide (findWrite 0 (o + i) S1.mem = some (v, i))

/-- The buffer's `Vec` is written. -/
def wroteBuf (S1 : SState) : Bool :=
  wrote S1 112 8 (.lit 128) && wrote S1 120 8 (.reg .rax) && wrote S1 128 8 (.lit 0)

/-- **The leaves of the walk from `10`**: `malloc` failed; a zero byte in the path; or the call of `open_c`. -/
def okLeaf (lf : Leaf) : Bool :=
  match lf.stop with
  | .at 2729 => decide (lf.S.reg .rsp = some (.ptr 0 8))
  | .at 86 => decide (lf.S.reg .rsp = some (.ptr 0 8)) && decide ((nullC, false) ∈ lf.conds) && wroteBuf lf.S
  | .call l 82 => decide (l = openCLabel) && decide (lf.S.reg .rsp = some (.ptr 0 0)) &&
      decide ((nullC, false) ∈ lf.conds) && wroteBuf lf.S && wrote lf.S 24 8 (.lit 1881195675648) &&
      wrote lf.S 32 8 (.lit 1) && wrote lf.S 344 2 (.lit 112) && decide (lf.S.reg .rdi = some (.ptr 0 72)) &&
      decide (lf.S.reg .rsi = some (.ptr 0 328)) && decide (lf.S.reg .rdx = some (.ptr 0 24)) &&
      decide (lf.S.reg .r15 = some (.ptr 0 328)) && decide (lf.S.reg .rbx = some (.reg .rax))
  | _ => false

/-- The state of the walk from `10`. -/
def pathS : SState :=
  wst [840, 17] [1] [(.rsp, .ptr 0 8)] [(pathL, 1)] [] [] [(.bin .and .W64 (.ptr 0 328) (.lit 15), 1)]

end

set_option Elab.async false

sym_walk w0 := run code jumpTargets [] 0
  (wst [840, 8] [1] [(.rsp, .ptr 0 832)] [(gotLabel "malloc", 1)] [⟨1, 0, 8, .label "malloc"⟩])
sym_walk w10 := run code jumpTargets [86, 2729] 10 pathS
sym_walk w2729 := run code jumpTargets [] 2729 frameS
sym_walk w86 := run code jumpTargets [96, 524] 86 (wst [840, 24] [1] [(.rsp, .ptr 0 8)] [(nulL, 1)])
sym_walk w82 := run code jumpTargets [96, 524] 82 frameS
sym_walk w104 := run code jumpTargets [131, 511] 104 (wst [840, 8] [1] [(.rsp, .ptr 0 8), (.r15, .ptr 0 328)]
  [(gotLabel "realloc", 1)] [⟨1, 0, 8, .label "realloc"⟩])
sym_walk w125 := run code jumpTargets [127, 511] 125 frameS
sym_walk w127 := run code jumpTargets [131] 127 frameS
sym_walk w131 := run code jumpTargets [] 131 frameS
sym_walk w137 := run code jumpTargets [511] 137 (slotS "close")
sym_walk w141 := run code jumpTargets [144] 141 frameS

public section

theorem wrote_iff {S1 : SState} {o n : Nat} {v : Sym} (h : wrote S1 o n v = true) :
    ∀ i < n, findWrite 0 (o + i) S1.mem = some (v, i) := fun i hi ↦
  of_decide_eq_true (List.all_eq_true.mp h i (List.mem_range.mpr hi))

/-- The size that the buffer grows to is not `0`. -/
theorem grown_pos [Kraken.Labels] {env : Env} {a : Sym} :
    0 < ((Sym.ite (.not (.cmp .ult .W64 a (.lit 257))) a (.lit 256)).eval env).toNat := by
  cases h : (SBool.cmp .ult .W64 a (.lit 257)).eval env
  · rw [HashSet.ite_true (show (SBool.not (.cmp .ult .W64 a (.lit 257))).eval env = true by rw [SBool.eval, h]; rfl)]
    exact Nat.lt_of_lt_of_le (show 0 < (BitVec.ofNat 64 257).toNat by decide) (le64 h)
  · rw [HashSet.ite_false (show (SBool.not (.cmp .ult .W64 a (.lit 257))).eval env = false by rw [SBool.eval, h]; rfl)]
    exact show 0 < (BitVec.ofNat 64 256).toNat by decide

theorem buf_ok {cap p len : BitVec 64} : keptOk (bufW cap p len) = true :=
  keptOk_of [112, 120, 128] rfl (by decide +kernel)

section
variable [Host] {rt : Runtime} {S S' k : Nat} {σ0 σ : RtState} {tb : BitVec 64} {R L : List Blk} {m0 : MachineData}
  {cap p len : BitVec 64} {st : MachineState}

/-- **The end of the read**, from directive `141`. -/
theorem e141_run (hp : NativeRustcX64.Placed code k) (he : Ent rt S σ0 tb m0) (hS : fsz ≤ S)
    (hC : Cr rt S σ0 tb R m0 8 σ (bufBlk p cap.toNat) (bufW cap p len) st.data) (hle : len.toNat ≤ cap.toNat)
    (hpc : st.pc = Host.addrOf (k + 141)) : Eventually (step1 Host.exe) (ReadEnd rt S k σ0 tb R m0) st := by
  have ld : ∀ {o x}, (o, x) ∈ bufW cap p len → (Sym.load 0 o 8).eval
      (cenv m0 [] [] st.data (Host.addrOf (k + 0)).toBitVec) = x := fun h ↦ hC.fr.load (List.mem_append_left _ h)
  refine Cr.step0 (j := 0) (ex' := [(112, cap), (120, p)]) hp w141 he hS hC hpc (by decide +kernel)
    ⟨hC.fr.rsp, trivial⟩ trivial [] (by decide +kernel) rfl
    (fun _ h ↦ List.mem_append_left [(128, len)] h) (miss_of [112, 120] rfl (by decide +kernel))
    ⟨fun st1 h ↦ ?_, trivial⟩
  refine .done _ (.inl ⟨cap, p, ⟨h.pc, σ, h.cr 8 rfl⟩, (h.hm.regs .rbx _ rfl).trans (ld (by simp)), ?_,
    h.hm.regs .r13 _ rfl⟩)
  rw [show reg st1.data .r15 = _ from h.hm.regs .r15 _ rfl, ld (o := 128) (x := len) (by simp)]
  exact hle

/-- **The reader's return**, `137`: an error, or the file is closed. -/
theorem e137_run (hp : NativeRustcX64.Placed code k) (hcl : CloseSpec rt S') (he : Ent rt S σ0 tb m0) (hS : fsz + S' ≤ S)
    (hC : Cr rt S σ0 tb R m0 8 σ (bufBlk p cap.toNat) (bufW cap p len) st.data) (hle : len.toNat ≤ cap.toNat)
    (hr : reg st.data .rax = 0#64 ∨ (reg st.data .rax = 1#64 ∧ IoErrOk (reg st.data .rdx)))
    (hpc : st.pc = Host.addrOf (k + 137)) : Eventually (step1 Host.exe) (ReadEnd rt S k σ0 tb R m0) st := by
  have hS1 : fsz ≤ S := by omega
  have hl : "close" ∈ topoLibcSyms := by simp [topoLibcSyms]
  refine Cr.step (j := 141) (ex' := bufW cap p len) hp w137 he hS1 hC [] [(gotAddr "close", 8)] hpc (by decide +kernel)
    rfl ⟨rfl, rfl, trivial⟩ (fun r hr ↦ by
      rw [List.nil_append, List.mem_singleton] at hr; subst hr
      exact he.img_win hC.body.kept (slot_img hl) (Nat.succ_pos 7)) .nil
    (fun _ h ↦ nomatch h) ⟨hC.fr.rsp, trivial⟩ ⟨rfl, trivial⟩ (fun w hw ↦ ?_) trivial trivial [(0, 0, 8)]
    (by decide +kernel) rfl (fun _ h ↦ h) (miss_of [112, 120, 128] rfl (by decide +kernel)) (fun _ h ↦ nomatch h)
    ⟨fun st1 h ↦ ?_, fun st1 h ↦ ?_, trivial⟩
  · rw [List.mem_singleton] at hw
    subst hw
    exact he.libc_known hC.body hl
  · have h1 : reg st.data .rax = 1#64 := of_decide_eq_true (eq64.symm.trans h.hc.1)
    refine .done _ (.inr (.inl ⟨⟨cap, p, h.pc, σ, (h.cr 8 rfl).withFr ((h.cr 8 rfl).fr.sub fun _ h ↦
      List.mem_append_left [(128, len)] h)⟩, ?_⟩))
    rw [show reg st1.data .rdx = reg st.data .rdx from h.hm.regs .rdx _ rfl]
    exact (hr.resolve_left fun h0 ↦ absurd (h0.symm.trans h1) (by decide)).2
  · refine CallSpec.go (hcl σ) h.pc.1 ((h.cr 0 rfl).callPre he hS) (fun _ h ↦ .inr (.inr (.inr h))) fun st2 ⟨g1, g2, g3⟩ ↦ ?_
    obtain ⟨σ', ef⟩ := g3.eff
    exact e141_run hp he hS1 ((h.cr 0 rfl).call he hS ef g2 (.refl _) (fun _ h ↦ h.elim) (fun _ h ↦ h) buf_ok
      fun _ _ _ _ h ↦ h) hle (g1.trans h.pc.2)

/-- **The file is read**, from directive `131`, into the empty buffer. -/
theorem e131_run (hp : NativeRustcX64.Placed code k) (hcl : CloseSpec rt S') (hte : Read.ToEndSpec rt S') (he : Ent rt S σ0 tb m0)
    (hS : fsz + S' ≤ S) (hC : Cr rt S σ0 tb R m0 8 σ (bufBlk p cap.toNat) (bufW cap p 0#64) st.data)
    (hpc : st.pc = Host.addrOf (k + 131)) : Eventually (step1 Host.exe) (ReadEnd rt S k σ0 tb R m0) st := by
  have hS1 : fsz ≤ S := by omega
  have hfz : fsz = 832 := rfl
  refine Cr.step0 (j := 137) (ex' := bufW cap p 0#64) hp w131 he hS1 hC hpc (by decide +kernel) ⟨hC.fr.rsp, trivial⟩
    trivial [(0, 0, 8)] (by decide +kernel) rfl (fun _ h ↦ h) (miss_of [112, 120, 128] rfl (by decide +kernel))
    ⟨fun st1 h ↦ ?_, trivial⟩
  have hC1 := h.cr 0 rfl
  have hdi : reg st1.data .rdi = HashSet.fr fsz m0 + BitVec.ofNat 64 136 := h.hm.regs .rdi _ rfl
  have hsi : reg st1.data .rsi = HashSet.fr fsz m0 + BitVec.ofNat 64 112 := h.hm.regs .rsi _ rfl
  have w : ∀ o x, (o, x) ∈ bufW cap p 0#64 → WordAt st1.data.dmem (HashSet.fr fsz m0 + BitVec.ofNat 64 o) 8 x.toNat :=
    fun o x hx ↦ hC1.fr.saved (o, x) (List.mem_append_left _ hx)
  have hv : VecAt st1.data.dmem (reg st1.data .rsi) p cap.toNat 0 := by
    rw [hsi]
    refine ⟨w 112 cap (by simp), ?_, ?_, Nat.zero_le _⟩ <;> rw [addr_add]
    · exact w 120 p (by simp)
    · exact w 128 0#64 (by simp)
  have hio := hC1.io he hS (tk := bufBlk p cap.toNat) (L' := []) (by rw [List.append_nil])
  have hargs : Read.IoArgs σ S' (bufBlk p cap.toNat) (reg st1.data .rsi) [(reg st1.data .rdi, 4)] st1.data := by
    rw [hsi, hdi]
    refine Read.ioArgs hio (hC1.outN he hS (by decide) (by decide)) (hC1.offB he hS1 (fun _ h ↦ h) (by decide))
      fun r hr ↦ ?_
    rw [List.mem_singleton] at hr
    subst hr
    have hO := hC1.outN he hS (o := 136) (n := 4) (by decide) (by decide)
    refine ⟨Nat.succ_pos 3, hO.1.1, ?_, hC1.offB he hS1 (fun _ h ↦ h) (show 136 + 4 ≤ fsz + 8 by decide), hO.2⟩
    unfold Apart
    rw [fr_off he.stk hS1 (by decide), fr_off he.stk hS1 (by decide)]
    omega
  refine Eventually.bind (TopoOrOut.call (hte σ p cap.toNat 0) h.pc.1 ⟨hio.1, hargs, hv⟩) fun st2 h2 ↦ ?_
  rcases h2 with ⟨g1, g2, σ', p', cap', len', e, ⟨w0, w8, w16, hle⟩, -, hr⟩ | h2
  swap
  · exact .done _ (.inr (.inr (.inr h2)))
  rw [hsi] at e w0 w8 w16
  obtain ⟨cap', rfl⟩ := word_reg w0
  obtain ⟨len', rfl⟩ := word_reg w16
  rw [addr_add] at w8 w16
  have hC2 := hC1.ioCall he hS (o := 112) (n := 24) (by decide) e g2 (L' := []) (by rw [List.append_nil])
    (fun _ h ↦ h.imp id .inl) (ex' := []) (fun _ h ↦ nomatch h) (by decide +kernel) (by decide +kernel)
  rw [List.append_nil] at hC2
  exact e137_run hp hcl he hS (((hC2.addW (o := 128) (x := len') w16).addW (o := 120) (x := p') w8).addW (o := 112)
    (x := cap') w0) hle hr (g1.trans h.pc.2)

/-- **The buffer grown**, from `realloc`'s return, `125`. -/
theorem e125_run (hp : NativeRustcX64.Placed code k) (hcl : CloseSpec rt S') (hte : Read.ToEndSpec rt S') (he : Ent rt S σ0 tb m0)
    (hS : fsz + S' ≤ S) {q : BitVec 64} (h13 : 0 < (reg st.data .r13).toNat) (hax : reg st.data .rax = q)
    (hC : Cr rt S σ0 tb R m0 8 σ [if q = 0 then (p, 128) else (q, (reg st.data .r13).toNat)] (bufW 128#64 p 0#64)
      st.data)
    (hpc : st.pc = Host.addrOf (k + 125)) : Eventually (step1 Host.exe) (ReadEnd rt S k σ0 tb R m0) st := by
  have hS1 : fsz ≤ S := by omega
  refine Cr.step0 (j := 0) (ex' := bufW 128#64 p 0#64) hp w125 he hS1 hC hpc (by decide +kernel) ⟨hC.fr.rsp, trivial⟩
    trivial [(0, 72, 80)] (by decide +kernel) rfl (fun _ h ↦ h) (miss_of [112, 120, 128] rfl (by decide +kernel))
    ⟨fun st1 h ↦ ?_, fun st1 h ↦ ?_, trivial⟩
  · have hq : q = 0 := hax.symm.trans (zero64 h.hc.1)
    have hC1 := h.cr 8 rfl
    rw [ite_eq_left hq] at hC1
    refine .done _ (.inr (.inl ⟨⟨128#64, p, h.pc, σ, hC1.withFr (hC1.fr.sub fun _ h ↦
      List.mem_append_left [(128, 0#64)] h)⟩, ?_⟩))
    rw [show reg st1.data .rdx = _ from h.hm.regs .rdx _ rfl]
    exact show ¬ (BitVec.ofNat 64 163208757251).toNat % 4 = 1 by decide
  · have hq : q ≠ 0 := fun h0 ↦ ne64 h.hc.1 (hax.trans h0)
    have hC1 := h.cr 8 rfl
    have e13 : reg st1.data .r13 = reg st.data .r13 := h.hm.regs .r13 _ rfl
    have eax : reg st1.data .rax = q := (h.hm.regs .rax _ rfl).trans hax
    rw [ite_eq_right hq] at hC1
    refine Cr.step0 (j := 0) (ex' := [(128, 0#64)]) hp w127 he hS1 hC1 h.pc (by decide +kernel) ⟨hC1.fr.rsp, trivial⟩
      trivial [(0, 112, 128)] (by decide +kernel) rfl (fun _ h ↦ List.mem_append_right [(112, 128#64), (120, p)] h)
      (miss_of [128] rfl (by decide +kernel)) ⟨fun st2 h2 ↦ ?_, trivial⟩
    have hC2 := ((h2.cr 8 rfl).addW (o := 120) (h2.word (by decide) (v := .reg .rax) (by decide +kernel) eax)).addW
      (o := 112) (h2.word (by decide) (v := .reg .r13) (by decide +kernel) e13)
    refine e131_run (σ := σ) hp hcl hte he hS (cap := reg st.data .r13) (p := q) ?_ h2.pc
    rw [show bufBlk q (reg st.data .r13).toNat = [(q, (reg st.data .r13).toNat)] from ite_eq_right (by omega)]
    exact hC2

/-- **The size hint**, from directive `104`: a hint above 128 bytes grows the buffer. -/
theorem e104_run (hp : NativeRustcX64.Placed code k) (hcl : CloseSpec rt S') (hte : Read.ToEndSpec rt S') (hre : ReallocSpec rt S')
    (he : Ent rt S σ0 tb m0) (hS : fsz + S' ≤ S)
    (hC : Cr rt S σ0 tb R m0 8 σ (bufBlk p 128) (bufW 128#64 p 0#64) st.data) (hbx : reg st.data .rbx = p)
    (h15 : reg st.data .r15 = HashSet.fr fsz m0 + BitVec.ofNat 64 328) (hpc : st.pc = Host.addrOf (k + 104)) :
    Eventually (step1 Host.exe) (ReadEnd rt S k σ0 tb R m0) st := by
  have hS1 : fsz ≤ S := by omega
  have hl : "realloc" ∈ runtimeSyms := by simp [runtimeSyms]
  refine Cr.step (j := 125) (ex' := bufW 128#64 p 0#64) hp w104 he hS1 hC [] [(gotAddr "realloc", 8)] hpc
    (by decide +kernel) rfl ⟨rfl, rfl, trivial⟩ (fun r hr ↦ by
      rw [List.nil_append, List.mem_singleton] at hr; subst hr
      exact slot_win he.pre hC.body.at_ hl) .nil
    (fun _ h ↦ nomatch h) ⟨hC.fr.rsp, h15, trivial⟩ ⟨rfl, trivial⟩ (fun w hw ↦ ?_) trivial trivial
    [(0, 0, 8), (0, 328, 336)] (by decide +kernel) rfl (fun _ h ↦ h) (miss_of [112, 120, 128] rfl (by decide +kernel))
    (fun _ h ↦ nomatch h) ⟨fun st1 h ↦ ?_, fun st1 h ↦ ?_, fun st1 h ↦ ?_, trivial⟩
  · rw [List.mem_singleton] at hw
    subst hw
    exact slot_known hC.body.at_ hl
  · exact e131_run hp hcl hte he hS (cap := 128#64) (h.cr 8 rfl) h.pc
  · have hC1 := h.cr 0 rfl
    have hdi : reg st1.data .rdi = p := (h.hm.regs .rdi _ rfl).trans hbx
    have h0 : 0 < (reg st1.data .rsi).toNat := by
      rw [show reg st1.data .rsi = _ from h.hm.regs .rsi _ rfl]
      exact grown_pos
    have e13 : reg st1.data .r13 = reg st1.data .rsi := (h.hm.regs .r13 _ rfl).trans (h.hm.regs .rsi _ rfl).symm
    have hm : (p, 128) ∈ bufBlk p 128 := List.mem_singleton_self _
    have hb := hC1.body.blk (j := fsz) he.pre no_blk hC1.rsp0 hS hm
    have hpre : (reg st1.data .rdi, 128) ∈ σ.live ∧ Mapped st1.data.dmem (reg st1.data .rdi) 128 ∧
        NoWrap (reg st1.data .rdi) 128 ∧
          ∀ i < 128, ¬ scratchRet st1.data S' (reg st1.data .rdi + BitVec.ofNat 64 i) := by
      rw [hdi]
      exact ⟨hC1.body.mem_live hm, hb.1, hb.2.1, fun i hi ↦ (hb.2.2 i hi).2⟩
    refine Eventually.bind (Spec.apply (hre σ 128) h.pc.1 ⟨(hC1.callPre he hS).1, hpre.1, hpre.2.1, hpre.2.2.1,
        hpre.2.2.2,
      h0, (by call_rule hC1.fr.df)⟩) fun st2 ⟨g1, g2, ⟨σ', hc, hh⟩, g3⟩ ↦ ?_
    rw [hdi] at hc
    have e := Eff.of_realloc (q := reg st2.data .rax) (n := (reg st1.data .rsi).toNat) hh g3
      (hc.imp id fun ⟨a, b, c, _, _, d⟩ ↦ ⟨a, b, c, d⟩)
    have hC2 := hC1.call he hS e g2 (L' := []) (.refl _) (fun _ h ↦ h.elim) (fun _ h ↦ h) buf_ok fun _ _ _ _ h ↦ h
    have h13 : reg st2.data .r13 = reg st1.data .rsi := (e.post.1.1 .r13 rfl).trans e13
    exact e125_run hp hcl hte he hS (by rw [h13]; exact h0) rfl (by rw [h13]; exact hC2) (g1.trans h.pc.2)
  · have hC1 := h.cr 8 rfl
    refine .done _ (.inr (.inl ⟨⟨128#64, p, h.pc, σ, hC1.withFr (hC1.fr.sub fun _ h ↦
      List.mem_append_left [(128, 0#64)] h)⟩, ?_⟩))
    rw [show reg st1.data .rdx = _ from h.hm.regs .rdx _ rfl]
    exact show ¬ (BitVec.ofNat 64 163208757251).toNat % 4 = 1 by decide

/-- **`open_c`'s return**, `82`. -/
theorem e82_run (hp : NativeRustcX64.Placed code k) (hcl : CloseSpec rt S') (hte : Read.ToEndSpec rt S') (hre : ReallocSpec rt S')
    (hbc : BufferCapacitySpec rt S' tb) (he : Ent rt S σ0 tb m0) (hS : fsz + S' ≤ S)
    (hC : Cr rt S σ0 tb R m0 8 σ (bufBlk p 128) (bufW 128#64 p 0#64) st.data) (hbx : reg st.data .rbx = p)
    (h15 : reg st.data .r15 = HashSet.fr fsz m0 + BitVec.ofNat 64 328)
    (hr : FileRes st.data.dmem (HashSet.fr fsz m0 + BitVec.ofNat 64 72)) (hpc : st.pc = Host.addrOf (k + 82)) :
    Eventually (step1 Host.exe) (ReadEnd rt S k σ0 tb R m0) st := by
  have hS1 : fsz ≤ S := by omega
  have out : ∀ {st1 : MachineState}, st1.pc = Host.addrOf (k + 524) →
      Cr rt S σ0 tb R m0 8 σ (bufBlk p 128) (bufW 128#64 p 0#64) st1.data →
      Eventually (step1 Host.exe) (ReadEnd rt S k σ0 tb R m0) st1 := fun h1 h2 ↦
    .done _ (.inr (.inr (.inl ⟨128#64, p, h1, σ,
      h2.withFr (h2.fr.sub fun _ h ↦ List.mem_append_left [(128, 0#64)] h)⟩)))
  refine Cr.step0 (j := 104) (ex' := bufW 128#64 p 0#64) hp w82 he hS1 hC hpc (by decide +kernel) ⟨hC.fr.rsp, trivial⟩
    trivial [(0, 0, 8), (0, 136, 140)] (by decide +kernel) rfl (fun _ h ↦ h)
    (miss_of [112, 120, 128] rfl (by decide +kernel))
    ⟨fun st1 h ↦ ?_, fun st1 h ↦ out h.pc (h.cr 8 rfl), fun st1 h ↦ out h.pc (h.cr 8 rfl), fun st1 h ↦ ?_, trivial⟩
  · have hC1 := h.cr 0 rfl
    refine Eventually.bind (TopoOrOut.call (hbc σ) h.pc.1 (hC1.io he hS (.refl _))) fun st2 h2 ↦ ?_
    rcases h2 with ⟨g1, g2, σ', e, -⟩ | h2
    · refine e104_run hp hcl hte hre he hS (hC1.ioCall he hS (o := 8) (n := 0) (by decide) e g2 (.refl _)
        (fun _ h ↦ .inr h) (fun _ h ↦ h) buf_ok (miss_of [112, 120, 128] rfl (by decide +kernel))) ?_ ?_
        (g1.trans h.pc.2)
      · exact (e.post.1.1 .rbx rfl).trans ((h.hm.regs .rbx _ rfl).trans hbx)
      · exact (e.post.1.1 .r15 rfl).trans ((h.hm.regs .r15 _ rfl).trans h15)
    · exact .done _ (.inr (.inr (.inr h2)))
  · -- A boxed error: there is none.
    have hb0 : (cenv m0 [] [] st.data (Host.addrOf (k + 104)).toBitVec).base 0 = HashSet.fr fsz m0 :=
      Env.base_eq (n := fsz + 8) rfl
    rcases hr with h0 | ⟨-, v, hv, h8⟩
    · have hl : (cenv m0 [] [] st.data (Host.addrOf (k + 104)).toBitVec).load 0 72 4 = BitVec.ofNat 64 0 :=
        load_word (congrArg (· + BitVec.ofNat 64 72) hb0) h0
      have h1 := not_false h.hc.2.2.1
      simp only [SBool.eval, Sym.eval, hl] at h1
      exact absurd h1 (by decide)
    · have hl : (Sym.load 0 80 8).eval (cenv m0 [] [] st.data (Host.addrOf (k + 104)).toBitVec) = v :=
        (load_word (by rw [hb0, addr_add]) h8).trans (BitVec.eq_of_toNat_eq (nlit v.isLt))
      exact absurd ((congrArg (fun x : BitVec 64 ↦ x.toNat % 4) hl).symm.trans (boxed h.hc.2.1 h.hc.1)) hv

/-- **A path with a zero byte**, from directive `86`: its error is a constant message. -/
theorem e86_run (hp : NativeRustcX64.Placed code k) (he : Ent rt S σ0 tb m0) (hS : fsz ≤ S)
    (hC : Cr rt S σ0 tb R m0 8 σ (bufBlk p 128) (bufW 128#64 p 0#64) st.data) (hpc : st.pc = Host.addrOf (k + 86)) :
    Eventually (step1 Host.exe) (ReadEnd rt S k σ0 tb R m0) st := by
  have hn : ((Kraken.label! nulL).toBitVec, 24) ∈ topoImageReads := topoReads_lab (by decide +kernel)
  have out : ∀ {st1 : MachineState}, st1.pc = Host.addrOf (k + 524) →
      Cr rt S σ0 tb R m0 8 σ (bufBlk p 128) [(112, 128#64), (120, p)] st1.data →
      Eventually (step1 Host.exe) (ReadEnd rt S k σ0 tb R m0) st1 := fun h1 h2 ↦
    .done _ (.inr (.inr (.inl ⟨128#64, p, h1, σ, h2⟩)))
  refine Cr.step (j := 0) (ex' := [(112, 128#64), (120, p)]) hp w86 he hS hC [] [((Kraken.label! nulL).toBitVec, 24)]
      hpc
    (by decide +kernel) rfl ⟨rfl, rfl, trivial⟩ (fun r hr ↦ by
      rw [List.nil_append, List.mem_singleton] at hr; subst hr
      exact he.img_win hC.body.kept hn (Nat.succ_pos 23)) .nil
    (fun _ h ↦ nomatch h) ⟨hC.fr.rsp, trivial⟩ ⟨rfl, trivial⟩ (fun _ h ↦ nomatch h) trivial trivial []
    (by decide +kernel) rfl (fun _ h ↦ List.mem_append_left [(128, 0#64)] h)
      (miss_of [112, 120] rfl (by decide +kernel))
    (fun _ h ↦ nomatch h)
    ⟨fun st1 h ↦ out h.pc (h.cr 8 rfl), fun st1 h ↦ out h.pc (h.cr 8 rfl), fun st1 h ↦ ?_, trivial⟩
  have h1 := boxed h.hc.2.1 h.hc.1
  have h2 : (Kraken.label! nulL).toBitVec.toNat % 4 = 0 := he.img.2.2.2.2.2.2.1 _ (by simp [topoMessages, nulL])
  exact absurd (h2.symm.trans h1) (by decide)

/-- **From `malloc`'s return**, `10`: the path is copied and looked through, and the file opened. -/
theorem e10_run (hp : NativeRustcX64.Placed code k) (hcl : CloseSpec rt S') (hte : Read.ToEndSpec rt S') (hre : ReallocSpec rt S')
    (hbc : BufferCapacitySpec rt S' tb) (hop : OpenCSpec rt S' tb) (he : Ent rt S σ0 tb m0) (hS : fsz + S' ≤ S)
    {lv : List Leaf} (hw : run code jumpTargets [86, 2729] 10 pathS = some lv) (hok : lv.all okLeaf = true)
    (hj : retsTo 82 lv = true)
    (hlim : (lv.all fun lf ↦ writesWithin lf.S [(0, 0, 8), (0, 24, 40), (0, 112, 136), (0, 328, 346)]) = true)
    (hC : Cr rt S σ0 tb R m0 8 σ (if reg st.data .rax = 0 then [] else [(reg st.data .rax, 128)]) [] st.data)
    (hpc : st.pc = Host.addrOf (k + 10)) : Eventually (step1 Host.exe) (ReadEnd rt S k σ0 tb R m0) st := by
  have hS1 : fsz ≤ S := by omega
  have hfz : fsz = 832 := rfl
  have hn : ((Kraken.label! pathL).toBitVec, 17) ∈ topoImageReads := topoReads_lab (by decide +kernel)
  refine Cr.step (j := 82) (ex' := []) hp hw he hS1 hC [] [((Kraken.label! pathL).toBitVec, 17)] hpc hj rfl
    ⟨rfl, rfl, trivial⟩ (fun r hr ↦ by
      rw [List.nil_append, List.mem_singleton] at hr; subst hr
      exact he.img_win hC.body.kept hn (Nat.succ_pos 16)) .nil
    (fun _ h ↦ nomatch h) ⟨hC.fr.rsp, trivial⟩ ⟨rfl, trivial⟩ (fun _ h ↦ nomatch h) trivial
    ⟨he.al16 hS1 (Env.base_eq (n := fsz + 8) rfl) 328 (by decide) (by decide), trivial⟩ _ hlim (by decide +kernel)
    (fun _ h ↦ h) (by decide +kernel) (fun _ h ↦ nomatch h) (allOf_of_forall fun lf hlf st1 h ↦ ?_)
  have hlo := List.all_eq_true.mp hok lf hlf
  obtain ⟨cs, S1, stop⟩ := lf
  -- The buffer, where `malloc` gave one.
  have buf : ∀ {d : Nat}, S1.reg .rsp = some (.ptr 0 (d : Int)) → (nullC, false) ∈ cs → wroteBuf S1 = true →
      Cr rt S σ0 tb R m0 d σ (bufBlk (reg st.data .rax) 128) (bufW 128#64 (reg st.data .rax) 0#64) st1.data :=
    fun {d} h1 h2 h3 ↦ by
      simp only [wroteBuf, Bool.and_eq_true] at h3
      have hne : reg st.data .rax ≠ 0 := ne64 (mem_of_allOf h.hc h2)
      have hC1 := h.cr d h1
      rw [ite_eq_right hne] at hC1
      exact ((hC1.addW (o := 128) (h.word (by decide) (wrote_iff h3.2) rfl)).addW (o := 120)
        (h.word (by decide) (wrote_iff h3.1.2) rfl)).addW (o := 112) (h.word (by decide) (wrote_iff h3.1.1) rfl)
  unfold okLeaf at hlo
  split at hlo
  · -- `malloc` failed.
    rename_i e
    have hsp := of_decide_eq_true hlo
    have hq := h.pc
    simp only at e
    rw [e] at hq
    exact Cr.step0 (j := 2733) (ex' := []) hp w2729 he hS1 (h.cr 8 hsp) hq (by decide +kernel)
      ⟨(h.cr 8 hsp).fr.rsp, trivial⟩ trivial [(0, 0, 8)] (by decide +kernel) rfl (fun _ h ↦ h) (by decide +kernel)
      ⟨fun st2 h2 ↦ .done _ (.inr (.inr (.inr (.of_call .cgroupText hp h2.pc (one_ne (h2.hm.regs .rdi _ rfl)))))), trivial⟩
  · rename_i e
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hlo
    have hq := h.pc
    simp only at e
    rw [e] at hq
    exact e86_run hp he hS1 (buf (d := 8) hlo.1.1 hlo.1.2 hlo.2) hq
  · -- The call.
    rename_i l e
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hlo
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hl, hsp⟩, hcm⟩, hbuf⟩, h24⟩, h32⟩, h344⟩, hdi⟩, hsi⟩, hdx⟩, h15⟩, hbx⟩ := hlo
    have hq := h.pc
    simp only at e
    rw [e, hl] at hq
    have hC1 := buf (d := 0) hsp hcm hbuf
    have pt : ∀ {r : Reg64} {o : Nat}, S1.reg r = some (.ptr 0 (o : Int)) →
        reg st1.data r = HashSet.fr fsz m0 + BitVec.ofNat 64 o := fun {r o} hr ↦
      (h.hm.regs r _ hr).trans (eval_ptr (sz := fsz + 8) rfl o)
    have edi := pt (o := 72) hdi
    have esi := pt (o := 328) hsi
    have edx := pt (o := 24) hdx
    have by32 : ∀ i < 8, st1.data.dmem.get? (HashSet.fr fsz m0 + BitVec.ofNat 64 (32 + i)) = some (byteOf 1#64 i) :=
      fun i hi ↦ byte_written h.hm (r := 0) (sz := fsz + 8) rfl (by decide) (wrote_iff h32) hi
    have hO := hC1.outN he hS (o := 24) (n := 16) (by decide) (by decide)
    have hP := hC1.outN he hS (o := 328) (n := 18) (by decide) (by decide)
    refine Eventually.bind (TopoOrOut.call (hop σ) hq.1 ⟨hC1.io he hS (.refl _), by
        rw [edi]; exact hC1.outN he hS (by decide) (by decide), ?_, 17, ?_, ?_, ?_⟩) fun st2 h2 ↦ ?_
    · rw [edi, edx]
      refine ⟨hO.1.1, hO.2, ?_, h.word (by decide) (wrote_iff h24) rfl, ?_, fun i hi1 hi2 ↦ ?_⟩
      · unfold Apart
        rw [fr_off he.stk hS1 (by decide), fr_off he.stk hS1 (by decide)]
        omega
      · rw [addr_add]
        refine wordAt_of_bytes (x := 1#64) (n := 1) (by decide) fun i hi ↦ ?_
        rw [addr_add]
        exact by32 i (by omega)
      · rw [addr_add]
        have h1 := by32 (i - 8) (by omega)
        rw [show 32 + (i - 8) = 24 + i by omega] at h1
        rw [h1]
        have h3 : ∀ j < 8, 0 < j → byteOf 1#64 j = 0 := by decide
        rw [h3 _ (by omega) (by omega)]
    · rw [esi]; exact hP.1.1
    · rw [esi]; exact hP.2
    · rw [esi, addr_add]
      exact (byte_written h.hm (r := 0) (o := 344) (n := 2) (i := 1) (sz := fsz + 8) rfl (by decide) (wrote_iff h344)
        (by decide)).trans (congrArg some (show byteOf (BitVec.ofNat 64 112) 1 = 0 by decide))
    · rcases h2 with ⟨g1, g2, σ', ef, hr⟩ | h2
      swap
      · exact .done _ (.inr (.inr (.inr h2)))
      rw [edi] at ef hr
      refine e82_run hp hcl hte hre hbc he hS (p := reg st.data .rax) (hC1.ioCall he hS (o := 72) (n := 16) (by decide)
          ef
        g2 (.refl _) (fun _ h ↦ h.imp id .inl) (fun _ h ↦ h) buf_ok (miss_of [112, 120, 128] rfl (by decide +kernel)))
        ((ef.post.1.1 .rbx rfl).trans (h.hm.regs .rbx _ hbx)) ((ef.post.1.1 .r15 rfl).trans (pt (o := 328) h15)) hr
        (g1.trans hq.2)
  · exact absurd hlo (by decide)

/-- **The entry.** -/
theorem e0_run (hp : NativeRustcX64.Placed code k) (hcl : CloseSpec rt S') (hte : Read.ToEndSpec rt S') (hmal : MallocSpec rt S')
    (hre : ReallocSpec rt S') (hbc : BufferCapacitySpec rt S' tb) (hop : OpenCSpec rt S' tb) (he : Ent rt S σ0 tb m0)
    (hR : σ0.live.Perm R) (hS : fsz + S' ≤ S) (h : Start k m0 st) :
    Eventually (step1 Host.exe) (ReadEnd rt S k σ0 tb R m0) st := by
  have hS1 : fsz ≤ S := by omega
  have hl : "malloc" ∈ runtimeSyms := by simp [runtimeSyms]
  obtain ⟨hpc, hd⟩ := h
  subst hd
  have hk0 : KeptOff (Zone σ0 [] st.data) st.data.dmem st.data.dmem := kept_start
  have hB0 : Body rt σ0 [] (WrC S tb st.data) R st.data σ0 [] st.data := Body.start he.pre hR
  refine wstep (F := fsz) (Ws := []) (Rs := [(gotAddr "malloc", 8)]) (j := 10) hp w0
    (wenv_wf he.stk hS1 (stack_kept hk0 he.pre no_blk) (fun r hr ↦ by
      rw [List.nil_append, List.mem_singleton] at hr; subst hr; exact slot_win he.pre hB0.at_ hl) .nil
      fun _ h ↦ nomatch h) hpc (by decide +kernel) rfl ⟨rfl, rfl, trivial⟩ ⟨(BitVec.sub_add_cancel _ _).symm, trivial⟩
    ⟨rfl, trivial⟩ (fun w hw ↦ ?_) trivial trivial [(0, 0, 8), (0, 784, 832)] (by decide +kernel)
    fun lf hlf st1 hh hk hs ↦ ?_
  · rw [List.mem_singleton] at hw
    subst hw
    exact slot_known hB0.at_ hl
  rw [List.mem_singleton] at hlf
  subst hlf
  obtain ⟨hm, -, hpc1⟩ := hh
  have hC1 : Cr rt S σ0 tb R st.data 0 σ0 [] [] st1.data := by
    refine ⟨hB0.leaf he.wr he.stk hS1 (Ws := []) (fun _ h ↦ nomatch h) hk hs (b := fsz) (by decide +kernel)
      (Nat.le_refl _) (fun _ h ↦ .inl h) (fun _ h ↦ nomatch h), Fr.start (Ws := []) he.stk hS1 (fun _ h ↦ nomatch h)
      he.call.2.1 hm hs (by decide +kernel) rfl (by decide +kernel) (by decide +kernel), fun h0 ↦ random_of_same
        (fun p hp ↦ hs p fun hq ↦ ?_) h0⟩
    rcases inLim (Ws := []) (b := fsz) (by decide +kernel) hq with hq | ⟨_, hw, _⟩
    · refine (he.stat_still hp).2 ((ProverX64V3Clmul.KeccakGkr.scratchRet_iff he.stk.1 he.stk.2.1).mpr ?_)
      have h1 := he.stk.1
      rw [fr_toNat he.stk hS1] at hq
      omega
    · exact nomatch hw
  have hdi : (reg st1.data .rdi).toNat = 128 := congrArg BitVec.toNat (hm.regs .rdi _ rfl)
  refine Eventually.bind (Spec.apply (hmal σ0) hpc1.1 ⟨(hC1.callPre he hS).1, by rw [hdi]; decide, (by call_rule hC1.fr.df)⟩)
    fun st2 ⟨g1, g2, ⟨σ', ha⟩, g3⟩ ↦ ?_
  have e := Eff.of_allocated ha g3
  rw [hdi] at e
  have hC2 := hC1.call he hS e g2 (L' := []) (.refl _) (fun _ h ↦ h.elim) (ex' := []) (fun _ h ↦ h) (by decide +kernel)
    fun _ _ _ _ h ↦ h
  rw [List.append_nil] at hC2
  exact e10_run hp hcl hte hre hbc hop he hS w10 (by decide +kernel) (by decide +kernel) (by decide +kernel) hC2
    (g1.trans hpc1.2)

end

/-- **The segment `read`.** -/
theorem read_seg [Host] {rt : Runtime} {S S' k : Nat} {tb : BitVec 64} (hp : NativeRustcX64.Placed code k) (hcl : CloseSpec rt S')
    (hte : Read.ToEndSpec rt S') (hmal : MallocSpec rt S') (hre : ReallocSpec rt S') (hbc : BufferCapacitySpec rt S' tb)
    (hop : OpenCSpec rt S' tb) (hS : fsz + S' ≤ S) :
    Seg rt S tb (fun _ _ m0 ↦ Start k m0) (fun σ0 R m0 ↦ ReadEnd rt S k σ0 tb R m0) :=
  fun _ _ _ he hR _ h ↦ e0_run hp hcl hte hmal hre hbc hop he hR hS h

#guard_axioms read_seg

end

end Cgroup

end ProverAsm.Runtime.Topo.PerfCores
