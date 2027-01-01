module

public import ProverAsm.Runtime.X64.Topology.Stops
public import Bridge.ProverX64V3Clmul.Code.Pool.TopologyPerfCores
public meta import Bridge.ProverX64V3Clmul.Code.Pool.TopologyPerfCores
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public import ProverAsm.Runtime.X64.Topology.PerfCores.IoErr
public import ProverAsm.Runtime.X64.Topology.PerfCores.IoKit
public import ProverAsm.Runtime.X64.Topology.PerfCores.WalkState
public meta import ProverAsm.Runtime.X64.Topology.PerfCores.WalkState
import all Kraken.X64.Semantics

/-!
# `perf_cores`: the process status is read (x86-64)

Directives `637` to `684`: `/proc/thread-self/status` into the frame's slot `320`, or, if that fails,
`/proc/self/status` into the slot `64`. `status_seg`: to `684` with the text, or to `1402` if both fail.
-/

namespace ProverAsm.Runtime.Topo.PerfCores

open NativeRustcX64 NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Runtime.Hrk ProverX64V3Clmul.Runtime
open ProverAsm.Runtime.Topo.HashSet hiding mul8 and_high
open NativeRustcX64.Sym hiding toNat_sub_of_le
open ProverX64V3Clmul.Pool.TopologyPerfCores (code jumpTargets)

namespace Status0

@[expose] public section

/-- The word of an error: a `String`'s capacity is never this. -/
abbrev noStr : BitVec 64 := 18446744073709551615#64

/-- **What `read_to_string` left** at the offset `o` of the frame: an error, or a `String`. -/
def Res [Kraken.Labels] (rt : Runtime) (S : Nat) (σ0 : RtState) (tb : BitVec 64) (R : List Blk) (m0 : MachineData)
    (o : Nat) (m : MachineData) : Prop :=
  ∃ σ, (∃ v, IoErrOk v ∧ Cr rt S σ0 tb R m0 8 σ [] [(o, noStr), (o + 8, v)] m) ∨
    ∃ cap p len, Cr rt S σ0 tb R m0 8 σ (bufBlk p cap.toNat) [(o, cap), (o + 8, p), (o + 16, len)] m ∧
      len.toNat ≤ cap.toNat ∧ cap ≠ noStr ∧ StrAt m.dmem p len.toNat

end

set_option Elab.async false

sym_walk w637 := run code jumpTargets [] 637 frameS
sym_walk w643 := run code jumpTargets [665] 643
  (wst [840] [] [(.rsp, .ptr 0 8)] [] [] [] [(.bin .and .W64 (.ptr 0 72) (.lit 15), 1)])
sym_walk w656 := run code jumpTargets [663, 665] 656 frameS
sym_walk w665 := run code jumpTargets [684, 1330, 1402] 665
  (wst [840, 16, 16] [1, 2] [(.rsp, .ptr 0 8)] [(".LCPI584_4", 1), (".LCPI584_5", 2)] [] []
    [(.bin .and .W64 (.ptr 1 0) (.lit 15), 1), (.bin .and .W64 (.ptr 2 0) (.lit 15), 1)])

public section

section
variable [Host] {rt : Runtime} {S S' k : Nat} {σ0 σ : RtState} {tb : BitVec 64} {R : List Blk} {m0 : MachineData}
  {st : MachineState}

/-- **A call of `read_to_string`**, its result at the offset `o`, for the path of `n` bytes at the label `l`. -/
theorem read_call {o j n : Nat} {l : Label} (hr : ReadStrSpec rt S' tb) (he : Ent rt S σ0 tb m0) (hS : fsz + S' ≤ S)
    (hC : Cr rt S σ0 tb R m0 0 σ [] [] st.data)
    (hpc : st.pc = Kraken.label! readStrLabel ∧ retOf st.data = Host.addrOf (k + j)) (h8 : 8 ≤ o) (ho : o + 24 ≤ fsz)
    (hms : missOk (kept []) [(0, o, o + 24)] = true) (hl : (l, n) ∈ topoImageOwn)
    (hdi : reg st.data .rdi = HashSet.fr fsz m0 + BitVec.ofNat 64 o) (hsi : reg st.data .rsi =
      (Kraken.label! l).toBitVec)
    (hdx : (reg st.data .rdx).toNat = n) :
    Eventually (step1 Host.exe) (fun st' ↦ (st'.pc = Host.addrOf (k + j) ∧
      (∀ r, calleeSaved r = true → reg st'.data r = reg st.data r) ∧ Res rt S σ0 tb R m0 o st'.data) ∨ TopoOut rt st') st :=
        by
  refine (TopoOrOut.call (hr σ) hpc.1 ⟨hC.io he hS (.refl _), by rw [hdi]; exact hC.outN he hS h8 (by omega), by
    rw [hsi, hdx]; exact hC.imgC he hS (own_img hl)⟩).mono fun st' h ↦ h.imp (fun ⟨g1, g2, σ', g3⟩ ↦ ?_) id
  rw [hdi] at g3
  have back : ∀ {gv}, Eff rt S' σ σ' (fun q ↦ InRange (HashSet.fr fsz m0 + BitVec.ofNat 64 o) 24 q ∨ IoG q) [] gv
      st.data
      st'.data → Cr rt S σ0 tb R m0 8 σ' gv [] st'.data := fun {gv} e ↦ by
    have h := hC.ioCall he hS ho e g2 (.refl _) (fun _ h ↦ h) (ex' := []) (fun _ h ↦ h) (by decide +kernel) hms
    rwa [List.append_nil] at h
  rcases g3 with ⟨e, w0, v, hv, w8⟩ | ⟨p, cap, len, e, ⟨w0, w8, w16, hle⟩, hcap, hs⟩
  · refine ⟨g1.trans hpc.2, e.post.1.1, σ', .inl ⟨v, hv, ((back e).addW (o := o + 8) (x := v) ?_).addW (o := o)
      (x := noStr) w0⟩⟩
    rw [← addr_add]
    exact w8
  · obtain ⟨c, rfl⟩ := word_reg w0
    obtain ⟨n', rfl⟩ := word_reg w16
    refine ⟨g1.trans hpc.2, e.post.1.1, σ', .inr ⟨c, p, n', (((back e).addW (o := o + 16) (x := n') ?_).addW
        (o := o + 8)
      (x := p) ?_).addW (o := o) (x := c) w0, hle, fun h0 ↦ ?_, hs⟩⟩
    · rw [← addr_add]
      exact w16
    · rw [← addr_add]
      exact w8
    · rw [h0] at hcap
      exact absurd hcap (by decide)

/-- **The result is looked at**, from directive `665`. -/
theorem e665_run (hp : NativeRustcX64.Placed code k) (he : Ent rt S σ0 tb m0) (hS : fsz ≤ S) (hr : Res rt S σ0 tb R m0 72 st.data)
    (hc : CountOk (reg st.data .r14)) (hpc : st.pc = Host.addrOf (k + 665)) :
    Eventually (step1 Host.exe) (StatusEnd rt S k σ0 tb R m0) st := by
  have m4 : (".LCPI584_4", 16) ∈ topoImageOwn := by simp [topoImageOwn]
  have m5 : (".LCPI584_5", 16) ∈ topoImageOwn := by simp [topoImageOwn]
  have a4 : (Kraken.label! ".LCPI584_4").toBitVec.toNat % 2 ^ 4 = 0 := he.img.2.2.2.2.1 _ (by simp [topoAligned16])
  have a5 : (Kraken.label! ".LCPI584_5").toBitVec.toNat % 2 ^ 4 = 0 := he.img.2.2.2.2.1 _ (by simp [topoAligned16])
  -- The walk, from a state with any blocks and words.
  have key : ∀ {σ L ex}, Cr rt S σ0 tb R m0 8 σ L ex st.data → ∀ {Q : MachineState → Prop},
      AllOf (fun lf ↦ ∀ st', CrLeaf rt S σ0 tb R m0 σ L [] (cenv m0 []
        [((Kraken.label! ".LCPI584_4").toBitVec, 16), ((Kraken.label! ".LCPI584_5").toBitVec, 16)] st.data
          (Host.addrOf (k + 0)).toBitVec) k lf st' → Eventually (step1 Host.exe) Q st')
        [⟨_, w665.S0, .at 1402⟩, ⟨_, w665.S1, .at 1402⟩, ⟨_, w665.S1, .at 1330⟩, ⟨_, w665.S2, .at 684⟩] →
      Eventually (step1 Host.exe) Q st := fun {σ L ex} hC {Q} cont ↦ by
    refine Cr.step (j := 0) (ex' := []) hp w665 he hS hC []
      [((Kraken.label! ".LCPI584_4").toBitVec, 16), ((Kraken.label! ".LCPI584_5").toBitVec, 16)] hpc (by decide +kernel)
      rfl ⟨rfl, rfl, rfl, trivial⟩ (fun r hr ↦ ?_) .nil (fun _ h ↦ nomatch h) ⟨hC.fr.rsp, trivial⟩ ⟨rfl, rfl, trivial⟩
      (fun _ h ↦ nomatch h) trivial ⟨aligned_bound (k := 4) (by decide) a4, aligned_bound (k := 4) (by decide) a5,
        trivial⟩ [(0, 56, 72), (0, 104, 112)] (by decide +kernel) rfl (fun _ h ↦ nomatch h) (by decide +kernel)
      (fun _ h ↦ nomatch h) cont
    simp only [List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact he.img_win hC.body.kept (own_img m4) (Nat.succ_pos 15)
    · exact he.img_win hC.body.kept (own_img m5) (Nat.succ_pos 15)
  obtain ⟨σ, ⟨v, hv, hC⟩ | ⟨cap, p, len, hC, hle, hcap, hs⟩⟩ := hr
  · have e72 := hC.fr.load (Ws := []) (Rs := [((Kraken.label! ".LCPI584_4").toBitVec, 16),
      ((Kraken.label! ".LCPI584_5").toBitVec, 16)]) (ret := (Host.addrOf (k + 0)).toBitVec) (o := 72) (x := noStr)
      (List.mem_append_left _ (by simp))
    have e80 := hC.fr.load (Ws := []) (Rs := [((Kraken.label! ".LCPI584_4").toBitVec, 16),
      ((Kraken.label! ".LCPI584_5").toBitVec, 16)]) (ret := (Host.addrOf (k + 0)).toBitVec) (o := 80) (x := v)
      (List.mem_append_left _ (by simp))
    have done : ∀ {lf} {st1 : MachineState}, CrLeaf rt S σ0 tb R m0 σ [] [] (cenv m0 []
        [((Kraken.label! ".LCPI584_4").toBitVec, 16), ((Kraken.label! ".LCPI584_5").toBitVec, 16)] st.data
          (Host.addrOf (k + 0)).toBitVec) k lf st1 → lf.S.reg .rsp = some (.ptr 0 ((8 : Nat) : Int)) →
        lf.stop = .at 1402 → lf.S.reg .r14 = some (.reg .r14) →
        Eventually (step1 Host.exe) (StatusEnd rt S k σ0 tb R m0) st1 := fun {lf st1} h h1 h2 h3 ↦ by
      have h4 := h.pc
      rw [h2] at h4
      refine .done _ (.inr (.inl ⟨⟨h4, σ, h.cr 8 h1⟩, ?_⟩))
      rw [show reg st1.data .r14 = reg st.data .r14 from h.hm.regs .r14 _ h3]
      exact hc
    refine key hC ⟨fun st1 h ↦ done h rfl rfl rfl, fun st1 h ↦ done h rfl rfl rfl, fun st1 h ↦ ?_, fun st1 h ↦ ?_,
      trivial⟩
    · exact absurd ((congrArg (fun x : BitVec 64 ↦ x.toNat % 4) e80).symm.trans (boxed h.hc.2.1 h.hc.1)) hv
    · exact absurd e72 (of_decide_eq_false (eq64.symm.trans h.hc.1))
  · have ld : ∀ {o x}, (o, x) ∈ [(72, cap), (72 + 8, p), (72 + 16, len)] → (Sym.load 0 o 8).eval (cenv m0 []
        [((Kraken.label! ".LCPI584_4").toBitVec, 16), ((Kraken.label! ".LCPI584_5").toBitVec, 16)] st.data
          (Host.addrOf (k + 0)).toBitVec) = x := fun h ↦ hC.fr.load (List.mem_append_left _ h)
    have e72 := ld (o := 72) (x := cap) (by simp)
    have e80 := ld (o := 80) (x := p) (by simp)
    have e88 := ld (o := 88) (x := len) (by simp)
    refine key hC ⟨fun st1 h ↦ ?_, fun st1 h ↦ ?_, fun st1 h ↦ ?_, fun st1 h ↦ ?_, trivial⟩
    · exact absurd (e72.symm.trans (of_decide_eq_true (eq64.symm.trans h.hc.2.1))) hcap
    · exact absurd (e72.symm.trans (of_decide_eq_true (eq64.symm.trans h.hc.2.2.1))) hcap
    · exact absurd (e72.symm.trans (of_decide_eq_true (eq64.symm.trans h.hc.2.2.1))) hcap
    · have ebp : reg st1.data .rbp = len := (h.hm.regs .rbp _ rfl).trans e88
      refine .done _ (.inl ⟨p, cap, reg st.data .r14, ⟨h.pc, σ,
        (((h.cr 8 rfl).addW (o := 104) (h.word (by decide) (v := .load 0 72 8) (by decide +kernel) e72)).addW (o := 64)
          (h.word (by decide) (v := .reg .r14) (by decide +kernel) rfl)).addW (o := 56)
            (h.word (by decide) (v := .load 0 80 8) (by decide +kernel) e80)⟩, hc,
        (h.hm.regs .rsi _ rfl).trans e80, by rw [ebp]; exact hle, h.hm.regs .rbx _ rfl, h.hm.regs .rax _ rfl, ?_⟩)
      rw [ebp]
      obtain ⟨cs, g1, g2⟩ := hs
      refine ⟨cs, fun i hi ↦ (h.keeps he hC (a := p) (n := cap.toNat) ?_ i (by omega)).trans (g1 i hi), g2⟩
      rw [bufBlk, ite_eq_right (by omega)]
      exact List.mem_singleton_self _

/-- **The status is read**, from directive `637`. -/
theorem status_run (hp : NativeRustcX64.Placed code k) (hr : ReadStrSpec rt S' tb) (he : Ent rt S σ0 tb m0) (hS : fsz + S' ≤ S)
    (h : Counted rt S k σ0 tb R m0 st) : Eventually (step1 Host.exe) (StatusEnd rt S k σ0 tb R m0) st := by
  have hS1 : fsz ≤ S := by omega
  obtain ⟨⟨hpc, σ, hC⟩, hc⟩ := h
  refine Cr.step0 (j := 643) (ex' := []) hp w637 he hS1 hC hpc (by decide +kernel) ⟨hC.fr.rsp, trivial⟩ trivial
    [(0, 0, 8)] (by decide +kernel) rfl (fun _ h ↦ h) (by decide +kernel) ⟨fun st1 h ↦ ?_, trivial⟩
  refine Eventually.bind (read_call (o := 328) (l := ".Lanon.607ba1a7bd7acfc380732952602b524f.45") (n := 24) hr he hS
    (h.cr 0 rfl) h.pc (by decide) (by decide) (by decide +kernel) (by simp [topoImageOwn]) (h.hm.regs .rdi _ rfl)
    (h.hm.regs .rsi _ rfl) (congrArg BitVec.toNat (h.hm.regs .rdx _ rfl))) fun st2 h2 ↦ ?_
  rcases h2 with ⟨hpc2, hsv, σ2, hres⟩ | h2
  swap
  · exact .done _ (.inr (.inr h2))
  have hc2 : CountOk (reg st2.data .r14) := by
    rw [hsv .r14 rfl, show reg st1.data .r14 = reg st.data .r14 from h.hm.regs .r14 _ rfl]
    exact hc
  have hal : ∀ ret, ((Sym.bin .and .W64 (.ptr 0 72) (.lit 15)).eval (cenv m0 [] [] st2.data ret)).toNat < 1 := fun ret ↦
    he.al16 hS1 (Env.base_eq (n := fsz + 8) rfl) 72 (by decide) (by decide)
  rcases hres with ⟨v, hv, hC2⟩ | ⟨cap, p, len, hC2, hle, hcap, hs⟩
  · -- The other path.
    have ld : ∀ {o x}, (o, x) ∈ [(328, noStr), (328 + 8, v)] → (Sym.load 0 o 8).eval
        (cenv m0 [] [] st2.data (Host.addrOf (k + 656)).toBitVec) = x := fun h ↦ hC2.fr.load (List.mem_append_left _ h)
    refine Cr.step0 (j := 656) (ex' := []) hp w643 he hS1 hC2 hpc2 (by decide +kernel) ⟨hC2.fr.rsp, trivial⟩
      ⟨hal _, trivial⟩ [(0, 0, 8), (0, 72, 96)] (by decide +kernel) rfl (fun _ h ↦ nomatch h) (by decide +kernel)
      ⟨fun st3 h3 ↦ ?_, fun st3 h3 ↦ ?_, trivial⟩
    swap
    · exact absurd (ld (o := 328) (x := noStr) (by simp)) (of_decide_eq_false (eq64.symm.trans h3.hc.1))
    refine Eventually.bind (read_call (o := 72) (l := ".Lanon.607ba1a7bd7acfc380732952602b524f.30") (n := 17) hr he hS
      (h3.cr 0 rfl) h3.pc (by decide) (by decide) (by decide +kernel) (by simp [topoImageOwn]) (h3.hm.regs .rdi _ rfl)
      (h3.hm.regs .rsi _ rfl) (congrArg BitVec.toNat (h3.hm.regs .rdx _ rfl))) fun st4 h4 ↦ ?_
    rcases h4 with ⟨hpc4, hsv4, hres⟩ | h4
    swap
    · exact .done _ (.inr (.inr h4))
    have ebx : reg st4.data .rbx = v := by
      rw [hsv4 .rbx rfl, show reg st3.data .rbx = _ from h3.hm.regs .rbx _ rfl]
      exact ld (o := 336) (by simp)
    have hc4 : CountOk (reg st4.data .r14) := by
      rw [hsv4 .r14 rfl, show reg st3.data .r14 = reg st2.data .r14 from h3.hm.regs .r14 _ rfl]
      exact hc2
    -- The first error is dropped: the walk writes nothing, so the result stays.
    have go : ∀ {σ L ex} (hC4 : Cr rt S σ0 tb R m0 8 σ L ex st4.data), missOk (kept ex) [] = true →
        (∀ m1 : MachineData, m1.dmem = st4.data.dmem → Cr rt S σ0 tb R m0 8 σ L ex m1 → Res rt S σ0 tb R m0 72 m1) →
        Eventually (step1 Host.exe) (StatusEnd rt S k σ0 tb R m0) st4 := fun {σ L ex} hC4 hms res ↦ by
      have next : ∀ {lf} {st5 : MachineState}, CrLeaf rt S σ0 tb R m0 σ L ex
          (cenv m0 [] [] st4.data (Host.addrOf (k + 0)).toBitVec) k lf st5 → lf.S.mem = [] →
          lf.S.reg .rsp = some (.ptr 0 ((8 : Nat) : Int)) → lf.stop = .at 665 → lf.S.reg .r14 = some (.reg .r14) →
          Eventually (step1 Host.exe) (StatusEnd rt S k σ0 tb R m0) st5 := fun {lf st5} h5 h0 h1 h2 h3 ↦ by
        have hq := h5.pc
        rw [h2] at hq
        refine e665_run hp he hS1 (res _ (h5.hm.dmem_eq_ro (wenv_wf he.stk hS1 (hC4.body.stack he.pre no_blk) (fun _ h ↦ nomatch h) .nil
          fun _ h ↦ nomatch h) h0) (h5.cr 8 h1)) ?_ hq
        rw [show reg st5.data .r14 = reg st4.data .r14 from h5.hm.regs .r14 _ h3]
        exact hc4
      exact Cr.step0 (j := 0) (ex' := ex) hp w656 he hS1 hC4 hpc4 (by decide +kernel) ⟨hC4.fr.rsp, trivial⟩ trivial []
        (by decide +kernel) rfl (fun _ h ↦ h) hms ⟨fun st5 h5 ↦ next h5 rfl rfl rfl rfl, fun st5 h5 ↦ next h5 rfl rfl
          rfl
          rfl, fun st5 h5 ↦ absurd (boxed h5.hc.2.1 h5.hc.1) (by
            show (reg st4.data .rbx).toNat % 4 ≠ 1
            rw [ebx]
            exact hv), trivial⟩
    obtain ⟨σ4, ⟨v', hv', hC4⟩ | ⟨cap, p, len, hC4, hle, hcap, hs⟩⟩ := hres
    · exact go hC4 (miss_of [72, 80] rfl (by decide +kernel)) fun m1 _ h ↦ ⟨σ4, .inl ⟨v', hv', h⟩⟩
    · exact go hC4 (miss_of [72, 80, 88] rfl (by decide +kernel)) fun m1 hm h ↦
        ⟨σ4, .inr ⟨cap, p, len, h, hle, hcap, by rw [hm]; exact hs⟩⟩
  · -- The first path's text is moved.
    have ld : ∀ {o x}, (o, x) ∈ [(328, cap), (328 + 8, p), (328 + 16, len)] → (Sym.load 0 o 8).eval
        (cenv m0 [] [] st2.data (Host.addrOf (k + 656)).toBitVec) = x := fun h ↦ hC2.fr.load (List.mem_append_left _ h)
    refine Cr.step0 (j := 656) (ex' := []) hp w643 he hS1 hC2 hpc2 (by decide +kernel) ⟨hC2.fr.rsp, trivial⟩
      ⟨hal _, trivial⟩ [(0, 0, 8), (0, 72, 96)] (by decide +kernel) rfl (fun _ h ↦ nomatch h) (by decide +kernel)
      ⟨fun st3 h3 ↦ ?_, fun st3 h3 ↦ ?_, trivial⟩
    · exact absurd ((ld (o := 328) (x := cap) (by simp)).symm.trans (of_decide_eq_true (eq64.symm.trans h3.hc.1))) hcap
    refine e665_run hp he hS1 ⟨σ2, .inr ⟨cap, p, len,
      (((h3.cr 8 rfl).addW (o := 88) (h3.word (by decide) (v := .load 0 344 8) (by decide +kernel)
        (ld (o := 344) (by simp)))).addW (o := 80) (h3.word (by decide) (v := .load 0 336 8) (by decide +kernel)
          (ld (o := 336) (by simp)))).addW (o := 72) (h3.word (by decide) (v := .load 0 328 8) (by decide +kernel)
            (ld (o := 328) (by simp))), hle, hcap, ?_⟩⟩ ?_ h3.pc
    · obtain ⟨cs, g1, g2⟩ := hs
      refine ⟨cs, fun i hi ↦ (h3.keeps he hC2 (a := p) (n := cap.toNat) ?_ i (by omega)).trans (g1 i hi), g2⟩
      rw [bufBlk, ite_eq_right (by omega)]
      exact List.mem_singleton_self _
    · rw [show reg st3.data .r14 = reg st2.data .r14 from h3.hm.regs .r14 _ rfl]
      exact hc2

end

/-- **The segment `status`.** -/
theorem status_seg [Host] {rt : Runtime} {S S' k : Nat} {tb : BitVec 64} (hp : NativeRustcX64.Placed code k)
    (hr : ReadStrSpec rt S' tb) (hS : fsz + S' ≤ S) :
    Seg rt S tb (fun σ0 R m0 ↦ Counted rt S k σ0 tb R m0) (fun σ0 R m0 ↦ StatusEnd rt S k σ0 tb R m0) :=
  fun _ _ _ he _ _ h ↦ status_run hp hr he hS h

#guard_axioms status_seg

end

end Status0

end ProverAsm.Runtime.Topo.PerfCores
