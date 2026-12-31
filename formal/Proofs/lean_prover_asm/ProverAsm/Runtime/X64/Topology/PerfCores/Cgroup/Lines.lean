module

public import ProverAsm.Runtime.X64.Topology.PerfCores.Cgroup.Names
public import ProverAsm.Runtime.X64.Topology.PerfCores.Loops.Lines
import all Kraken.X64.Semantics

/-!
# `perf_cores`: the lines of `/proc/self/cgroup` (x86-64)

Directives `144` to `240` and `378` to `391`: a line is `id:controllers:path`. `line_run`: from the start of a line to
`Next`, the fold's end or a shorter text; `fold_seg`: the fold, by the length of the text.
-/

namespace ProverAsm.Runtime.Topo.PerfCores

open NativeRustcX64 NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Runtime.Hrk ProverX64V3Clmul.Runtime
open ProverAsm.Runtime.Topo.HashSet hiding mul8 and_high
open NativeRustcX64.Sym hiding toNat_sub_of_le
open ProverX64V3Clmul.Pool.TopologyPerfCores (code jumpTargets)

namespace Cgroup

@[expose] public section

/-- What the fold calls. -/
structure Deps [Host] (rt : Runtime) (S : Nat) : Prop where
  df : DfKept
  bcmp : BcmpSpec S
  utf8 : Utf8TagSpec S
  free : FreeSpec rt S
  alloc : RustAllocSpec rt S
  memcpy : MemcpySpec rt S

end

set_option Elab.async false

sym_walk w144 := run code jumpTargets [158, 466] 144 frameS
sym_walk w146 := run code jumpTargets [158, 466] 146 frameS
sym_walk w152 := run code jumpTargets [158] 152 frameS
sym_walk w167 := run code jumpTargets [152, 183, 466] 167 frameS
sym_walk w173 := run code jumpTargets [152, 183, 466] 173 frameS
sym_walk w189 := run code jumpTargets [152, 466] 189 frameS
sym_walk w196 := run code jumpTargets [152, 207, 409, 434, 474, 1413] 196 frameS
sym_walk w215 := run code jumpTargets [152, 241, 409, 474, 1413] 215 frameS
sym_walk w233 := run code jumpTargets [152, 241, 409, 474, 1413] 233 frameS
sym_walk w378 := run code jumpTargets [152, 466, 471, 524] 378 frameS

public section

section
variable [Host] {rt : Runtime} {S S' k N : Nat} {σ0 σ : RtState} {tb : BitVec 64} {R L : List Blk} {m0 : MachineData}
  {xs ex : List (Nat × BitVec 64)} {cap p c q len : BitVec 64} {st : MachineState}

/-- A leaf at a newline. -/
theorem nl_leaf {Rs : List Blk} {ret : BitVec 64} {m : MachineData} {S1 : SState} {m1 : MachineData}
    (hm : Match (cenv m0 [] Rs m ret) S1 m1) (hk : S1.reg .rbp = some (.reg .rbp))
    (h : (SBool.cmp .eq .W8 (.reg .rbp) (.lit 10)).eval (cenv m0 [] Rs m ret) = true) : Nl m1 := by
  unfold Nl
  rw [show reg m1 .rbp = reg m .rbp from hm.regs .rbp _ hk]
  exact nl_of h

omit [Host] in
theorem capW_miss {lim : List (Nat × Nat × Nat)}
    (h : missOk ([48, 112, 120, 104, 16] ++ pu.map (·.2) ++ [fsz]) lim = true) :
    missOk (kept ([(48, c)] ++ base cap p q len)) lim = true := miss_of [48, 112, 120, 104, 16] rfl h

/-- **The line gave no cgroup**, `378`: the next one. -/
theorem e378_run (hp : NativeRustcX64.Placed code k) (he : Ent rt S σ0 tb m0) (hS : fsz ≤ S) {a kk : BitVec 64}
    (hF : Fs rt S σ0 tb R m0 N (fieldW a kk c) cap p c q len st.data) (hpc : st.pc = Host.addrOf (k + 378)) :
    Eventually (step1 Host.exe) (Next rt S k σ0 tb R m0 N) st := by
  obtain ⟨⟨σ, hC⟩, hle, hr⟩ := hF.sub (ys := [(48, c)]) (fun _ h ↦ List.mem_append_right [(248, a), (64, kk)] h)
  have l48 : (Sym.load 0 48 8).eval (cenv m0 [] [] st.data (Host.addrOf (k + 0)).toBitVec) = c :=
    hC.fr.load (List.mem_append_left _ (by simp))
  refine Cr.step0 (j := 0) (ex' := [(48, c)] ++ base cap p q len) hp w378 he hS hC hpc (by decide +kernel)
    ⟨hC.fr.rsp, trivial⟩ trivial [] (by decide +kernel) rfl (fun _ h ↦ h) (capW_miss (by decide +kernel))
    ⟨fun st1 h ↦ ?_, fun st1 h ↦ ?_, fun st1 h ↦ ?_, fun st1 h ↦ ?_, trivial⟩
  · exact e471_run hp he hS ⟨⟨σ, h.cr 8 rfl⟩, hle, hr.leaf h.hm (by decide +kernel)⟩ ((h.hm.regs .r13 _ rfl).trans l48)
      (l48 ▸ nev (not_true h.hc.1)) h.pc
  · exact .done _ (.inl (notFound h.pc (h.cr 8 rfl) two_sub))
  · exact .done _ (next152 ⟨⟨σ, h.cr 8 rfl⟩, hle, hr.leaf h.hm (by decide +kernel)⟩
      (nl_leaf h.hm rfl (not_false h.hc.2.1)) ((h.hm.regs .r8 _ rfl).trans l48)
      (by rw [show reg st1.data .r15 = reg st.data .r15 from h.hm.regs .r15 _ rfl]; exact ne64 (not_true h.hc.1)) h.pc)
  · exact e466_run hp he hS ⟨⟨σ, h.cr 8 rfl⟩, hle, hr.leaf h.hm (by decide +kernel)⟩ ((h.hm.regs .r8 _ rfl).trans l48)
      h.pc

/-- **The controllers and the path are found**, `241`. -/
theorem e241_run (hp : NativeRustcX64.Placed code k) (hd : Deps rt S') (h24 : 24 ≤ S') (he : Ent rt S σ0 tb m0) (hS : fsz + S' ≤ S)
    (hF : Fs rt S σ0 tb R m0 N [(48, c)] cap p c q len st.data) {o1 n o2 kk : Nat}
    (hsi : reg st.data .rsi = p + BitVec.ofNat 64 o1) (hdx : (reg st.data .rdx).toNat = n) (hle : o1 + n ≤ cap.toNat)
    (hcx : reg st.data .rcx = p + BitVec.ofNat 64 o2) (h13 : (reg st.data .r13).toNat = kk) (hle2 : o2 + kk ≤ cap.toNat)
    (hpc : st.pc = Host.addrOf (k + 241)) : Eventually (step1 Host.exe) (Next rt S k σ0 tb R m0 N) st :=
  Eventually.bind (names_run hp hd.df hd.bcmp hd.utf8 h24 he hS hF hsi hdx hle rfl rfl hpc) fun _ ⟨h1, h2⟩ ↦
    h1.elim (fun h1 ↦ e392_run hp hd.free hd.alloc hd.memcpy he hS h2 hcx (by rw [h13]; exact hle2) h1)
      fun h1 ↦ e378_run hp he (Nat.le_trans (Nat.le_add_right _ _) hS) h2 h1

/-- **After the first `:`**, from directive `207`: `m` bytes at `o1`. -/
theorem e207_run (hp : NativeRustcX64.Placed code k) (hd : Deps rt S') (h24 : 24 ≤ S') (he : Ent rt S σ0 tb m0) (hS : fsz + S' ≤ S)
    (hF : Fs rt S σ0 tb R m0 N [(48, c)] cap p c q len st.data) (h8 : reg st.data .r8 = c) {o1 m : Nat}
    (hsi : reg st.data .rsi = p + BitVec.ofNat 64 o1) (h13 : (reg st.data .r13).toNat = m) (hm : 0 < m)
    (hle : o1 + m ≤ cap.toNat) (hdx : reg st.data .rdx = 0#64) (hdi : reg st.data .r13 + reg st.data .rdi = 0#64)
    (hpc : st.pc = Host.addrOf (k + 207)) : Eventually (step1 Host.exe) (Next rt S k σ0 tb R m0 N) st := by
  have hS1 : fsz ≤ S := by omega
  have hlt := (reg st.data .r13).isLt
  have hrd : Rd st.data.dmem (p + BitVec.ofNat 64 o1) m := let ⟨_, hC⟩ := hF.cr; hC.bufRd buf_mem hle
  refine Eventually.bind (colon2_run hp (A := p + BitVec.ofNat 64 o1) (C0 := 0#64) (n := m) (i0 := 0) (by omega) hrd hm
    (by rw [hsi, hdx]) (by rw [hdx]; rfl) (by rw [← word_eq h13]; exact hdi) hpc) fun st1 ⟨hk, h1⟩ ↦ ?_
  have hF1 := hF.kp hk (by decide)
  obtain ⟨⟨σ, hC⟩, hle', hr⟩ := hF1
  have e8 : reg st1.data .r8 = c := (hk.regs .r8 (by decide)).trans h8
  have esi : reg st1.data .rsi = p + BitVec.ofNat 64 o1 := (hk.regs .rsi (by decide)).trans hsi
  have e13 : (reg st1.data .r13).toNat = m := (congrArg BitVec.toNat (hk.regs .r13 (by decide))).trans h13
  have hms : missOk (kept ([(48, c)] ++ base cap p q len)) [] = true := capW_miss (by decide +kernel)
  rcases h1 with ⟨hpc1, -⟩ | ⟨hpc1, j, hj, hdx1⟩
  · -- No second `:`: the same bytes twice.
    have h0 : reg st1.data .r13 ≠ 0 := fun h0 ↦ by rw [h0] at e13; exact absurd e13.symm (Nat.ne_of_gt hm)
    refine Cr.step0 (j := 0) (ex' := [(48, c)] ++ base cap p q len) hp w215 he hS1 hC hpc1 (by decide +kernel)
      ⟨hC.fr.rsp, trivial⟩ trivial [] (by decide +kernel) rfl (fun _ h ↦ h) hms
      ⟨fun st2 h ↦ ?_, fun st2 h ↦ absurd (zero64 (not_false h.hc.2.2.1)) h0,
        fun st2 h ↦ absurd (zero64 (not_false h.hc.2.2.2.1)) h0, fun st2 h ↦ absurd (zero64 (not_false h.hc.2.2.2.1))
            h0,
        fun st2 h ↦ absurd (zero64 (not_false h.hc.2.1)) h0, trivial⟩
    exact e241_run hp hd h24 he hS ⟨⟨σ, h.cr 8 rfl⟩, hle', hr.leaf h.hm (by decide +kernel)⟩
      ((h.hm.regs .rsi _ rfl).trans esi) ((congrArg BitVec.toNat (h.hm.regs .rdx _ rfl)).trans e13) hle
      ((h.hm.regs .rcx _ rfl).trans esi) ((congrArg BitVec.toNat (h.hm.regs .r13 _ rfl)).trans e13) hle h.pc
  · rw [BitVec.zero_add] at hdx1
    refine Cr.step0 (j := 0) (ex' := [(48, c)] ++ base cap p q len) hp w233 he hS1 hC hpc1 (by decide +kernel)
      ⟨hC.fr.rsp, trivial⟩ trivial [] (by decide +kernel) rfl (fun _ h ↦ h) hms
      ⟨fun st2 h ↦ ?_, fun st2 h ↦ ?_, fun st2 h ↦ ?_, fun st2 h ↦ ?_, fun st2 h ↦ ?_, trivial⟩
    all_goals
      have hF2 : Fs rt S σ0 tb R m0 N [(48, c)] cap p c q len st2.data :=
        ⟨⟨σ, h.cr 8 rfl⟩, hle', hr.leaf h.hm (by decide +kernel)⟩
      have f8 : reg st2.data .r8 = c := (h.hm.regs .r8 _ rfl).trans e8
      have fcx : reg st2.data .rcx = p + BitVec.ofNat 64 (o1 + (j + 1)) := by
        rw [show reg st2.data .rcx = _ from h.hm.regs .rcx _ rfl, add64, add64]
        show reg st1.data .rsi + reg st1.data .rdx + BitVec.ofNat 64 1 = _
        rw [esi, hdx1, addr_add, addr_add]
      have f13 : (reg st2.data .r13).toNat = m - (j + 1) := by
        rw [show reg st2.data .r13 = _ from h.hm.regs .r13 _ rfl, sub64, add64]
        show (reg st1.data .r13 - (reg st1.data .rdx + BitVec.ofNat 64 1)).toNat = _
        rw [hdx1]
        exact sub_next e13 hj
    · exact e1413_run hp he hS1 hF2 f8 (e8 ▸ nev (not_true h.hc.2.1)) h.pc
    · exact .done _ (next152 hF2 (nl_leaf h.hm rfl (not_false h.hc.2.1)) f8
        (by rw [show reg st2.data .r15 = reg st1.data .r15 from h.hm.regs .r15 _ rfl]; exact ne64 (not_true h.hc.1))
            h.pc)
    · exact e474_run hp he hS1 hF2 (e8 ▸ nev (not_true h.hc.2.2.1)) h.pc
    · have hc : c = noCg := e8.symm.trans (eqv (not_false h.hc.1))
      subst hc
      exact e409_run hp hd.free hd.alloc hd.memcpy he hS hF2 fcx f13 (by omega) h.pc
    · exact e241_run hp hd h24 he hS hF2 ((h.hm.regs .rsi _ rfl).trans esi)
        ((congrArg BitVec.toNat ((h.hm.regs .rdx _ rfl).trans hdx1)).trans (nlit (by omega))) (by omega) fcx f13
        (by omega) h.pc

/-- **A line of `n` bytes at `o`**, from directive `183`. -/
theorem e183_run (hp : NativeRustcX64.Placed code k) (hd : Deps rt S') (h24 : 24 ≤ S') (he : Ent rt S σ0 tb m0) (hS : fsz + S' ≤ S)
    (hF : Fs rt S σ0 tb R m0 N [(48, c)] cap p c q len st.data) (h8 : reg st.data .r8 = c) {o n : Nat}
    (hax : reg st.data .rax = p + BitVec.ofNat 64 o) (hcx : (reg st.data .rcx).toNat = n) (hn : 0 < n)
    (hle : o + n ≤ cap.toNat) (hdi : reg st.data .rdi = 0#64) (hpc : st.pc = Host.addrOf (k + 183)) :
    Eventually (step1 Host.exe) (Next rt S k σ0 tb R m0 N) st := by
  have hS1 : fsz ≤ S := by omega
  have hlt := (reg st.data .rcx).isLt
  have hrd : Rd st.data.dmem (p + BitVec.ofNat 64 o) n := let ⟨_, hC⟩ := hF.cr; hC.bufRd buf_mem hle
  refine Eventually.bind (colon1_run hp (A := p + BitVec.ofNat 64 o) (C0 := 0#64) (n := n) (i0 := 0) (by omega) hrd hn
    (by rw [hax, hdi]) (by rw [hdi]; rfl) (word_eq hcx) hpc) fun st1 ⟨hk, h1⟩ ↦ ?_
  have hF1 := hF.kp hk (by decide)
  obtain ⟨⟨σ, hC⟩, hle', hr⟩ := hF1
  have e8 : reg st1.data .r8 = c := (hk.regs .r8 (by decide)).trans h8
  have eax : reg st1.data .rax = p + BitVec.ofNat 64 o := (hk.regs .rax (by decide)).trans hax
  have ecx : (reg st1.data .rcx).toNat = n := (congrArg BitVec.toNat (hk.regs .rcx (by decide))).trans hcx
  have hms : missOk (kept ([(48, c)] ++ base cap p q len)) [] = true := capW_miss (by decide +kernel)
  rcases h1 with ⟨hpc1, -⟩ | ⟨hpc1, j, hj, hdi1⟩
  · -- No `:`: the next line.
    refine Cr.step0 (j := 0) (ex' := [(48, c)] ++ base cap p q len) hp w189 he hS1 hC hpc1 (by decide +kernel)
      ⟨hC.fr.rsp, trivial⟩ trivial [] (by decide +kernel) rfl (fun _ h ↦ h) hms
      ⟨fun st2 h ↦ ?_, fun st2 h ↦ ?_, fun st2 h ↦ ?_, trivial⟩
    all_goals
      have hF2 : Fs rt S σ0 tb R m0 N [(48, c)] cap p c q len st2.data :=
        ⟨⟨σ, h.cr 8 rfl⟩, hle', hr.leaf h.hm (by decide +kernel)⟩
      have f8 : reg st2.data .r8 = c := (h.hm.regs .r8 _ rfl).trans e8
    · exact e466_run hp he hS1 hF2 f8 h.pc
    · exact .done _ (next152 hF2 (nl_leaf h.hm rfl (not_false h.hc.2.1)) f8
        (by rw [show reg st2.data .r15 = reg st1.data .r15 from h.hm.regs .r15 _ rfl]; exact ne64 (not_true h.hc.1))
            h.pc)
    · exact e466_run hp he hS1 hF2 f8 h.pc
  · rw [BitVec.zero_add] at hdi1
    have v13 : ∀ {ret}, (Sym.bin .sub .W64 (.reg .rcx) (.bin .add .W64 (.reg .rdi) (.lit 1))).eval
        (cenv m0 [] [] st1.data ret) = reg st1.data .rcx - (BitVec.ofNat 64 j + BitVec.ofNat 64 1) := by
      intro ret
      rw [sub64, add64, ← hdi1]
      rfl
    refine Cr.step0 (j := 0) (ex' := [(48, c)] ++ base cap p q len) hp w196 he hS1 hC hpc1 (by decide +kernel)
      ⟨hC.fr.rsp, trivial⟩ trivial [] (by decide +kernel) rfl (fun _ h ↦ h) hms
      ⟨fun st2 h ↦ ?_, fun st2 h ↦ ?_, fun st2 h ↦ ?_, fun st2 h ↦ ?_, fun st2 h ↦ ?_, trivial⟩
    all_goals
      have hF2 : Fs rt S σ0 tb R m0 N [(48, c)] cap p c q len st2.data :=
        ⟨⟨σ, h.cr 8 rfl⟩, hle', hr.leaf h.hm (by decide +kernel)⟩
      have f8 : reg st2.data .r8 = c := (h.hm.regs .r8 _ rfl).trans e8
    · have hc : c = noCg := e8.symm.trans (eqv h.hc.1)
      subst hc
      exact e434_run hp he hS1 hF2 h.pc
    · exact e1413_run hp he hS1 hF2 f8 (e8 ▸ nev h.hc.2.1) h.pc
    · exact .done _ (next152 hF2 (nl_leaf h.hm rfl (not_false h.hc.2.1)) f8
        (by rw [show reg st2.data .r15 = reg st1.data .r15 from h.hm.regs .r15 _ rfl]; exact ne64 (not_true h.hc.1))
            h.pc)
    · exact e474_run hp he hS1 hF2 (e8 ▸ nev h.hc.2.2.1) h.pc
    · -- The rest after the first `:`.
      have f13 : (reg st2.data .r13).toNat = n - (j + 1) := by
        rw [show reg st2.data .r13 = _ from h.hm.regs .r13 _ rfl, v13]
        exact sub_next ecx hj
      have hne : j + 1 ≠ n := fun h0 ↦ nev h.hc.1 (by
        rw [add64]
        show reg st1.data .rcx = reg st1.data .rdi + BitVec.ofNat 64 1
        rw [hdi1, ← BitVec.ofNat_add, h0, word_eq ecx, BitVec.zero_add])
      refine e207_run hp hd h24 he hS hF2 f8 (o1 := o + (j + 1)) ?_ f13 (by omega) (by omega) (h.hm.regs .rdx _ rfl) ?_
          h.pc
      · rw [show reg st2.data .rsi = _ from h.hm.regs .rsi _ rfl, add64, add64]
        show reg st1.data .rax + reg st1.data .rdi + BitVec.ofNat 64 1 = _
        rw [eax, hdi1, addr_add, addr_add]
      · rw [show reg st2.data .r13 = _ from h.hm.regs .r13 _ rfl, v13,
          show reg st2.data .rdi = _ from h.hm.regs .rdi _ rfl, add64, sub64]
        show reg st1.data .rcx - (BitVec.ofNat 64 j + BitVec.ofNat 64 1) +
          (reg st1.data .rdi - reg st1.data .rcx + BitVec.ofNat 64 1) = 0#64
        rw [hdi1]
        generalize reg st1.data .rcx = x
        generalize BitVec.ofNat 64 j = y
        bv_omega

/-- **The line's end is looked for**, from directive `158`: `n` bytes are left. -/
theorem e158_run (hp : NativeRustcX64.Placed code k) (hd : Deps rt S') (h24 : 24 ≤ S') (he : Ent rt S σ0 tb m0) (hS : fsz + S' ≤ S)
    {N' n : Nat} (hF : Fs rt S σ0 tb R m0 N' [(48, c)] cap p c q len st.data) (h8 : reg st.data .r8 = c)
    (h15 : (reg st.data .r15).toNat = n) (hn : 0 < n) (hax : reg st.data .rax = reg st.data .rbx)
    (hcx : reg st.data .rcx = 0#64) (hdx : reg st.data .rdx = reg st.data .rbx + reg st.data .r15)
    (hpc : st.pc = Host.addrOf (k + 158)) : Eventually (step1 Host.exe) (Next rt S k σ0 tb R m0 n) st := by
  have hS1 : fsz ≤ S := by omega
  have hlt := (reg st.data .r15).isLt
  obtain ⟨o, hbx, hle, -⟩ := hF.rest
  rw [h15] at hle
  have hrd : Rd st.data.dmem (p + BitVec.ofNat 64 o) n := let ⟨_, hC⟩ := hF.cr; hC.bufRd buf_mem hle
  refine Eventually.bind (lineEnd_run hp (A := p + BitVec.ofNat 64 o) (C0 := 0#64) (n := n) (i0 := 0) (by omega) hrd hn
    (by rw [hax, hbx, hcx]) (by rw [hcx]; rfl) (by rw [hdx, hbx, word_eq h15, BitVec.zero_add]) hpc)
    fun st1 ⟨hk, h1⟩ ↦ ?_
  obtain ⟨⟨σ, hC0⟩, hle', -⟩ := hF
  have hC := hC0.kp hk (by decide)
  have e8 : reg st1.data .r8 = c := (hk.regs .r8 (by decide)).trans h8
  have eax : reg st1.data .rax = p + BitVec.ofNat 64 o := (hk.regs .rax (by decide)).trans (hax.trans hbx)
  have e15 : (reg st1.data .r15).toNat = n := (congrArg BitVec.toNat (hk.regs .r15 (by decide))).trans h15
  have hms : missOk (kept ([(48, c)] ++ base cap p q len)) [] = true := capW_miss (by decide +kernel)
  rcases h1 with ⟨hpc1, -, hnl⟩ | ⟨hpc1, j, hj, hcx1⟩
  · -- No newline: the last line.
    have h0 : reg st1.data .r15 ≠ 0 := fun h0 ↦ by rw [h0] at e15; exact absurd e15.symm (Nat.ne_of_gt hn)
    refine Cr.step0 (j := 0) (ex' := [(48, c)] ++ base cap p q len) hp w167 he hS1 hC hpc1 (by decide +kernel)
      ⟨hC.fr.rsp, trivial⟩ trivial [] (by decide +kernel) rfl (fun _ h ↦ h) hms
      ⟨fun st2 h ↦ ?_, fun st2 h ↦ absurd (zero64 (not_false h.hc.2.1)) h0,
        fun st2 h ↦ absurd (zero64 (not_false h.hc.2.2.1)) h0, fun st2 h ↦ absurd (zero64 (not_false h.hc.2.2.1)) h0,
        trivial⟩
    have f15 : (reg st2.data .r15).toNat = n := (congrArg BitVec.toNat (h.hm.regs .r15 _ rfl)).trans e15
    refine e183_run hp hd h24 he hS ⟨⟨σ, h.cr 8 rfl⟩, hle', o, (h.hm.regs .rbx _ rfl).trans eax, by rw [f15]; exact hle,
      fun hq ↦ absurd ?_ hnl⟩ ((h.hm.regs .r8 _ rfl).trans e8) ((h.hm.regs .rax _ rfl).trans eax)
      ((congrArg BitVec.toNat (h.hm.regs .rcx _ rfl)).trans e15) hn hle (h.hm.regs .rdi _ rfl) h.pc
    unfold Nl at hq
    rwa [show reg st2.data .rbp = reg st1.data .rbp from h.hm.regs .rbp _ rfl] at hq
  · rw [BitVec.zero_add] at hcx1
    refine Cr.step0 (j := 0) (ex' := [(48, c)] ++ base cap p q len) hp w173 he hS1 hC hpc1 (by decide +kernel)
      ⟨hC.fr.rsp, trivial⟩ trivial [] (by decide +kernel) rfl (fun _ h ↦ h) hms
      ⟨fun st2 h ↦ ?_, fun st2 h ↦ ?_, fun st2 h ↦ ?_, fun st2 h ↦ ?_, trivial⟩
    all_goals
      have f8 : reg st2.data .r8 = c := (h.hm.regs .r8 _ rfl).trans e8
      have f15 : (reg st2.data .r15).toNat = n - (j + 1) := by
        rw [show reg st2.data .r15 = _ from h.hm.regs .r15 _ rfl, sub64, add64]
        show (reg st1.data .r15 - (reg st1.data .rcx + BitVec.ofNat 64 1)).toNat = _
        rw [hcx1]
        exact sub_next e15 hj
      have hF2 : Fs rt S σ0 tb R m0 n [(48, c)] cap p c q len st2.data := by
        refine ⟨⟨σ, h.cr 8 rfl⟩, hle', o + (j + 1), ?_, by rw [f15]; omega, fun _ ↦ by rw [f15]; omega⟩
        rw [show reg st2.data .rbx = _ from h.hm.regs .rbx _ rfl, add64, add64]
        show reg st1.data .rax + reg st1.data .rcx + BitVec.ofNat 64 1 = _
        rw [eax, hcx1, addr_add, addr_add]
    · exact e466_run hp he hS1 hF2 f8 h.pc
    · refine .done _ (next152 hF2 (nl_leaf h.hm rfl (not_false h.hc.2.1)) f8 ?_ h.pc)
      rw [show reg st2.data .r15 = _ from h.hm.regs .r15 _ rfl]
      exact ne64 (not_true h.hc.1)
    · exact e466_run hp he hS1 hF2 f8 h.pc
    · have hcj : (reg st1.data .rcx).toNat = j := by rw [hcx1, nlit (by omega)]
      exact e183_run hp hd h24 he hS hF2 f8 ((h.hm.regs .rax _ rfl).trans eax)
        ((congrArg BitVec.toNat (h.hm.regs .rcx _ rfl)).trans hcj) (hcj ▸ pos_of_ne (ne64 h.hc.1)) (by omega)
        (h.hm.regs .rdi _ rfl) h.pc

/-- **A line.** -/
theorem line_run (hp : NativeRustcX64.Placed code k) (hd : Deps rt S') (h24 : 24 ≤ S') (he : Ent rt S σ0 tb m0) (hS : fsz + S' ≤ S)
    {n : Nat} (h : Line rt S k σ0 tb R m0 n st) : Eventually (step1 Host.exe) (Next rt S k σ0 tb R m0 n) st := by
  have hS1 : fsz ≤ S := by omega
  obtain ⟨h15, cap, p, c, q, len, h⟩ := h
  rcases h with ⟨hpc, hcr, ⟨⟨σ, hC⟩, hle, hr⟩⟩ | ⟨hpc, hcr, ⟨⟨σ, hC⟩, hle, hr⟩⟩ | ⟨hpc, hcr, h0, ⟨⟨σ, hC⟩, hle, hr⟩⟩
  · refine Cr.step0 (j := 0) (ex' := base cap p q len) hp w144 he hS1 hC hpc (by decide +kernel) ⟨hC.fr.rsp, trivial⟩
      trivial [(0, 48, 56)] (by decide +kernel) rfl (fun _ h ↦ h) (base_miss (by decide +kernel))
      ⟨fun st1 h ↦ ?_, fun st1 h ↦ ?_, trivial⟩
    all_goals
      have hr1 := hr.leaf h.hm (by decide +kernel)
      have e8 : reg st1.data .r8 = c := (h.hm.regs .r8 _ rfl).trans hcr
    · exact e466_run (xs := []) hp he hS1 ⟨⟨σ, h.cr 8 rfl⟩, hle, hr1⟩ e8 h.pc
    · have e15 : (reg st1.data .r15).toNat = n := (congrArg BitVec.toNat (h.hm.regs .r15 _ rfl)).trans h15
      exact e158_run hp hd h24 he hS ⟨⟨σ, (h.cr 8 rfl).addW (o := 48) (x := c) (h.word (by decide) (v := .reg .r13)
        (by decide +kernel) hcr)⟩, hle, hr1⟩ e8 e15 (h15 ▸ pos_of_ne (ne64 h.hc.1))
        ((h.hm.regs .rax _ rfl).trans (h.hm.regs .rbx _ rfl).symm) (h.hm.regs .rcx _ rfl) (by
          rw [show reg st1.data .rdx = _ from h.hm.regs .rdx _ rfl, add64, show reg st1.data .rbx = _ from
            h.hm.regs .rbx _ rfl, show reg st1.data .r15 = _ from h.hm.regs .r15 _ rfl]) h.pc
  · refine Cr.step0 (j := 0) (ex' := base cap p q len) hp w146 he hS1 hC hpc (by decide +kernel) ⟨hC.fr.rsp, trivial⟩
      trivial [(0, 48, 56)] (by decide +kernel) rfl (fun _ h ↦ h) (base_miss (by decide +kernel))
      ⟨fun st1 h ↦ ?_, fun st1 h ↦ ?_, trivial⟩
    all_goals
      have hr1 := hr.leaf h.hm (by decide +kernel)
      have e8 : reg st1.data .r8 = c := (h.hm.regs .r8 _ rfl).trans hcr
    · exact e466_run (xs := []) hp he hS1 ⟨⟨σ, h.cr 8 rfl⟩, hle, hr1⟩ e8 h.pc
    · have e15 : (reg st1.data .r15).toNat = n := (congrArg BitVec.toNat (h.hm.regs .r15 _ rfl)).trans h15
      exact e158_run hp hd h24 he hS ⟨⟨σ, (h.cr 8 rfl).addW (o := 48) (x := c) (h.word (by decide) (v := .reg .r8)
        (by decide +kernel) hcr)⟩, hle, hr1⟩ e8 e15 (h15 ▸ pos_of_ne (ne64 h.hc.1))
        ((h.hm.regs .rax _ rfl).trans (h.hm.regs .rbx _ rfl).symm) (h.hm.regs .rcx _ rfl) (by
          rw [show reg st1.data .rdx = _ from h.hm.regs .rdx _ rfl, add64, show reg st1.data .rbx = _ from
            h.hm.regs .rbx _ rfl, show reg st1.data .r15 = _ from h.hm.regs .r15 _ rfl]) h.pc
  · refine Cr.step0 (j := 0) (ex' := [(48, c)] ++ base cap p q len) hp w152 he hS1 hC hpc (by decide +kernel)
      ⟨hC.fr.rsp, trivial⟩ trivial [] (by decide +kernel) rfl (fun _ h ↦ h) (capW_miss (by decide +kernel))
      ⟨fun st1 h ↦ ?_, trivial⟩
    exact e158_run hp hd h24 he hS ⟨⟨σ, h.cr 8 rfl⟩, hle, hr.leaf h.hm (by decide +kernel)⟩
      ((h.hm.regs .r8 _ rfl).trans hcr) ((congrArg BitVec.toNat (h.hm.regs .r15 _ rfl)).trans h15) h0
      ((h.hm.regs .rax _ rfl).trans (h.hm.regs .rbx _ rfl).symm) (h.hm.regs .rcx _ rfl) (by
        rw [show reg st1.data .rdx = _ from h.hm.regs .rdx _ rfl, add64, show reg st1.data .rbx = _ from
          h.hm.regs .rbx _ rfl, show reg st1.data .r15 = _ from h.hm.regs .r15 _ rfl]) h.pc

end

/-- **The segment `fold`.** -/
theorem fold_seg [Host] {rt : Runtime} {S S' k : Nat} {tb : BitVec 64} (hp : NativeRustcX64.Placed code k) (hd : Deps rt S')
    (h24 : 24 ≤ S') (hS : fsz + S' ≤ S) :
    Seg rt S tb (fun σ0 R m0 ↦ FoldStart rt S k σ0 tb R m0) (fun σ0 R m0 ↦ FoldEnd rt S k σ0 tb R m0) := by
  rintro σ0 R m0 he - st ⟨cap, p, ⟨hpc, σ, hC⟩, hbx, hle, h13⟩
  have hS1 : fsz ≤ S := by omega
  obtain ⟨q, hq⟩ := hC.anyWord he hS1 (o := 104) (by decide)
  obtain ⟨len, hl⟩ := hC.anyWord he hS1 (o := 16) (by decide)
  have hC1 := (hC.addW hq).addW hl
  have hC2 := hC1.withFr (ex' := base cap p q len) (hC1.fr.sub fun x hx ↦ by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx ⊢
    rcases hx with h | h | h | h <;> simp [h])
  rw [← List.append_nil (bufBlk p cap.toNat)] at hC2
  have hr : Rest cap p ((reg st.data .r15).toNat + 1) st.data :=
    ⟨0, by rw [hbx, BitVec.add_zero], by rw [Nat.zero_add]; exact hle, fun _ ↦ Nat.lt_succ_self _⟩
  exact loop (fun n s ↦ Line rt S k σ0 tb R m0 n s) (fun _ _ h ↦ line_run hp hd h24 he hS h)
    ⟨rfl, cap, p, noCg, q, len, .inl ⟨hpc, h13, Fs.none (xs := []) hC2 hr⟩⟩

#guard_axioms fold_seg

end

end Cgroup

end ProverAsm.Runtime.Topo.PerfCores
