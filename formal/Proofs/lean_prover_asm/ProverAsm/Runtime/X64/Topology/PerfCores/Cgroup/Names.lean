module

public import ProverAsm.Runtime.X64.Topology.PerfCores.Cgroup.Field
public meta import ProverAsm.Runtime.X64.Topology.PerfCores.Cgroup.Calls
public import ProverAsm.Runtime.X64.Topology.PerfCores.Scan.CgComma
import all Kraken.X64.Semantics

/-!
# `perf_cores`: the controllers of a cgroup line (x86-64)

Directives `241` to `391`: the line's controllers, checked to be UTF-8, are split at the commas, and each name of three
bytes is compared with `cpu`. `names_run`: to `392` if one is `cpu`, or to `378`, the next line. The name that starts at
`x`, of the `n` bytes at `o1` in the buffer, ends at the next comma, which the scan finds (`CgComma.search`).
-/

namespace ProverAsm.Runtime.Topo.PerfCores

open NativeRustcX64 NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Runtime.Hrk ProverX64V3Clmul.Runtime
open ProverAsm.Runtime.Topo.HashSet hiding mul8 and_high
open NativeRustcX64.Sym hiding toNat_sub_of_le
open ProverX64V3Clmul.Pool.TopologyPerfCores (code jumpTargets)

namespace Cgroup

@[expose] public section

/-- The name `cpu`. -/
def cpuL : Label := ".Lanon.d74135bdccc798679365a46b1d65ca28.90"

/-- **The test's end**: `392`, the controller is named, or `378`. -/
def Named' [Host] (rt : Runtime) (S k : Nat) (σ0 : RtState) (tb : BitVec 64) (R : List Blk) (m0 : MachineData) (N : Nat)
    (xs : List (Nat × BitVec 64)) (cap p c q len : BitVec 64) (st : MachineState) : Prop :=
  (st.pc = Host.addrOf (k + 392) ∨ st.pc = Host.addrOf (k + 378)) ∧ Fs rt S σ0 tb R m0 N xs cap p c q len st.data

end

set_option Elab.async false

sym_walk w241 := run code jumpTargets [] 241 frameS
sym_walk w247 := run code jumpTargets [254, 378] 247 constS
sym_walk w254 := run code jumpTargets [263] 254 frameS
sym_walk w347 := run code jumpTargets [254, 366] 347 (slotS "bcmp")
sym_walk w355 := run code jumpTargets [254, 366, 392] 355 constS
sym_walk w364 := run code jumpTargets [378] 364 (slotS "bcmp")
sym_walk w376 := run code jumpTargets [378, 392] 376 frameS
sym_walk w386 := run code jumpTargets [378] 386 (slotS "bcmp")

public section

section
variable [Host] {rt : Runtime} {S S' k N : Nat} {σ0 σ : RtState} {tb : BitVec 64} {R L : List Blk} {m0 : MachineData}
  {xs ex : List (Nat × BitVec 64)} {cap p c q len a kk : BitVec 64} {st : MachineState}

omit [Host] in
theorem fieldW_miss {ys : List (Nat × BitVec 64)} {ks : List Nat} {lim : List (Nat × Nat × Nat)}
    (hk : ys.map (·.1) = ks)
    (h : missOk (ks ++ [248, 64, 48, 112, 120, 104, 16] ++ pu.map (·.2) ++ [fsz]) lim = true) :
    missOk (kept (ys ++ (fieldW a kk c ++ base cap p q len))) lim = true :=
  miss_of (ks ++ [248, 64, 48, 112, 120, 104, 16]) (by rw [List.map_append, hk]; rfl) h

omit [Host] in
theorem fieldW_ok {ys : List (Nat × BitVec 64)} {ks : List Nat} (hk : ys.map (·.1) = ks)
    (h : (ks ++ ([248, 64, 48, 112, 120, 104, 16] : List Nat) ++ pu.map (·.2) ++ [fsz]).all
      (fun o ↦ decide (8 ≤ o) && decide (o ≤ fsz)) = true) :
    keptOk (ys ++ (fieldW a kk c ++ base cap p q len)) = true :=
  keptOk_of (ks ++ [248, 64, 48, 112, 120, 104, 16]) (by rw [List.map_append, hk]; rfl) h

/-- **The last name's comparison**, from `bcmp`'s return, `376`. -/
theorem e376_run (hp : NativeRustcX64.Placed code k) (he : Ent rt S σ0 tb m0) (hS : fsz ≤ S)
    (hF : Fs rt S σ0 tb R m0 N (fieldW a kk c) cap p c q len st.data) (hpc : st.pc = Host.addrOf (k + 376)) :
    Eventually (step1 Host.exe) (Named' rt S k σ0 tb R m0 N (fieldW a kk c) cap p c q len) st := by
  obtain ⟨⟨σ, hC⟩, hle, hr⟩ := hF
  exact Cr.step0 (j := 0) (ex' := fieldW a kk c ++ base cap p q len) hp w376 he hS hC hpc (by decide +kernel)
    ⟨hC.fr.rsp, trivial⟩ trivial [] (by decide +kernel) rfl (fun _ h ↦ h)
    (fieldW_miss (ys := []) (ks := []) rfl (by decide +kernel))
    ⟨fun st1 h ↦ .done _ ⟨.inl h.pc, ⟨σ, h.cr 8 rfl⟩, hle, hr.leaf h.hm (by decide +kernel)⟩,
      fun st1 h ↦ .done _ ⟨.inr h.pc, ⟨σ, h.cr 8 rfl⟩, hle, hr.leaf h.hm (by decide +kernel)⟩, trivial⟩

/-- **The last name**, of `n - x` bytes: `364` or `386`, by where the scan left its registers. -/
theorem last_run (hp : NativeRustcX64.Placed code k) (hdf : DfKept) (hbc : BcmpSpec S') (he : Ent rt S σ0 tb m0) (hS : fsz + S' ≤ S)
    (hF : Fs rt S σ0 tb R m0 N (fieldW a kk c) cap p c q len st.data) {o1 n x : Nat} (hle : o1 + n ≤ cap.toNat)
    (h13 : (reg st.data .r13).toNat = n) (hx : x ≤ n)
    (hf : CgComma.Fin k (p + BitVec.ofNat 64 o1) (BitVec.ofNat 64 x) st) :
    Eventually (step1 Host.exe) (Named' rt S k σ0 tb R m0 N (fieldW a kk c) cap p c q len) st := by
  have hS1 : fsz ≤ S := by omega
  obtain ⟨⟨σ, hC⟩, hle', hr⟩ := hF
  have hlt := (reg st.data .r13).isLt
  have hx' : (BitVec.ofNat 64 x).toNat = x := nlit (by omega)
  -- The call, from either walk.
  have call : ∀ {ret} {lf} {st1 : MachineState}, CrLeaf rt S σ0 tb R m0 σ (bufBlk p cap.toNat ++ cgB c q)
      (fieldW a kk c ++ base cap p q len) (cenv m0 [] [(gotAddr "bcmp", 8)] st.data ret) k lf st1 →
      lf.S.reg .rsp = some (.ptr 0 ((0 : Nat) : Int)) → st1.pc = Kraken.label! "bcmp" ∧ retOf st1.data =
        Host.addrOf (k + 376) → keepsAll [.rbx, .rbp, .r15] lf.S = true →
      reg st1.data .rdi = p + BitVec.ofNat 64 (o1 + x) → reg st1.data .rsi = (Kraken.label! cpuL).toBitVec →
      (reg st1.data .rdx).toNat = 3 → n - x = 3 →
      Eventually (step1 Host.exe) (Named' rt S k σ0 tb R m0 N (fieldW a kk c) cap p c q len) st1 :=
    fun {ret lf st1} h h1 h2 h3 h4 h5 h6 h7 ↦ by
      have hC1 := h.cr 0 h1
      refine Eventually.bind (hC1.bcmpAny he hdf hbc hS h2 (by rw [h4, h6]; exact hC1.bufRd buf_mem (by omega)) (by
        rw [h5, h6]; exact he.own_rd hC1.body.kept (by simp [topoImageOwn, cpuL]))
        (fieldW_ok (ys := []) (ks := []) rfl (by decide +kernel))) fun st2 ⟨⟨g1, σ', hC2⟩, g2⟩ ↦ ?_
      exact e376_run hp he hS1 ⟨⟨σ', hC2⟩, hle', (hr.leaf h.hm h3).sav g2⟩ g1
  have hms : missOk (kept (fieldW a kk c ++ base cap p q len)) [(0, 0, 8)] = true :=
    fieldW_miss (ys := []) (ks := []) rfl (by decide +kernel)
  rcases hf with ⟨hpc, h9, hdi⟩ | ⟨hpc, hdi, h14⟩
  · refine Cr.stepSlot (j := 376) (ex' := fieldW a kk c ++ base cap p q len) hp w364 (by simp [runtimeSyms]) he hS1 hC
      hpc
      (by decide +kernel) [(0, 0, 8)] (by decide +kernel) rfl (fun _ h ↦ h) hms
        ⟨fun st1 h ↦ ?_, fun st1 h ↦ ?_, trivial⟩
    · exact .done _ ⟨.inr h.pc, ⟨σ, h.cr 8 rfl⟩, hle', hr.leaf h.hm (by decide +kernel)⟩
    · refine call h rfl h.pc (by decide +kernel) ?_ (h.hm.regs .rsi _ rfl)
        (congrArg BitVec.toNat (h.hm.regs .rdx _ rfl)) ?_
      · rw [show reg st1.data .rdi = _ from h.hm.regs .rdi _ rfl, add64]
        show reg st.data .rdi + reg st.data .r9 = _
        rw [hdi, h9, BitVec.add_comm, addr_add]
      · have h1 := congrArg BitVec.toNat (sub64.symm.trans (eqv (not_false h.hc.1)))
        rw [show (Sym.reg .r13).eval (cenv m0 [] [(gotAddr "bcmp", 8)] st.data (Host.addrOf (k + 376)).toBitVec) =
          reg st.data .r13 from rfl, show (Sym.reg .rdi).eval (cenv m0 [] [(gotAddr "bcmp", 8)] st.data
            (Host.addrOf (k + 376)).toBitVec) = reg st.data .rdi from rfl, hdi, nsub (by rw [hx', h13]; exact hx), hx',
          h13] at h1
        exact h1
  · refine Cr.stepSlot (j := 376) (ex' := fieldW a kk c ++ base cap p q len) hp w386 (by simp [runtimeSyms]) he hS1 hC
      hpc
      (by decide +kernel) [(0, 0, 8)] (by decide +kernel) rfl (fun _ h ↦ h) hms
        ⟨fun st1 h ↦ ?_, fun st1 h ↦ ?_, trivial⟩
    · refine call h rfl h.pc (by decide +kernel) ?_ (h.hm.regs .rsi _ rfl)
        (congrArg BitVec.toNat (h.hm.regs .rdx _ rfl)) ?_
      · rw [show reg st1.data .rdi = _ from h.hm.regs .rdi _ rfl, add64]
        show reg st.data .r14 + reg st.data .rdi = _
        rw [hdi, h14, BitVec.add_comm, addr_add]
      · have h1 := congrArg BitVec.toNat (sub64.symm.trans (eqv h.hc.1))
        rw [show (Sym.reg .r13).eval (cenv m0 [] [(gotAddr "bcmp", 8)] st.data (Host.addrOf (k + 376)).toBitVec) =
          reg st.data .r13 from rfl, show (Sym.reg .r14).eval (cenv m0 [] [(gotAddr "bcmp", 8)] st.data
            (Host.addrOf (k + 376)).toBitVec) = reg st.data .r14 from rfl, h14, nsub (by rw [hx', h13]; exact hx), hx',
          h13] at h1
        exact h1
    · exact .done _ ⟨.inr h.pc, ⟨σ, h.cr 8 rfl⟩, hle', hr.leaf h.hm (by decide +kernel)⟩

/-- **The names**, from directive `254`: the next one starts at R14. -/
theorem e254_run (hp : NativeRustcX64.Placed code k) (hdf : DfKept) (hbc : BcmpSpec S') (he : Ent rt S σ0 tb m0) (hS : fsz + S' ≤ S)
    (hF : Fs rt S σ0 tb R m0 N (fieldW a kk c) cap p c q len st.data) {o1 n : Nat} (hle : o1 + n ≤ cap.toNat)
    (h9 : reg st.data .r9 = p + BitVec.ofNat 64 o1) (h13 : (reg st.data .r13).toNat = n)
    (h14 : (reg st.data .r14).toNat ≤ n) (hpc : st.pc = Host.addrOf (k + 254)) :
    Eventually (step1 Host.exe) (Named' rt S k σ0 tb R m0 N (fieldW a kk c) cap p c q len) st := by
  have hS1 : fsz ≤ S := by omega
  refine loop (fun μ s ↦ Fs rt S σ0 tb R m0 N (fieldW a kk c) cap p c q len s.data ∧
      reg s.data .r9 = p + BitVec.ofNat 64 o1 ∧ (reg s.data .r13).toNat = n ∧ (reg s.data .r14).toNat ≤ n ∧
      μ = n - (reg s.data .r14).toNat ∧ s.pc = Host.addrOf (k + 254)) ?_ ⟨hF, h9, h13, h14, rfl, hpc⟩
  clear hF h9 h13 h14 hpc
  rintro μ s ⟨hF, h9, h13, h14, rfl, hpc⟩
  have hms : ∀ {lim}, missOk ([] ++ [248, 64, 48, 112, 120, 104, 16] ++ pu.map (·.2) ++ [fsz]) lim = true →
      missOk (kept (fieldW a kk c ++ base cap p q len)) lim = true := fun h ↦ fieldW_miss (ys := []) (ks := []) rfl h
  obtain ⟨⟨σ, hC⟩, hle', hr⟩ := hF
  refine Cr.step0 (j := 0) (ex' := fieldW a kk c ++ base cap p q len) hp w254 he hS1 hC hpc (by decide +kernel)
    ⟨hC.fr.rsp, trivial⟩ trivial [] (by decide +kernel) rfl (fun _ h ↦ h) (hms (by decide +kernel))
    ⟨fun s1 h ↦ ?_, trivial⟩
  have hF1 : Fs rt S σ0 tb R m0 N (fieldW a kk c) cap p c q len s1.data :=
    ⟨⟨σ, h.cr 8 rfl⟩, hle', hr.leaf h.hm (by decide +kernel)⟩
  have e13 : (reg s1.data .r13).toNat = n := (congrArg BitVec.toNat (h.hm.regs .r13 _ rfl)).trans h13
  have edi : reg s1.data .rdi = reg s.data .r14 := h.hm.regs .rdi _ rfl
  have hctx : CgComma.Ctx (p + BitVec.ofNat 64 o1) n s1.data := ⟨(h.cr 8 rfl).bufRd buf_mem hle, e13,
    he.own_rd (h.cr 8 rfl).body.kept (by simp [topoImageOwn, CgComma.cst])⟩
  have hx : reg s.data .r14 = BitVec.ofNat 64 (reg s.data .r14).toNat := by
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hnlt := (reg s1.data .r13).isLt
  refine Eventually.bind (CgComma.search hp hctx (p0 := (reg s.data .r14).toNat) (o := reg s.data .r14)
      ⟨(h.hm.regs .r9 _ rfl).trans h9, edi⟩
    (congrArg BitVec.toNat (h.hm.regs .rax _ rfl)) h14 h.pc) fun s2 ⟨hk, h2⟩ ↦ ?_
  have hF2 := hF1.kp hk (by decide)
  have e132 : (reg s2.data .r13).toNat = n := (congrArg BitVec.toNat (hk.regs .r13 (by decide))).trans e13
  rcases h2 with ⟨hpc2, ⟨h92, hdi2⟩, y, hy1, hy2, h8, h142⟩ | hf
  swap
  · exact (last_run hp hdf hbc he hS hF2 hle e132 h14 (hx ▸ hf)).mono fun _ h ↦ .inl h
  -- A comma at `y`.
  obtain ⟨⟨σ2, hC2⟩, -, hr2⟩ := hF2
  have next : ∀ {s3 : MachineState}, Fs rt S σ0 tb R m0 N (fieldW a kk c) cap p c q len s3.data →
      reg s3.data .r9 = p + BitVec.ofNat 64 o1 → (reg s3.data .r13).toNat = n → (reg s3.data .r14).toNat = y + 1 →
      s3.pc = Host.addrOf (k + 254) → Eventually (step1 Host.exe) (fun s' ↦
        Named' rt S k σ0 tb R m0 N (fieldW a kk c) cap p c q len s' ∨ ∃ n' < n - (reg s.data .r14).toNat,
          Fs rt S σ0 tb R m0 N (fieldW a kk c) cap p c q len s'.data ∧ reg s'.data .r9 = p + BitVec.ofNat 64 o1 ∧
          (reg s'.data .r13).toNat = n ∧ (reg s'.data .r14).toNat ≤ n ∧ n' = n - (reg s'.data .r14).toNat ∧
          s'.pc = Host.addrOf (k + 254)) s3 := fun g1 g2 g3 g4 g5 ↦
    .done _ (.inr ⟨n - (y + 1), by omega, g1, g2, g3, by omega, by rw [g4], g5⟩)
  refine Cr.stepSlot (j := 355) (ex' := fieldW a kk c ++ base cap p q len) hp w347 (by simp [runtimeSyms]) he hS1 hC2
      hpc2
    (by decide +kernel) [(0, 0, 8), (0, 200, 208)] (by decide +kernel) rfl (fun _ h ↦ h) (hms (by decide +kernel))
    ⟨fun s3 h3 ↦ ?_, fun s3 h3 ↦ ?_, fun s3 h3 ↦ ?_, trivial⟩
  · exact next ⟨⟨σ2, h3.cr 8 rfl⟩, hle', hr2.leaf h3.hm (by decide +kernel)⟩ ((h3.hm.regs .r9 _ rfl).trans h92)
      ((congrArg BitVec.toNat (h3.hm.regs .r13 _ rfl)).trans e132)
      ((congrArg BitVec.toNat (h3.hm.regs .r14 _ rfl)).trans h142) h3.pc
  · have h4 : (reg s2.data .r13).toNat < (reg s2.data .r14).toNat := ugt64 h3.hc.1
    omega
  · have hC3 := h3.cr 0 rfl
    have edi3 : reg s3.data .rdi = p + BitVec.ofNat 64 (o1 + (reg s.data .r14).toNat) := by
      rw [show reg s3.data .rdi = _ from h3.hm.regs .rdi _ rfl, add64]
      show reg s2.data .r9 + reg s2.data .rdi = _
      rw [h92, hdi2]
      conv => lhs; rw [hx]
      rw [addr_add]
    have hy : y = (reg s.data .r14).toNat + 3 := by
      have h1 := congrArg BitVec.toNat (sub64.symm.trans (eqv (not_false h3.hc.1)))
      have h4 : (reg s2.data .r8 - reg s2.data .rdi).toNat = 3 := h1
      rw [hdi2, nsub (by omega), h8] at h4
      omega
    have edx : (reg s3.data .rdx).toNat = 3 := congrArg BitVec.toNat (h3.hm.regs .rdx _ rfl)
    have esi : reg s3.data .rsi = (Kraken.label! cpuL).toBitVec := h3.hm.regs .rsi _ rfl
    have hC4 := hC3.addW (o := 200) (x := p + BitVec.ofNat 64 o1) (h3.word (by decide) (v := .reg .r9)
        (by decide +kernel)
      h92)
    refine Eventually.bind (hC4.bcmpAny he hdf hbc hS h3.pc (by rw [edi3, edx]; exact hC3.bufRd buf_mem (by omega)) (by
      rw [esi, edx]; exact he.own_rd hC3.body.kept (by simp [topoImageOwn, cpuL]))
      (fieldW_ok (ys := [(200, p + BitVec.ofNat 64 o1)]) (ks := [200]) rfl (by decide +kernel)))
      fun s5 ⟨⟨g1, σ5, hC5⟩, g2⟩ ↦ ?_
    have hr5 := (hr2.leaf h3.hm (by decide +kernel)).sav g2
    refine Cr.stepC (ex' := fieldW a kk c ++ base cap p q len) hp w355 he hS1 hC5 g1 (by decide +kernel)
      (by decide +kernel) (fun _ h ↦ List.mem_cons_of_mem _ h) (hms (by decide +kernel))
      ⟨fun s6 h6 ↦ ?_, fun s6 h6 ↦ ?_, fun s6 h6 ↦ ?_, trivial⟩
    · exact .done _ (.inl ⟨.inl h6.pc, ⟨σ5, h6.cr 8 rfl⟩, hle', hr5.leaf h6.hm (by decide +kernel)⟩)
    all_goals
      have f13 : (reg s5.data .r13).toNat = n :=
        (congrArg BitVec.toNat ((g2 .r13 rfl).trans (h3.hm.regs .r13 _ rfl))).trans e132
      have f14 : (reg s5.data .r14).toNat = y + 1 :=
        (congrArg BitVec.toNat ((g2 .r14 rfl).trans (h3.hm.regs .r14 _ rfl))).trans h142
    · exact next ⟨⟨σ5, h6.cr 8 rfl⟩, hle', hr5.leaf h6.hm (by decide +kernel)⟩
        ((h6.hm.regs .r9 _ rfl).trans (hC5.fr.load (List.mem_append_left _ List.mem_cons_self)))
        ((congrArg BitVec.toNat (h6.hm.regs .r13 _ rfl)).trans f13)
        ((congrArg BitVec.toNat (h6.hm.regs .r14 _ rfl)).trans f14) h6.pc
    · have h4 : (reg s5.data .r13).toNat < (reg s5.data .r14).toNat := ugt64 h6.hc.1
      omega

/-- **The controllers**, from directive `241`: `n` bytes at `o1` in the buffer; the path's `kk` bytes at `a`. -/
theorem names_run (hp : NativeRustcX64.Placed code k) (hdf : DfKept) (hbc : BcmpSpec S') (hu : Utf8TagSpec S') (h24 : 24 ≤ S')
    (he : Ent rt S σ0 tb m0) (hS : fsz + S' ≤ S) (hF : Fs rt S σ0 tb R m0 N [(48, c)] cap p c q len st.data)
    {o1 n : Nat} (hsi : reg st.data .rsi = p + BitVec.ofNat 64 o1) (hdx : (reg st.data .rdx).toNat = n)
    (hle : o1 + n ≤ cap.toNat) (hcx : reg st.data .rcx = a) (h13 : reg st.data .r13 = kk)
    (hpc : st.pc = Host.addrOf (k + 241)) :
    Eventually (step1 Host.exe) (Named' rt S k σ0 tb R m0 N (fieldW a kk c) cap p c q len) st := by
  have hS1 : fsz ≤ S := by omega
  obtain ⟨⟨σ, hC⟩, hle', hr⟩ := hF
  have hms : ∀ {lim}, missOk ([] ++ [248, 64, 48, 112, 120, 104, 16] ++ pu.map (·.2) ++ [fsz]) lim = true →
      missOk (kept (fieldW a kk c ++ base cap p q len)) lim = true := fun h ↦ fieldW_miss (ys := []) (ks := []) rfl h
  refine Cr.step0 (j := 247) (ex' := (48, c) :: base cap p q len) hp w241 he hS1 hC hpc (by decide +kernel)
    ⟨hC.fr.rsp, trivial⟩ trivial [(0, 0, 8), (0, 56, 57), (0, 64, 72), (0, 248, 256)] (by decide +kernel) rfl
    (fun _ h ↦ h) (miss_of [48, 112, 120, 104, 16] rfl (by decide +kernel)) ⟨fun st1 h ↦ ?_, trivial⟩
  have hC1 := ((h.cr 0 rfl).addW (o := 64) (x := kk) (h.word (by decide) (v := .reg .r13) (by decide +kernel) h13)).addW
    (o := 248) (x := a) (h.word (by decide) (v := .reg .rcx) (by decide +kernel) hcx)
  refine Eventually.bind (hC1.utf8 (ex' := fieldW a kk c ++ base cap p q len) he hu h24 hS h.pc buf_mem hle
    (h.hm.regs .rdi _ rfl) ((h.hm.regs .rsi _ rfl).trans hsi) ((congrArg BitVec.toNat (h.hm.regs .rdx _ rfl)).trans hdx)
    (fun _ h ↦ h) (fieldW_ok (ys := []) (ks := []) rfl (by decide +kernel)) (hms (by decide +kernel)))
    fun st2 ⟨⟨g1, σ2, hC2⟩, g2, w, hw, hres⟩ ↦ ?_
  have hr2 := (hr.leaf h.hm (by decide +kernel)).sav g2
  refine Cr.stepC (ex' := fieldW a kk c ++ base cap p q len) hp w247 he hS1 hC2 g1 (by decide +kernel)
      (by decide +kernel)
    (fun _ h ↦ h) (hms (by decide +kernel)) ⟨fun st3 h3 ↦ ?_, fun st3 h3 ↦ ?_, trivial⟩
  · exact .done _ ⟨.inr h3.pc, ⟨σ2, h3.cr 8 rfl⟩, hle', hr2.leaf h3.hm (by decide +kernel)⟩
  · have hb0 : (cenv m0 [] constR st2.data (Host.addrOf (k + 0)).toBitVec).base 0 = HashSet.fr fsz m0 :=
      Env.base_eq (n := fsz + 8) rfl
    rcases hres with rfl | ⟨h8, h16⟩
    · -- The tag `1` is not the byte `0`.
      have h1 : WordAt st2.data.dmem (HashSet.fr fsz m0 + BitVec.ofNat 64 328) 1 (1#64).toNat :=
        wordAt_of_bytes (by decide) fun i hi ↦ by
          have h2 := WordAt.bytes (x := 1#64) hw i (by omega)
          rwa [← addr_add] at h2
      have hl : (cenv m0 [] constR st2.data (Host.addrOf (k + 0)).toBitVec).load 0 328 1 = BitVec.ofNat 64 1 :=
        load_word (congrArg (· + BitVec.ofNat 64 328) hb0) h1
      have h4 := not_false h3.hc.1
      simp only [SBool.eval, Sym.eval, hl] at h4
      exact absurd h4 (by decide)
    · have e9 : reg st3.data .r9 = p + BitVec.ofNat 64 o1 := (h3.hm.regs .r9 _ rfl).trans
        ((load_word (congrArg (· + BitVec.ofNat 64 336) hb0) h8).trans (BitVec.eq_of_toNat_eq (nlit (BitVec.isLt _))))
      have hn : n < 2 ^ 64 := hdx ▸ (reg st.data .rdx).isLt
      have e13 : (reg st3.data .r13).toNat = n := (congrArg BitVec.toNat ((h3.hm.regs .r13 _ rfl).trans
        (load_word (congrArg (· + BitVec.ofNat 64 344) hb0) h16))).trans (nlit hn)
      refine e254_run hp hdf hbc he hS ⟨⟨σ2, h3.cr 8 rfl⟩, hle', hr2.leaf h3.hm (by decide +kernel)⟩ hle e9 e13 ?_ h3.pc
      rw [show reg st3.data .r14 = _ from h3.hm.regs .r14 _ rfl]
      exact Nat.zero_le _

end

end

end Cgroup

end ProverAsm.Runtime.Topo.PerfCores
