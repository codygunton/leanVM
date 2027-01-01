module

public import ProverAsm.Runtime.X64.Topology.Stops
public import ProverAsm.Runtime.X64.Topology.Inner.QuotaOpen
public import ProverAsm.Runtime.X64.Topology.Str.Kit
import all ProverAsm.Runtime.X64.Topology.Inner.QuotaWalks
-- `rfl` on a register's value at the entry.
import all Kraken.X64.Semantics

/-!
# `quota_v1`'s closure meets its contract

The entry: `PathBuf::push` of the name, inlined. A path that does not end in a separator gets one (`at24`); the vector
grows if the separator or the name does not fit (`reserve_call`); the name is copied after it (`at51`).
`Pre` is what is known of the path's bytes until then.
-/

namespace ProverAsm.Runtime.Topo.Inner.Quota

open NativeRustcX64 NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Runtime.Hrk ProverX64V3Clmul.Runtime
open ProverAsm.Runtime.Topo.HashSet
open NativeRustcX64.Sym hiding toNat_sub_of_le
open ProverX64V3Clmul.KeccakGkr (toNat_add_of_lt not_isNone_of_isSome)
open ProverX64V3Clmul.Runtime.CgroupQuotaV1 (code jumpTargets)

@[expose] public section

/-- **The path before the name**, `e` bytes at `P`: the old ones, `n` at `p`, or those and a separator; the last byte is
a separator. -/
def Pre (p : BitVec 64) (n : Nat) (d0 d : DataMem) (P : BitVec 64) (e : Nat) : Prop :=
  (e = 0 ∨ (e ≤ n + 1 ∧ d.get? (P + BitVec.ofNat 64 (e - 1)) = some 47)) ∧
    ∀ i < e, i < n → d.get? (P + BitVec.ofNat 64 i) = d0.get? (p + BitVec.ofNat 64 i)

/-- The registers until the name is copied: its address and length. -/
structure Nm (m0 m : MachineData) (E : BitVec 64) : Prop where
  rdx : reg m .rdx = reg m0 .rdx
  r15 : reg m .r15 = reg m0 .rcx
  r12 : reg m .r12 = E

end

public section

theorem Pre.keep {p P P' : BitVec 64} {n e : Nat} {d0 d d' : DataMem} (h : Pre p n d0 d P e)
    (hk : ∀ i < e, d'.get? (P' + BitVec.ofNat 64 i) = d.get? (P + BitVec.ofNat 64 i)) : Pre p n d0 d' P' e :=
  ⟨by
    rcases h.1 with h0 | h0
    · exact .inl h0
    · by_cases he : e = 0
      · exact .inl he
      · exact .inr ⟨h0.1, (hk _ (by omega)).trans h0.2⟩, fun i hi hn ↦ (hk i hi).trans (h.2 i hi hn)⟩

/-! ## The byte that is compared with `/` -/

theorem cmp47 : ∀ x < 256, CmpOp.apply .eq .W8 (BitVec.ofNat 64 x) (BitVec.ofNat 64 47) = decide (x = 47) := by
  decide +kernel

theorem cmp47z : ∀ x < 256, CmpOp.apply .eq .W8 (UnOp.apply (.zext .W8) .W32 (BitVec.ofNat 64 x))
    (BitVec.ofNat 64 47) = decide (x = 47) := by
  decide +kernel

section
variable [Kraken.Labels] {env : Env} {r : Nat} {a : BitVec 64} {b : UInt8} {v : Bool}

theorem load_byte (ha : env.base r = a) (hb : env.mem0.get? a = some b) :
    (Sym.load r 0 1).eval env = BitVec.ofNat 64 b.toNat := by
  rw [Sym.eval, load1, ha, show a + BitVec.ofNat 64 0 = a from BitVec.add_zero a, hb, Option.getD_some]

theorem is47 (ha : env.base r = a) (hb : env.mem0.get? a = some b)
    (h : (SBool.cmp .eq .W8 (.load r 0 1) (.lit 47)).eval env = v) : v = decide (b = 47) := by
  rw [← h]
  show CmpOp.apply .eq .W8 ((Sym.load r 0 1).eval env) (BitVec.ofNat 64 47) = _
  rw [load_byte ha hb, cmp47 _ (UInt8.toNat_lt b)]
  exact decide_eq_decide.mpr ⟨fun h ↦ UInt8.toNat_inj.mp h, fun h ↦ congrArg UInt8.toNat h⟩

omit [Kraken.Labels] in
theorem is47z {x : BitVec 64} (hx : x = UnOp.apply (.zext .W8) .W32 (BitVec.ofNat 64 b.toNat))
    (h : CmpOp.apply .eq .W8 x (BitVec.ofNat 64 47) = v) : v = decide (b = 47) := by
  rw [← h, hx, cmp47z _ (UInt8.toNat_lt b)]
  exact decide_eq_decide.mpr ⟨fun h ↦ UInt8.toNat_inj.mp h, fun h ↦ congrArg UInt8.toNat h⟩

end

section
variable [Kraken.Labels] {rt : Runtime} {S n d : Nat} {σ0 σ : RtState} {tb p : BitVec 64} {take R : List Blk}
  {m0 m : MachineData} {P C E L D N : BitVec 64} {ex : List (Nat × BitVec 64)}

/-- The name's bytes are none that the function writes. -/
theorem Ent.nm_zone (e : Ent rt S σ0 tb take R m0) {i : Nat} (hi : i < (reg m0 .rcx).toNat) :
    ¬ Zone σ0 take m0 (reg m0 .rdx + BitVec.ofNat 64 i) := by
  rintro (h | h | h)
  · exact (e.nm.2.2 i hi).1 h
  · exact not_isNone_of_isSome (e.nm.1 i hi) h
  · exact e.off i hi h

theorem Ent.nm_hdr (e : Ent rt S σ0 tb take R m0) {i : Nat} (hi : i < (reg m0 .rcx).toNat) {g : BitVec 64}
    (hg : g ∈ hd m0) : ¬ InRange g 24 (reg m0 .rdx + BitVec.ofNat 64 i) := fun h ↦ by
  have hap : Apart g 24 (reg m0 .rdx) (reg m0 .rcx).toNat := by
    simp only [hd, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl
    · exact e.ap1
    · exact e.ap2
  exact not_inRange_of_apart (e.c.hs g hg).1.1.1.2.1 e.nm.2.1 hap h (Hrk.inRange_at e.nm.2.1 hi)

/-- **The name is as it was.** -/
theorem Q.nm_get (h : Q rt S σ0 take R m0 d σ P C E L D N ex m) (e : Ent rt S σ0 tb take R m0) {i : Nat}
    (hi : i < (reg m0 .rcx).toNat) :
    m.dmem.get? (reg m0 .rdx + BitVec.ofNat 64 i) = m0.dmem.get? (reg m0 .rdx + BitVec.ofNat 64 i) := by
  refine h.st.body.get_eq (e.nm_zone hi) fun hw ↦ ?_
  rcases hw with hw | ⟨g, hg, hw⟩ | hw
  · exact (e.nm.2.2 i hi).2 (e.c.scr hw)
  · exact e.nm_hdr hi hg hw
  · exact e.io i hi hw

/-- The first bytes of the caller's out bytes. -/
theorem out_prefix {S' len len' : Nat} {a : BitVec 64} (h : OutOk σ S' m a len) (hl : len' ≤ len) :
    OutOk σ S' m a len' := by
  obtain ⟨⟨h1, h2, h3⟩, h4⟩ := h
  refine ⟨⟨fun i hi ↦ h1 i (by omega), ?_, fun i hi ↦ h3 i (by omega)⟩, fun l hl' i hi hp ↦ h4 l hl' i hi
    (Nat.lt_of_lt_of_le hp hl)⟩
  unfold NoWrap at h2 ⊢
  omega

end

section
variable [Host] {rt : Runtime} {S k n : Nat} {s : Stk} {σ0 σ : RtState} {tb p : BitVec 64}
  {take R : List Blk} {m0 m : MachineData} {P C E L D N : BitVec 64} {ex ex' : List (Nat × BitVec 64)}
  {st : MachineState}

variable (e : Ent rt S σ0 tb take R m0)
include e

/-- **The path's vector grows** to hold `j` more bytes. -/
theorem reserve_call (D' : Deps rt S tb s) (h : Q rt S σ0 take R m0 0 σ P C E L D N ex st.data) {i j : Nat}
    (hdi : reg st.data .rdi = reg m0 .rdi) (hsi : reg st.data .rsi = E) (hdx : (reg st.data .rdx).toNat = j)
    (hcx : reg st.data .rcx = 1#64) (h8 : reg st.data .r8 = 1#64) (hlt : C.toNat < E.toNat + j) (hj : j < 2 ^ 61)
    (hpc : st.pc = Kraken.label! reserveStdLabel ∧ retOf st.data = Host.addrOf (k + i)) :
    Eventually (step1 Host.exe) (fun st' ↦ (st'.pc = Host.addrOf (k + i) ∧
      ∃ σ' P' C', Q rt S σ0 take R m0 8 σ' P' C' E L D N [] st'.data ∧ E.toNat + j ≤ C'.toNat ∧
        (∀ r, calleeSaved r = true → reg st'.data r = reg st.data r) ∧ ∀ i < E.toNat,
          st'.data.dmem.get? (P' + BitVec.ofNat 64 i) = st.data.dmem.get? (P + BitVec.ofNat 64 i)) ∨
      TopoOut rt st') st := by
  have hS := D'.res.2
  have hg : reg m0 .rdi ∈ hd m0 := List.mem_cons_self
  obtain ⟨ho, hob⟩ := h.st.gOut e.c hS hg
  have hv : VecAt st.data.dmem (reg m0 .rdi) P C.toNat E.toNat :=
    vecW_at (i := 0) (P := P) (C := C) (E := E) h.st (by simp) rfl h.le
  refine Eventually.mono (stop_apply (D'.res.1 σ C.toNat P) hpc.1
    ⟨h.st.callOk e.c hS (L' := bufBlk L D.toNat) (.refl _), ?_, ?_, ?_, ?_, ?_, hcx, h8, ?_, ?_⟩) fun st2 h2 ↦ ?_
  · rw [hdi]; exact out_prefix ho.1 (by decide)
  · rw [hdi]; exact fun i hi ⟨b, hb, hp⟩ ↦ hob i (by omega) ⟨b, h.memP b hb, hp⟩
  · rw [hdi]; exact hv.1
  · rw [hdi]; exact hv.2.1
  · rw [hsi, hdx]; exact hlt
  · rw [hsi]; exact h.le
  · rw [hdx]; exact fun h ↦ absurd h (by omega)
  refine h2.imp (fun ⟨h2, h3, σ', c2, P2, ef, w1, w2, h4, h5⟩ ↦ ?_) .stop
  obtain ⟨C2, rfl⟩ := word_bv w1
  rw [hdi] at w1 w2
  rw [hsi, hdx] at h4
  have hin : ∀ q, InRange (reg st.data .rdi) 16 q → InRange (reg m0 .rdi) 24 q := fun q hq ↦ by
    rw [hdi] at hq
    exact Nat.lt_of_lt_of_le hq (by decide)
  have hG : ∀ q, InRange (reg st.data .rdi) 16 q → CallG 496 (hd m0) m0 [] [0] q := fun q hq ↦
    .inr (.inl ⟨0, List.mem_singleton_self _, (by decide : 0 < 2), hin q hq⟩)
  have h6 := h.st.call e.c hS ef h3 (L' := bufBlk L D.toNat) (.refl _) [] [0] hG [] (vecW 1 L D N) rfl rfl rfl (by simp)
    fun _ h ↦ List.mem_append_right _ h
  have w3 : WordAt st2.data.dmem (reg m0 .rdi + 16#64) 8 E.toNat := by
    refine hv.2.2.1.of_agree fun i hi ↦ ?_
    have e1 : reg m0 .rdi + 16#64 + BitVec.ofNat 64 i = reg m0 .rdi + BitVec.ofNat 64 (16 + i) := addr_add _ 16 i
    rw [e1]
    refine h.st.call_hdr e.c hS ef h.memP hg (Hrk.inRange_at ho.1.1.2.1 (by omega)) fun hq ↦ ?_
    rw [hdi, Sym.inRange_iff (out_prefix ho.1 (len' := 16) (by decide)).1.2.1] at hq
    have h7 := ho.1.1.2.1
    unfold NoWrap at h7
    rw [toNat_add_of_lt (by omega)] at hq
    omega
  have hle := h.le
  have hv2 : VecAt st2.data.dmem (reg m0 .rdi) P2 C2.toNat E.toNat := ⟨w1, w2, w3, by omega⟩
  refine ⟨h2.trans hpc.2, σ', P2, C2, ⟨h6.withW fun q hq ↦
      (List.mem_append.mp hq).elim (fun hq ↦ .inr (vecW_ws (gs := hd m0) (i := 0) hv2 (by decide : 0 < 2) rfl
        q hq)) .inl,
    (ef.post.1.1 .r14 rfl).trans h.r14, (ef.post.1.1 .rbx rfl).trans h.rbx, hv2.2.2.2, h.le2⟩, h4, ef.post.1.1,
    fun i hi ↦ ?_⟩
  have hlen : (NativeRustcX64.bytesOf st.data.dmem P C.toNat).length = C.toNat := by
    simp [NativeRustcX64.bytesOf]
  refine (h5 i (by rw [hlen]; omega)).trans ?_
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp ((h.st.bufRd h.memP).1 i (by omega))
  simp only [NativeRustcX64.bytesOf, List.getElem_map, List.getElem_range, hx, Option.getD_some]

variable (hp : NativeRustcX64.Placed code k)
include hp

/-- **The name copied** after the path. -/
theorem at51 (D' : Deps rt S tb s) (h : Q rt S σ0 take R m0 8 σ P C E L D N ex st.data)
    (hU : Pre p n m0.dmem st.data.dmem P E.toNat) (hr : Nm m0 st.data E)
    (hC : E.toNat + (reg m0 .rcx).toNat ≤ C.toNat) (hpc : st.pc = Host.addrOf (k + 51)) :
    Eventually (step1 Host.exe) (Goal rt S σ0 take m0 p n) st := by
  refine h.st.goS (n := 2) (l := "memcpy") e.c hp w51 (by unfold Slot; decide +kernel) rfl hpc 57 []
    (hw P C E L D N) [(0, 0, 8)] h.hr ⟨fun st1 hf ↦ ?_, trivial⟩
  have hlen := e.len
  have hk := h.keep e hf rfl
  have h1 := h.leaf hf (d := 0) rfl rfl rfl rfl
  have hdi : reg st1.data .rdi = P + BitVec.ofNat 64 E.toNat := by
    refine (hf.hm.regs .rdi _ rfl).trans (add64.trans ?_)
    rw [h.st.gl (g := 0) (o := 8) (x := P) (by simp)]
    show reg st.data .r12 + P = _
    rw [hr.r12, ofNat_self, BitVec.add_comm]
  refine Eventually.bind (h1.st.cpyB e.c D'.mem.1 D'.mem.2 hf.pc (a := P) (len := C.toNat) (o := E.toNat)
    (n := (reg m0 .rcx).toNat) (s := reg m0 .rdx) (h1.memP _ (mem_buf (by omega))) (by omega) hC hdi
    ((hf.hm.regs .rsi _ rfl).trans hr.rdx) (congrArg BitVec.toNat ((hf.hm.regs .rdx _ rfl).trans hr.r15))
    (fun i hi ↦ h1.st.body.kept _ (e.nm_zone hi) (e.nm.1 i hi)) e.nm.2.1 (fun i hi hb ↦ e.nm_zone hi (h1.st.body.zone _ hb)) rfl)
    fun st2 ⟨⟨h2, σ', h3⟩, h4, h5, h6⟩ ↦ ?_
  have hnw : ∀ {i}, i < C.toNat → (P + BitVec.ofNat 64 i).toNat = P.toNat + i := fun {i} hi ↦ by
    have := (h.st.bufRd h.memP).2
    unfold NoWrap at this
    exact toNat_add_of_lt (by omega)
  have hold : ∀ i < E.toNat, st2.data.dmem.get? (P + BitVec.ofNat 64 i) = st.data.dmem.get? (P + BitVec.ofNat 64 i) :=
    fun i hi ↦ by
      refine (h6 _ (h1.path' hi) fun hq ↦ ?_).trans (hk _ (h.path' hi))
      have h7 : NoWrap (P + BitVec.ofNat 64 E.toNat) (reg m0 .rcx).toNat := by
        have := (h.st.bufRd h.memP).2
        unfold NoWrap at this ⊢
        rw [hnw (by omega)]
        omega
      rw [Sym.inRange_iff h7, hnw (by omega), hnw (by omega)] at hq
      omega
  have hU2 := hU.keep hold
  refine at57 hp e D' ⟨h3, (h4 .r14 rfl).trans h1.r14, (h4 .rbx rfl).trans h1.rbx, h.le, h.le2⟩
    (j := (reg m0 .rcx).toNat) ⟨E.toNat, by omega, hU2.1, hU2.2, fun i hi hM ↦ ?_⟩ hC
    (((h4 .r12 rfl).trans (hf.hm.regs .r12 _ rfl)).trans hr.r12)
    (congrArg BitVec.toNat (((h4 .r15 rfl).trans (hf.hm.regs .r15 _ rfl)).trans hr.r15)) h2
  have hj : i - E.toNat < (reg m0 .rcx).toNat := by omega
  have hb := h5 (i - E.toNat) (by simpa [NativeRustcX64.bytesOf] using hj)
  rw [addr_add, show E.toNat + (i - E.toNat) = i by omega] at hb
  rw [hb]
  have hne := e.ne _ hj
  rw [← h1.nm_get e hj] at hne
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp (h1.st.body.kept _ (e.nm_zone hj) (e.nm.1 _ hj))
  rw [hx] at hne
  simpa only [NativeRustcX64.bytesOf, List.getElem_map, List.getElem_range, hx, Option.getD_some] using hne

/-- **The vector grows for the name.** -/
theorem at32 (D' : Deps rt S tb s) (h : Q rt S σ0 take R m0 8 σ P C E L D N ex st.data)
    (hU : Pre p n m0.dmem st.data.dmem P E.toNat) (hr : Nm m0 st.data E)
    (hC : C.toNat < E.toNat + (reg m0 .rcx).toNat) (hpc : st.pc = Host.addrOf (k + 32)) :
    Eventually (step1 Host.exe) (Goal rt S σ0 take m0 p n) st := by
  refine h.st.go0 (n := 2) e.c hp w32 hpc 40 [] (hw P C E L D N) [(0, 0, 8)] h.hr ⟨fun st1 hf ↦ ?_, trivial⟩
  have hk := h.keep e hf rfl
  refine Eventually.bind (reserve_call e D' (h.leaf hf (d := 0) rfl rfl rfl rfl)
    ((hf.hm.regs .rdi _ rfl).trans (BitVec.add_zero _)) ((hf.hm.regs .rsi _ rfl).trans hr.r12)
    (congrArg BitVec.toNat ((hf.hm.regs .rdx _ rfl).trans hr.r15)) (hf.hm.regs .rcx _ rfl) (hf.hm.regs .r8 _ rfl) hC e.lt
    hf.pc) fun st2 h2 ↦ ?_
  rcases h2 with ⟨h2, σ', P', C', h3, h4, h5, h6⟩ | h2
  rotate_left
  · exact .done _ (.inr h2)
  have hU2 := hU.keep fun i hi ↦ (h6 i hi).trans (hk _ (h.path' hi))
  refine h3.st.go0 (n := 2) e.c hp w40 h2 0 [] (hw P' C' E L D N) [] h3.hr ⟨fun st3 hf3 ↦ ?_, trivial⟩
  exact at51 e hp D' (h3.leaf hf3 rfl rfl rfl rfl) (hU2.keep fun i hi ↦ h3.keep e hf3 rfl _ (h3.path' hi))
    ⟨((hf3.hm.regs .rdx _ rfl).trans ((h5 .r12 rfl).trans (hf.hm.regs .r12 _ rfl))).trans hr.rdx,
      ((hf3.hm.regs .r15 _ rfl).trans ((h5 .r15 rfl).trans (hf.hm.regs .r15 _ rfl))).trans hr.r15,
      (hf3.hm.regs .r12 _ rfl).trans (h3.st.gl (g := 0) (o := 16) (by simp))⟩ h4 hf3.pc

/-- **Whether the name fits.** -/
theorem at28 (D' : Deps rt S tb s) (h : Q rt S σ0 take R m0 8 σ P C E L D N ex st.data)
    (hU : Pre p n m0.dmem st.data.dmem P E.toNat) (hr : Nm m0 st.data E) (hax : reg st.data .rax = C)
    (hpc : st.pc = Host.addrOf (k + 28)) : Eventually (step1 Host.exe) (Goal rt S σ0 take m0 p n) st := by
  have hle := h.le
  have hs : ((Sym.bin .sub .W64 (.reg .rax) (.reg .r12)).eval
      (wenv 496 m0 (hdr (hd m0) ++ []) [] st.data (Host.addrOf (k + 0)).toBitVec)).toNat = C.toNat - E.toNat := by
    rw [sub64]
    show (reg st.data .rax - reg st.data .r12).toNat = _
    rw [hax, hr.r12, PerfCores.nsub hle]
  have h15 : ((Sym.reg .r15).eval (wenv 496 m0 (hdr (hd m0) ++ []) [] st.data (Host.addrOf (k + 0)).toBitVec)).toNat =
      (reg m0 .rcx).toNat := congrArg BitVec.toNat hr.r15
  refine h.st.go0 (n := 2) e.c hp w28 hpc 0 [] (hw P C E L D N) [] h.hr
    ⟨fun st1 hf ↦ at51 e hp D' (h.leaf hf rfl rfl rfl rfl) (hU.keep fun i hi ↦ h.keep e hf rfl _ (h.path' hi))
        ⟨(hf.hm.regs .rdx _ rfl).trans hr.rdx, (hf.hm.regs .r15 _ rfl).trans hr.r15,
          (hf.hm.regs .r12 _ rfl).trans hr.r12⟩ ?_ hf.pc,
      fun st1 hf ↦ at32 e hp D' (h.leaf hf rfl rfl rfl rfl) (hU.keep fun i hi ↦ h.keep e hf rfl _ (h.path' hi))
        ⟨(hf.hm.regs .rdx _ rfl).trans hr.rdx, (hf.hm.regs .r15 _ rfl).trans hr.r15,
          (hf.hm.regs .r12 _ rfl).trans hr.r12⟩ ?_ hf.pc, trivial⟩
  · have := ule64 hf.hc.1
    omega
  · have := ugt64 hf.hc.1
    omega

/-- **The separator** after a path that has none at its end. -/
theorem at24 (D' : Deps rt S tb s) (h : Q rt S σ0 take R m0 8 σ P C E L D N ex st.data) (hE : E.toNat = n)
    (hU : ∀ i < E.toNat, i < n → st.data.dmem.get? (P + BitVec.ofNat 64 i) = m0.dmem.get? (p + BitVec.ofNat 64 i))
    (hr : Nm m0 st.data E) (hax : reg st.data .rax = C) (hcx : reg st.data .rcx = P) (hC : E.toNat < C.toNat)
    (hpc : st.pc = Host.addrOf (k + 24)) : Eventually (step1 Host.exe) (Goal rt S σ0 take m0 p n) st := by
  have hrd := h.st.bufRd h.memP
  have hnw : ∀ {i}, i < C.toNat → (P + BitVec.ofNat 64 i).toNat = P.toNat + i := fun {i} hi ↦ by
    have := hrd.2
    unfold NoWrap at this
    exact toNat_add_of_lt (by omega)
  have h0 : P + BitVec.ofNat 64 E.toNat + BitVec.ofNat 64 0 = P + BitVec.ofNat 64 E.toNat := BitVec.add_zero _
  have h1w : NoWrap (P + BitVec.ofNat 64 E.toNat) 1 := by
    have := hrd.2
    unfold NoWrap at this ⊢
    rw [hnw hC]
    omega
  have hrd1 : RdOk S (hd m0) m0 st.data (P + BitVec.ofNat 64 E.toNat, 1) := by
    refine e.c.rd_zone (show 0 < 1 by decide) (fun i hi ↦ ?_) h1w fun i hi ↦ ?_
    · obtain rfl : i = 0 := by simp only at hi; omega
      simp only [h0]
      exact hrd.1 _ hC
    · obtain rfl : i = 0 := by simp only at hi; omega
      simp only [h0]
      exact h.st.body.zone _ (h.path hC)
  refine h.st.go e.c hp w24 [(P + BitVec.ofNat 64 E.toNat, 1)] [] hpc 0 [] [(0, 0, C), (0, 8, P), (1, 0, D), (1, 8, L),
    (1, 16, N)] [(1, 16, 24), (3, 0, 1)] h.hr (fun x hx ↦ ?_) (List.pairwise_singleton _ _) (fun _ h ↦ nomatch h)
    trivial (fun _ h ↦ nomatch h) ⟨?_, trivial⟩ trivial ⟨fun st1 hf ↦ ?_, trivial⟩
  · rw [List.mem_singleton] at hx
    subst hx
    refine ⟨hrd1, fun q hq ↦ .inr ?_⟩
    obtain ⟨i, hi, rfl⟩ := inRange_off hq
    obtain rfl : i = 0 := by simp only at hi; omega
    simp only [h0]
    exact h.path hC
  · refine add64.trans ?_
    show reg st.data .rcx + reg st.data .r12 = P + BitVec.ofNat 64 E.toNat + 0#64
    rw [hcx, hr.r12, ofNat_self, BitVec.add_zero]
  -- The bytes.
  have w1 := word_written hf.hm (r := 3) (o := 0) (n := 1) (b := P + BitVec.ofNat 64 E.toNat) (sz := 1) rfl (by decide)
    (v := .lit 47) (by decide +kernel) (lit_lt (by decide))
  rw [h0] at w1
  have b1 : st1.data.dmem.get? (P + BitVec.ofNat 64 E.toNat) = some 47 := by
    have := w1.byte (i := 0) (by decide)
    rw [h0, Sym.eval] at this
    exact this.trans (by decide)
  have hold : ∀ i < E.toNat, st1.data.dmem.get? (P + BitVec.ofNat 64 i) = st.data.dmem.get? (P + BitVec.ofNat 64 i) :=
    fun i hi ↦ hf.same _ fun h' ↦ by
      have hz := h.st.body.zone _ (h.path' hi)
      rcases inLim (b := 0) rfl h' with h' | ⟨w, hw', h'⟩
      · omega
      · rcases List.mem_append.mp hw' with hw' | hw'
        · obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hw'
          exact (e.c.hdr_zone hg ((Sym.inRange_iff (e.c.hs g hg).1.1.1.2.1).mpr h')).2 hz
        · rw [List.mem_singleton] at hw'
          subst hw'
          simp only at h'
          rw [hnw hC, hnw (by omega)] at h'
          omega
  -- The header.
  have w2 := hf.gw 0 16 (.bin .add .W64 (.reg .r12) (.lit 1)) (by decide : 0 < 2) (by decide) (by decide +kernel)
  have r12 : reg st1.data .r12 = (Sym.bin .add .W64 (.reg .r12) (.lit 1)).eval (wenv 496 m0
      (hdr (hd m0) ++ [(P + BitVec.ofNat 64 E.toNat, 1)]) [] st.data (Host.addrOf (k + 0)).toBitVec) :=
    hf.hm.regs .r12 _ rfl
  have hM : ((Sym.bin .add .W64 (.reg .r12) (.lit 1)).eval (wenv 496 m0
      (hdr (hd m0) ++ [(P + BitVec.ofNat 64 E.toNat, 1)]) [] st.data (Host.addrOf (k + 0)).toBitVec)).toNat =
        E.toNat + 1 := by
    rw [add64]
    show (reg st.data .r12 + BitVec.ofNat 64 1).toNat = _
    have := C.isLt
    rw [hr.r12, PerfCores.ninc (by omega)]
  generalize (Sym.bin .add .W64 (.reg .r12) (.lit 1)).eval (wenv 496 m0
      (hdr (hd m0) ++ [(P + BitVec.ofNat 64 E.toNat, 1)]) [] st.data (Host.addrOf (k + 0)).toBitVec) = M at w2 r12 hM
  have h2 := (hf.state 8 rfl rfl).withW (ws' := hw P C M L D N) fun q hq ↦ by
    simp only [hw, vecW, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact .inl (by simp)
    · exact .inl (by simp)
    · exact .inr ⟨(by decide : 0 < 2), show 16 + 8 ≤ 24 by decide, w2⟩
    · exact .inl (by simp)
    · exact .inl (by simp)
    · exact .inl (by simp)
  refine at28 e hp D' ⟨h2, (hf.hm.regs .r14 _ rfl).trans (BitVec.add_zero _),
    (hf.hm.regs .rbx _ rfl).trans (BitVec.add_zero _), by omega, h.le2⟩ ⟨.inr ⟨by omega, ?_⟩, fun i hi hn ↦ ?_⟩
    ⟨(hf.hm.regs .rdx _ rfl).trans hr.rdx, (hf.hm.regs .r15 _ rfl).trans hr.r15, r12⟩
    ((hf.hm.regs .rax _ rfl).trans hax) hf.pc
  · rw [hM, Nat.add_sub_cancel]
    exact b1
  · rw [hM] at hi
    have hi' : i < E.toNat := by omega
    exact (hold i hi').trans (hU i hi' hn)

/-- **A path that is not empty**: its last byte, and room for a separator. -/
theorem at18 (D' : Deps rt S tb s) (h : Q rt S σ0 take R m0 8 σ P C E L D N ex st.data) (hE : E.toNat = n)
    (h0 : 0 < E.toNat)
    (hU : ∀ i < E.toNat, i < n → st.data.dmem.get? (P + BitVec.ofNat 64 i) = m0.dmem.get? (p + BitVec.ofNat 64 i))
    (hr : Nm m0 st.data E) (hpc : st.pc = Host.addrOf (k + 18)) :
    Eventually (step1 Host.exe) (Goal rt S σ0 take m0 p n) st := by
  have hle := h.le
  have hrd := h.st.bufRd h.memP
  have hz : P + BitVec.ofNat 64 (E.toNat - 1) + BitVec.ofNat 64 0 = P + BitVec.ofNat 64 (E.toNat - 1) :=
    BitVec.add_zero _
  obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (hrd.1 (E.toNat - 1) (by omega))
  have hrd1 : RdOk S (hd m0) m0 st.data (P + BitVec.ofNat 64 (E.toNat - 1), 1) := by
    refine e.c.rd_zone (show 0 < 1 by decide) (fun i hi ↦ ?_) ?_ fun i hi ↦ ?_
    · obtain rfl : i = 0 := by simp only at hi; omega
      simp only [hz]
      exact hrd.1 _ (by omega)
    · have := hrd.2
      unfold NoWrap at this ⊢
      rw [toNat_add_of_lt (by omega)]
      omega
    · obtain rfl : i = 0 := by simp only at hi; omega
      simp only [hz]
      exact h.st.body.zone _ (h.path (by omega))
  have hP : ∀ {ret : BitVec 64}, (Sym.load 1 8 8).eval (wenv 496 m0 (hdr (hd m0) ++ [])
      [(P + BitVec.ofNat 64 (E.toNat - 1), 1)] st.data ret) = P := h.st.gl (g := 0) (o := 8) (by simp)
  have hCv : ∀ {ret : BitVec 64}, (Sym.load 1 0 8).eval (wenv 496 m0 (hdr (hd m0) ++ [])
      [(P + BitVec.ofNat 64 (E.toNat - 1), 1)] st.data ret) = C := h.st.gl (g := 0) (o := 0) (by simp)
  have h47 : ∀ {v : Bool}, (SBool.cmp .eq .W8 (.load 3 0 1) (.lit 47)).eval (wenv 496 m0 (hdr (hd m0) ++ [])
      [(P + BitVec.ofNat 64 (E.toNat - 1), 1)] st.data (Host.addrOf (k + 327)).toBitVec) = v → v = decide (b = 47) :=
    fun h ↦ is47 (a := P + BitVec.ofNat 64 (E.toNat - 1)) (Env.base_eq (n := 1) rfl) hb h
  refine h.st.go e.c hp w18 [] [(P + BitVec.ofNat 64 (E.toNat - 1), 1)] hpc 327 [] (hw P C E L D N) [(0, 0, 8)] h.hr
    (fun _ h ↦ nomatch h) .nil (fun r hr ↦ ?_) trivial (fun _ h ↦ nomatch h) ⟨?_, trivial⟩ trivial
    ⟨fun st1 hf ↦ ?_, fun st1 hf ↦ ?_, fun st1 hf ↦ ?_, trivial⟩
  · rw [List.mem_singleton] at hr
    subst hr
    exact ⟨hrd1, fun _ h ↦ nomatch h⟩
  · refine add64.trans ?_
    rw [hP]
    show P + reg st.data .r12 = P + BitVec.ofNat 64 (E.toNat - 1) + BitVec.ofNat 64 1
    rw [hr.r12, addr_add, show E.toNat - 1 + 1 = E.toNat by omega, ofNat_self]
  · -- It ends in a separator.
    have hk := h.keep e hf rfl
    have hb47 : b = 47 := of_decide_eq_true (h47 hf.hc.1).symm
    exact at28 e hp D' (h.leaf hf rfl rfl rfl rfl) ((show Pre p n m0.dmem st.data.dmem P E.toNat from
        ⟨.inr ⟨by omega, hb.trans (congrArg some hb47)⟩, hU⟩).keep fun i hi ↦ hk _ (h.path' hi))
      ⟨(hf.hm.regs .rdx _ rfl).trans hr.rdx, (hf.hm.regs .r15 _ rfl).trans hr.r15,
        (hf.hm.regs .r12 _ rfl).trans hr.r12⟩ ((hf.hm.regs .rax _ rfl).trans hCv) hf.pc
  · -- No room for one.
    have hk := h.keep e hf rfl
    have hCE : C = E := by
      have := of_decide_eq_true (eq64.symm.trans hf.hc.1)
      rw [hCv] at this
      exact this.trans hr.r12
    refine Eventually.bind (reserve_call e D' (j := 1) (h.leaf hf (d := 0) rfl rfl rfl rfl)
      ((hf.hm.regs .rdi _ rfl).trans (BitVec.add_zero _)) ((hf.hm.regs .rsi _ rfl).trans hr.r12)
      (congrArg BitVec.toNat (hf.hm.regs .rdx _ rfl)) (hf.hm.regs .rcx _ rfl) (hf.hm.regs .r8 _ rfl)
      (by rw [hCE]; omega) (by decide) hf.pc) fun st2 h2 ↦ ?_
    rcases h2 with ⟨h2, σ', P', C', h3, h4, h5, h6⟩ | h2
    rotate_left
    · exact .done _ (.inr h2)
    refine h3.st.go0 (n := 2) e.c hp w327 h2 0 [] (hw P' C' E L D N) [] h3.hr ⟨fun st3 hf3 ↦ ?_, trivial⟩
    refine at24 e hp D' (h3.leaf hf3 rfl rfl rfl rfl) hE (fun i hi hn ↦ ?_)
      ⟨((hf3.hm.regs .rdx _ rfl).trans ((h5 .r13 rfl).trans (hf.hm.regs .r13 _ rfl))).trans hr.rdx,
        ((hf3.hm.regs .r15 _ rfl).trans ((h5 .r15 rfl).trans (hf.hm.regs .r15 _ rfl))).trans hr.r15,
        (hf3.hm.regs .r12 _ rfl).trans (h3.st.gl (g := 0) (o := 16) (by simp))⟩
      ((hf3.hm.regs .rax _ rfl).trans (h3.st.gl (g := 0) (o := 0) (by simp)))
      ((hf3.hm.regs .rcx _ rfl).trans (h3.st.gl (g := 0) (o := 8) (by simp))) h4 hf3.pc
    exact (((h3.keep e hf3 rfl _ (h3.path' hi)).trans (h6 i hi)).trans (hk _ (h.path' hi))).trans (hU i hi hn)
  · -- Room.
    have hk := h.keep e hf rfl
    have hne : C ≠ E := fun hCE ↦ by
      have := of_decide_eq_false (eq64.symm.trans hf.hc.1)
      rw [hCv] at this
      exact this (hCE.trans hr.r12.symm)
    exact at24 e hp D' (h.leaf hf rfl rfl rfl rfl) hE (fun i hi hn ↦ (hk _ (h.path' hi)).trans (hU i hi hn))
      ⟨(hf.hm.regs .rdx _ rfl).trans hr.rdx, (hf.hm.regs .r15 _ rfl).trans hr.r15,
        (hf.hm.regs .r12 _ rfl).trans hr.r12⟩ ((hf.hm.regs .rax _ rfl).trans hCv) ((hf.hm.regs .rcx _ rfl).trans hP)
      (Nat.lt_of_le_of_ne hle fun h ↦ hne (BitVec.eq_of_toNat_eq h.symm)) hf.pc

/-- **From the first byte of the name**, in AL: it is no separator. -/
theorem at16 (D' : Deps rt S tb s) (h : Q rt S σ0 take R m0 8 σ P C E L D N ex st.data) (hE : E.toNat = n)
    (h0 : 0 < E.toNat)
    (hU : ∀ i < E.toNat, i < n → st.data.dmem.get? (P + BitVec.ofNat 64 i) = m0.dmem.get? (p + BitVec.ofNat 64 i))
    (hr : Nm m0 st.data E) {b : UInt8} (hb : b ≠ 47)
    (hax : reg st.data .rax = UnOp.apply (.zext .W8) .W32 (BitVec.ofNat 64 b.toNat))
    (hpc : st.pc = Host.addrOf (k + 16)) : Eventually (step1 Host.exe) (Goal rt S σ0 take m0 p n) st :=
  h.st.go0 (n := 2) e.c hp w16 hpc 0 [] (hw P C E L D N) [] h.hr
    ⟨fun st1 hf ↦ absurd (of_decide_eq_true (is47z hax hf.hc.1).symm) hb,
      fun st1 hf ↦ at18 e hp D' (h.leaf hf rfl rfl rfl rfl) hE h0
        (fun i hi hn ↦ (h.keep e hf rfl _ (h.path' hi)).trans (hU i hi hn))
        ⟨(hf.hm.regs .rdx _ rfl).trans hr.rdx, (hf.hm.regs .r15 _ rfl).trans hr.r15,
          (hf.hm.regs .r12 _ rfl).trans hr.r12⟩ hf.pc, trivial⟩

/-- The same, for an empty path. -/
theorem at44 (D' : Deps rt S tb s) (h : Q rt S σ0 take R m0 8 σ P C 0#64 L D N ex st.data)
    (hr : Nm m0 st.data 0#64) {b : UInt8} (hb : b ≠ 47)
    (hax : reg st.data .rax = UnOp.apply (.zext .W8) .W32 (BitVec.ofNat 64 b.toNat))
    (hpc : st.pc = Host.addrOf (k + 44)) : Eventually (step1 Host.exe) (Goal rt S σ0 take m0 p n) st := by
  have hP : ∀ {d : DataMem}, Pre p n m0.dmem d P (0#64).toNat :=
    ⟨.inl rfl, fun i hi ↦ absurd hi (Nat.not_lt_zero i)⟩
  have h15 : ((Sym.reg .r15).eval (wenv 496 m0 (hdr (hd m0) ++ []) [] st.data (Host.addrOf (k + 0)).toBitVec)).toNat =
      (reg m0 .rcx).toNat := congrArg BitVec.toNat hr.r15
  have hC : ((Sym.load 1 0 8).eval (wenv 496 m0 (hdr (hd m0) ++ []) [] st.data (Host.addrOf (k + 0)).toBitVec)).toNat =
      C.toNat := congrArg BitVec.toNat (h.st.gl (g := 0) (o := 0) (by simp))
  have hz : (0#64).toNat = 0 := rfl
  refine h.st.go0 (n := 2) e.c hp w44 hpc 0 [] (hw P C 0#64 L D N) [] h.hr
    ⟨fun st1 hf ↦ at51 e hp D' (h.leaf hf rfl rfl rfl rfl) hP
        ⟨(hf.hm.regs .rdx _ rfl).trans hr.rdx, (hf.hm.regs .r15 _ rfl).trans hr.r15, hf.hm.regs .r12 _ rfl⟩ ?_ hf.pc,
      fun st1 hf ↦ at32 e hp D' (h.leaf hf rfl rfl rfl rfl) hP
        ⟨(hf.hm.regs .rdx _ rfl).trans hr.rdx, (hf.hm.regs .r15 _ rfl).trans hr.r15, hf.hm.regs .r12 _ rfl⟩ ?_ hf.pc,
      fun st1 hf ↦ absurd (of_decide_eq_true (is47z hax (not_false hf.hc.1)).symm) hb, trivial⟩
  · have := ule64 hf.hc.1
    omega
  · have := ugt64 hf.hc.1
    omega

end

/-- **`quota_v1`'s closure meets its contract.** The function takes 496 bytes of stack besides its callees'. -/
theorem quota_read_spec [Host] {rt : Runtime} {S k : Nat} {tb : BitVec 64} {s : Stk} (hp : NativeRustcX64.Placed code k)
    (D' : Deps rt S tb s) (hS : 496 ≤ S) : QuotaReadSpec rt S tb := by
  rintro σ0 p cap n q cap2 n2 m0 ⟨hio, ho1, hb1, ho2, hb2, hap, hv1, hv2, hnm, hlen, hlt, hoff, ha1, ha2, hio', hne⟩
  rw [show Kraken.label! quotaReadLabel = Host.addrOf (k + 0) from hp.label (j := 0) rfl]
  obtain ⟨C, rfl⟩ := word_bv hv1.1
  obtain ⟨E, rfl⟩ := word_bv hv1.2.2.1
  obtain ⟨D, rfl⟩ := word_bv hv2.1
  obtain ⟨N, rfl⟩ := word_bv hv2.2.2.1
  obtain ⟨R, hR⟩ := hio.1.2.1
  have hc : Ctx rt S 496 σ0 tb (bl p C q D) R (hd m0) m0 := ⟨hio.1, hR, hio.2.1, hio.2.2, fun g hg ↦ by
      simp only [hd, List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl
      · exact ⟨ho1, hb1⟩
      · exact ⟨ho2, hb2⟩, by
      refine List.pairwise_cons.mpr ⟨fun b hb ↦ ?_, List.pairwise_singleton _ _⟩
      rw [List.mem_singleton] at hb
      subst hb
      exact hap, hS, by decide, by decide⟩
  have e : Ent rt S σ0 tb (bl p C q D) R m0 := ⟨hc, hlen, hlt, hnm, hoff, ha1, ha2, hio', hne⟩
  obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (hnm.1 0 (by omega))
  have hb47 : b ≠ 47 := fun h ↦ hne 0 (by omega) (hb.trans (congrArg some h))
  rw [show reg m0 .rdx + BitVec.ofNat 64 0 = reg m0 .rdx from BitVec.add_zero _] at hb
  have hz : reg m0 .rdx + BitVec.ofNat 64 0 = reg m0 .rdx := BitVec.add_zero _
  have hrd : RdOk S (hd m0) m0 m0 (reg m0 .rdx, 1) := by
    refine hc.rd_of (show 0 < 1 by decide) (fun i hi ↦ hnm.1 i (by simp only at hi; omega)) ?_ fun i hi ↦ ?_
    · have := hnm.2.1
      unfold NoWrap at this ⊢
      simp only
      omega
    · have hi' : i < (reg m0 .rcx).toNat := by simp only at hi; omega
      exact ⟨(hnm.2.2 i hi').2, fun g hg ↦ e.nm_hdr hi' hg⟩
  have hws : ∀ x ∈ hw p C E q D N, x.1 < (hd m0).length ∧ x.2.1 + 8 ≤ 24 ∧
      WordAt m0.dmem ((hd m0).getD x.1 0 + BitVec.ofNat 64 x.2.1) 8 x.2.2.toNat := fun x hx ↦
    (List.mem_append.mp hx).elim (vecW_ws (gs := hd m0) (i := 0) hv1 (by decide : 0 < 2) rfl x)
      (vecW_ws (gs := hd m0) (i := 1) hv2 (by decide : 1 < 2) rfl x)
  -- The words that the prologue loads.
  have hld : ∀ {g o : Nat} {x : BitVec 64}, (g, o, x) ∈ hw p C E q D N → (Sym.load (g + 1) o 8).eval
      (wenv 496 m0 (hdr (hd m0) ++ []) [(reg m0 .rdx, 1)] m0 (Host.addrOf (k + 0)).toBitVec) = x := fun {g o x} hx ↦ by
    obtain ⟨h1, -, h3⟩ := hws _ hx
    refine (load_word (congrArg (· + BitVec.ofNat 64 o) (Env.base_eq (n := 24) (b := (hd m0).getD g 0) ?_)) h3).trans
      (ofNat_self x)
    show (hdr (hd m0) ++ [] ++ [(reg m0 .rdx, 1)])[g]? = _
    rw [List.append_assoc]
    exact hdr_get h1
  have hal : (Sym.un (.zext .W8) .W32 (.load 3 0 1)).eval (wenv 496 m0 (hdr (hd m0) ++ []) [(reg m0 .rdx, 1)] m0
      (Host.addrOf (k + 0)).toBitVec) = UnOp.apply (.zext .W8) .W32 (BitVec.ofNat 64 b.toNat) :=
    congrArg (UnOp.apply (.zext .W8) .W32) (load_byte (a := reg m0 .rdx) (Env.base_eq (n := 1) rfl) hb)
  have mk : ∀ {S1 : SState} {st : MachineState}, St rt S 496 σ0 (bl p C q D) R (hd m0) m0 8 σ0 (bl p C q D) []
      (hw p C E q D N) st.data → Match (wenv 496 m0 (hdr (hd m0) ++ []) [(reg m0 .rdx, 1)] m0
        (Host.addrOf (k + 0)).toBitVec) S1 st.data → S1.reg .r14 = some (.ptr 1 0) → S1.reg .rbx = some (.ptr 2 0) →
      Q rt S σ0 (bl p C q D) R m0 8 σ0 p C E q D N [] st.data := fun h1 h2 h3 h4 ↦
    ⟨h1, (h2.regs .r14 _ h3).trans (BitVec.add_zero _), (h2.regs .rbx _ h4).trans (BitVec.add_zero _), hv1.2.2.2,
      hv2.2.2.2⟩
  refine hc.start hp w0 [(reg m0 .rdx, 1)] (hw p C E q D N) [(0, 0, 496)] hws
    ⟨(BitVec.sub_add_cancel _ _).symm, (BitVec.add_zero _).symm, (BitVec.add_zero _).symm, trivial⟩ (fun r hr ↦ ?_)
    ⟨(BitVec.add_zero _).symm, trivial⟩
    ⟨fun st1 hs hm hcs hpc hk ↦ ?_, fun st1 hs hm hcs hpc hk ↦ ?_, trivial⟩
  · rw [List.mem_singleton] at hr
    subst hr
    exact hrd
  · -- The path is empty.
    have h0 : E = 0#64 := (hld (g := 0) (o := 16) (by simp)).symm.trans (zero64 hcs.1)
    subst h0
    exact at44 e hp D' (mk (hs rfl rfl (by decide +kernel)) hm rfl rfl)
      ⟨hm.regs .rdx _ rfl, hm.regs .r15 _ rfl, (hm.regs .r12 _ rfl).trans (hld (g := 0) (o := 16) (by simp))⟩ hb47
      ((hm.regs .rax _ rfl).trans hal) hpc
  · have h0 : E ≠ 0#64 := fun h ↦ ne64 hcs.1 ((hld (g := 0) (o := 16) (by simp)).trans h)
    have h1 := mk (hs rfl rfl (by decide +kernel)) hm rfl rfl
    exact at16 e hp D' h1 rfl (Nat.pos_of_ne_zero fun h ↦ h0 (BitVec.eq_of_toNat_eq h))
      (fun i hi _ ↦ hk _ (h1.st.body.zone _ (h1.path' hi)))
      ⟨hm.regs .rdx _ rfl, hm.regs .r15 _ rfl, (hm.regs .r12 _ rfl).trans (hld (g := 0) (o := 16) (by simp))⟩ hb47
      ((hm.regs .rax _ rfl).trans hal) hpc

#guard_axioms quota_read_spec

end

end ProverAsm.Runtime.Topo.Inner.Quota
