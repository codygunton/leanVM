module

public import ProverAsm.Runtime.X64.Topology.Stops
public import ProverAsm.Heavy
public meta import ProverAsm.Heavy
public import ProverAsm.Runtime.X64.Topology.Inner.Call
public import ProverAsm.Runtime.X64.Topology.Read.IoBridge
public import ProverAsm.Runtime.X64.Topology.Read.ReadSpecs
public import ProverAsm.Runtime.X64.Topology.Read.ReadStrWalks
public import ProverAsm.Runtime.X64.Topology.Read.Reserve
public import ProverAsm.Runtime.X64.Topology.Stat.Contract
import all Kraken.X64.Semantics
-- `RdOk`.
import all ProverAsm.Runtime.X64.Topology.Inner.Kit
-- The walks' states, whose registers and writes the proofs read.
import all ProverAsm.Runtime.X64.Topology.Read.ReadStrWalks

/-!
# `<&std::fs::File as Read>::read_to_string` meets its contract

It asks for the size of the rest of the file, makes room for it, reads to the end into the `String`'s buffer, and keeps
the bytes only if they are UTF-8. The `String` is empty at the entry, so a failure leaves it empty.

`from77` is the return, `from48` what follows the first growth: `default_read_to_end`, then `from_utf8`.
-/

namespace ProverAsm.Runtime.Topo.ReadStr

open NativeRustcX64 NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Runtime.Hrk ProverX64V3Clmul.Runtime
open NativeRustcX64.Sym hiding toNat_sub_of_le
open ProverAsm.Runtime.Topo.HashSet
open ProverAsm.Runtime.Topo.Inner
open ProverAsm.Runtime.Topo.Read (ioArgs ToEndSpec lit_nat bit_test)
open ProverX64V3Clmul.KeccakGkr (toNat_sub_of_le toNat_add_of_lt scratchRet_iff scratch_iff stackOk_mapped)
open ProverX64V3Clmul.Runtime.FileReadToString (code jumpTargets)

@[expose] public section

/-- **The entry**: the header at `v`, the descriptor at `fd`. -/
structure Ent [Kraken.Labels] (rt : Runtime) (S : Nat) (σ0 : RtState) (tb : BitVec 64) (p : BitVec 64) (cap : Nat)
    (R : List Blk) (v fd : BitVec 64) (m0 : MachineData) : Prop where
  ctx : Ctx rt S 96 σ0 tb (bufBlk p cap) R [v] m0
  fdc : CallerBytes σ0 S m0 fd 4
  fda : Apart v 24 fd 4
  fdo : OffB (bufBlk p cap) fd 4
  fdn : OffNamed tb fd 4

/-- The header's words. -/
abbrev hw (p : BitVec 64) (cap len : Nat) : List (Nat × Nat × BitVec 64) :=
  [(0, 0, BitVec.ofNat 64 cap), (0, 8, p), (0, 16, BitVec.ofNat 64 len)]

/-- The size hint, if there is one. -/
def hintS : Sym := .ite (.not (.cmp .eq .W8 (.bin .and .W8 (.reg .rax) (.lit 1)) (.lit 0))) (.reg .rdx) (.lit 0)

/-- The length with it. -/
def needS : Sym := .bin .add .W64 (.load 1 16 8) hintS

/-- The new capacity: twice the old one, or the bytes needed if they are more. -/
def growS : Sym := .ite (.and (.not (.cmp .ult .W64 needS (.bin .add .W64 (.load 1 0 8) (.load 1 0 8))))
  (.not (.cmp .eq .W64 needS (.bin .add .W64 (.load 1 0 8) (.load 1 0 8))))) needS
    (.bin .add .W64 (.load 1 0 8) (.load 1 0 8))

/-- At least 8 bytes. -/
def sizeS : Sym := .ite (.not (.cmp .ult .W64 growS (.lit 9))) growS (.lit 8)

/-- What the function's run reaches: the contract's return, or a stop. -/
def Goal [Host] (rt : Runtime) (S : Nat) (σ0 : RtState) (p : BitVec 64) (cap : Nat) (v : BitVec 64) (m0 : MachineData)
    (st : MachineState) : Prop :=
  (st.pc = retOf m0 ∧ rspOf st.data = rspOf m0 + 8#64 ∧ ∃ σ' p' cap' len',
    Eff rt S σ0 σ' (fun q ↦ InRange v 24 q ∨ IoG q) (bufBlk p cap) (bufBlk p' cap') m0 st.data ∧
      VecAt st.data.dmem v p' cap' len' ∧ StrAt st.data.dmem p' len' ∧
      (reg st.data .rax ≠ 0#64 → IoErrOk (reg st.data .rdx))) ∨ TopoStop st

end

public section

section
variable [Host] {rt : Runtime} {S Sb Sg Se Su k : Nat} {σ0 σ : RtState} {tb p p1 v fd : BitVec 64}
  {cap cap1 len1 : Nat} {R L : List Blk} {m0 m : MachineData} {st : MachineState}
  {ex : List (Nat × BitVec 64)} {ws : List (Nat × Nat × BitVec 64)} {d : Nat}

/-- The descriptor, as a walk's range. -/
theorem Ent.rd (he : Ent rt S σ0 tb p cap R v fd m0) (hk : KeptOff (Zone σ0 (bufBlk p cap) m0) m0.dmem m.dmem) : RdOk S [v] m0 m (fd, 4) :=
  ⟨HashSet.caller_kept hk he.fdc he.fdo (Nat.succ_pos 3), fun g hg ↦ by rw [List.mem_singleton] at hg; subst hg; exact he.fda⟩

/-- **A walk of the function.** -/
theorem walk (hp : NativeRustcX64.Placed code k) (he : Ent rt S σ0 tb p cap R v fd m0)
    (h : St rt S 96 σ0 (bufBlk p cap) R [v] m0 8 σ L ex ws st.data) {i : Nat} (j : Nat) {regs : List (Reg64 × Sym)}
    {lv : List Leaf} (hw : run code jumpTargets cuts i (cut regs) = some lv) (hpc : st.pc = Host.addrOf (k + i))
    (ex' : List (Nat × BitVec 64)) (ws' : List (Nat × Nat × BitVec 64)) (lim : List (Nat × Nat × Nat))
    (hr : AllOf (fun q ↦ st.data.regs.get64 q.1 =
      q.2.eval (wenv 96 m0 (hdr [v] ++ []) [(fd, 4)] st.data (Host.addrOf (k + j)).toBitVec)) regs)
    {Q : MachineState → Prop}
    (cont : AllOf (fun lf ↦ ∀ st', Lf rt S 96 σ0 (bufBlk p cap) R [v] m0 σ L ex' ws'
      (wenv 96 m0 (hdr [v] ++ []) [(fd, 4)] st.data (Host.addrOf (k + j)).toBitVec) k lim st.data lf st' →
        Eventually (step1 Host.exe) Q st') lv)
    (hj : retsTo j lv = true := by decide +kernel)
    (hlim : (lv.all fun lf ↦ writesWithin lf.S lim) = true := by decide +kernel)
    (hlo : limOk 96 ((hdr [v] ++ ([] : List Blk)).map (·.2)) lim = true := by rfl)
    (hms : Inner.missOk 96 0 (Inner.kept 96 ex') lim = true := by rfl) (hmg : missG ws' lim = true := by rfl)
    (hsub : ∀ q ∈ ex', q ∈ ex := by simp) (hsw : ∀ q ∈ ws', q ∈ ws := by simp) :
    Eventually (step1 Host.exe) Q st :=
  h.go he.ctx hp hw [] [(fd, 4)] hpc j ex' ws' lim hr (fun _ h ↦ nomatch h) .nil
    (fun r hr ↦ by rw [List.mem_singleton] at hr; subst hr; exact ⟨he.rd h.body.kept, fun _ h ↦ nomatch h⟩) trivial
    (fun _ h ↦ nomatch h) trivial trivial cont hj rfl ⟨rfl, rfl, rfl, trivial⟩ hlim hlo hms hmg hsub hsw

omit [Host] in
/-- The header's words are the `Vec`'s. -/
theorem vec_of [Kraken.Labels] (h : St rt S 96 σ0 (bufBlk p cap) R [v] m0 d σ L ex (hw p1 cap1 len1) m)
    (hc : cap1 < 2 ^ 64) (hl : len1 ≤ cap1) : VecAt m.dmem v p1 cap1 len1 := by
  have h0 := (h.wds (0, 0, BitVec.ofNat 64 cap1) (by simp [hw])).2.2
  have h8 := (h.wds (0, 8, p1) (by simp [hw])).2.2
  have h16 := (h.wds (0, 16, BitVec.ofNat 64 len1) (by simp [hw])).2.2
  rw [show (BitVec.ofNat 64 cap1).toNat = cap1 from lit_nat hc] at h0
  rw [show (BitVec.ofNat 64 len1).toNat = len1 from lit_nat (by omega)] at h16
  have e0 : v + BitVec.ofNat 64 0 = v := BitVec.add_zero _
  have h0' : WordAt m.dmem (v + BitVec.ofNat 64 0) 8 cap1 := h0
  rw [e0] at h0'
  exact ⟨h0', h8, h16, hl⟩

omit [Host] in
/-- The `Vec`'s words are the header's. -/
theorem of_vec [Kraken.Labels] (h : St rt S 96 σ0 (bufBlk p cap) R [v] m0 d σ L ex [] m)
    (hv : VecAt m.dmem v p1 cap1 len1) :
    St rt S 96 σ0 (bufBlk p cap) R [v] m0 d σ L ex (hw p1 cap1 len1) m := by
  have hc : cap1 < 2 ^ 64 := hv.1.2 ▸ Nat.lt_of_lt_of_eq (wordOf_lt_pow _ _ 8) (by decide)
  have hl := hv.2.2.2
  refine ((h.gadd (g := 0) (o := 16) (x := BitVec.ofNat 64 len1) (by simp) (by decide) ?_).gadd (g := 0) (o := 8)
    (x := p1) (by simp) (by decide) hv.2.1).gadd (g := 0) (o := 0) (x := BitVec.ofNat 64 cap1) (by simp) (by decide) ?_
  · rw [lit_nat (by omega)]
    exact hv.2.2.1
  · rw [lit_nat hc]
    show WordAt m.dmem (v + BitVec.ofNat 64 0) 8 cap1
    rw [show v + BitVec.ofNat 64 0 = v from BitVec.add_zero _]
    exact hv.1

omit [Host] in
/-- An empty string. -/
theorem str_nil {d : DataMem} {a : BitVec 64} : StrAt d a 0 := ⟨[], fun _ h ↦ absurd h (Nat.not_lt_zero _), rfl⟩

omit [Host] in
/-- A string in the buffer, after a change elsewhere. -/
theorem str_keep [Kraken.Labels] {d d' : DataMem} (h : StrAt d p1 len1) (hl : len1 ≤ cap1)
    (hB : Body rt σ0 (bufBlk p cap) (Inner.Wr S [v] m0) R m0 σ (bufBlk p1 cap1) m)
    (hd : ∀ q, InBlks (bufBlk p1 cap1) q → d'.get? q = d.get? q) : StrAt d' p1 len1 := by
  refine h.of_agree fun i hi ↦ hd _ ?_
  have hb : (p1, cap1) ∈ bufBlk p1 cap1 := by
    rw [bufBlk, ite_eq_right (by omega)]
    exact List.mem_singleton_self _
  exact ⟨_, hb, Hrk.inRange_at (hB.at_.2.1.2.2 _ (hB.mem_live hb)).2.1 (by simp only; omega)⟩

/-- **The return**: RCX is the result's tag. -/
theorem from77 (hp : NativeRustcX64.Placed code k) (he : Ent rt S σ0 tb p cap R v fd m0)
    (h : St rt S 96 σ0 (bufBlk p cap) R [v] m0 8 σ (bufBlk p1 cap1) [] (hw p1 cap1 len1) st.data)
    (hc : cap1 < 2 ^ 64) (hl : len1 ≤ cap1) (hbx : reg st.data .rbx = v) (hstr : StrAt st.data.dmem p1 len1)
    (herr : reg st.data .rcx ≠ 0#64 → IoErrOk (reg st.data .rdx)) (hpc : st.pc = Host.addrOf (k + 77)) :
    Eventually (step1 Host.exe) (Goal rt S σ0 p cap v m0) st := by
  refine walk hp he h 0 w77 hpc [] [] [] ⟨h.frm.rsp, h.rbp, hbx.trans (BitVec.add_zero _).symm, trivial⟩
    ⟨fun st' f ↦ ?_, trivial⟩
  obtain ⟨g1, g2, e, hm⟩ := h.ret he.ctx f (by decide +kernel) (by decide +kernel) rfl (.refl _)
  have hd : st'.data.dmem = st.data.dmem := by
    refine Std.ExtHashMap.ext_getElem? fun a ↦ ?_
    rw [← Std.ExtHashMap.get?_eq_getElem?, ← Std.ExtHashMap.get?_eq_getElem?]
    exact hm a
  refine .done _ (.inl ⟨g1, g2, σ, p1, cap1, len1,
    e.mono fun q hq ↦ hq.imp (fun ⟨_, hg, h⟩ ↦ List.mem_singleton.mp hg ▸ h) id,
    ?_, ?_, ?_⟩)
  · rw [hd]
    exact vec_of h hc hl
  · rw [hd]
    exact hstr
  · rw [regV f.hm .rax (.reg .rcx), regK f.hm .rdx]
    exact herr

/-- **From `48`**: the read, and the check of the bytes. -/
theorem from48 (hp : NativeRustcX64.Placed code k) (hte : ToEndSpec rt Se) (hu : ProverX64V3Clmul.Shim.StartK.FromUtf8Spec Su)
    (h24 : 24 ≤ Su) (he : Ent rt S σ0 tb p cap R v fd m0) (hSe : 96 + Se ≤ S) (hSu : 96 + Su ≤ S)
    (h : St rt S 96 σ0 (bufBlk p cap) R [v] m0 8 σ (bufBlk p1 cap1) [] (hw p1 cap1 0) st.data) (hc : cap1 < 2 ^ 64)
    (hbx : reg st.data .rbx = v) (h14 : reg st.data .r14 = fd) (h13 : reg st.data .r13 = 0#64)
    (hpc : st.pc = Host.addrOf (k + 48)) : Eventually (step1 Host.exe) (Goal rt S σ0 p cap v m0) st := by
  have hnil : ∀ l : List Blk, l.Perm (l ++ []) := fun l ↦ .of_eq (List.append_nil l).symm
  have hz : ∀ x : BitVec 64, x + 0#64 = x := BitVec.add_zero
  refine walk hp he h 54 w48 hpc [] (hw p1 cap1 0) [(0, 0, 8)]
    ⟨h14.trans (hz _).symm, h.frm.rsp, h.rbp, hbx.trans (hz _).symm, trivial⟩ ⟨fun st1 f ↦ ?_, trivial⟩
  have s1 := f.state 0 (by decide +kernel) (by decide +kernel)
  have hdi : reg st1.data .rdi = fd := (regV f.hm .rdi (.ptr 2 0)).trans (hz _)
  have hsi : reg st1.data .rsi = v := (regV f.hm .rsi (.ptr 1 0)).trans (hz _)
  have hio := s1.ioOk he.ctx hSe (hnil _)
  obtain ⟨hvo, hvb⟩ := s1.gOut he.ctx hSe (g := v) (List.mem_singleton_self _)
  have hfd := s1.body.callerBytes he.ctx.pre s1.rsp0 hSe he.fdc he.fdo
  have hfb : OffB (bufBlk p1 cap1) fd 4 := fun i hi hq ↦ not_zone he.fdc he.fdo i hi (s1.body.zone _ hq)
  -- `default_read_to_end`.
  refine Eventually.bind (Inner.stop_apply (hte σ p1 cap1 0) f.pc.1 ⟨hio.1, ?_, ?_⟩) fun st2 hq ↦ ?_
  · rw [hdi, hsi]
    refine ioArgs hio hvo hvb fun r hr ↦ ?_
    rw [List.mem_singleton] at hr
    subst hr
    exact ⟨Nat.succ_pos 3, hfd, he.fda, hfb, he.fdn⟩
  · rw [hsi]
    exact vec_of s1 hc (Nat.zero_le _)
  rcases hq with ⟨g1, g2, σ2, p2, cap2, len2, e, hv2, -, hres⟩ | hstop
  swap
  · exact .done _ (.inr hstop)
  rw [hsi] at e hv2
  have s2 := s1.call he.ctx hSe e g2 (hnil _) [] [0] (fun q hq ↦ .inr (hq.imp (fun h ↦ ⟨0, by simp, by simp, h⟩) .inl))
    [] []
  rw [List.append_nil] at s2
  have s2 := of_vec s2 hv2
  have hc2 : cap2 < 2 ^ 64 := hv2.1.2 ▸ Nat.lt_of_lt_of_eq (wordOf_lt_pow _ _ 8) (by decide)
  have hl2 := hv2.2.2.2
  have hsv := e.post.1.1
  have hbx2 : reg st2.data .rbx = v := (hsv .rbx rfl).trans ((regV f.hm .rbx (.ptr 1 0)).trans (hz _))
  have h132 : reg st2.data .r13 = 0#64 := (hsv .r13 rfl).trans ((regK f.hm .r13).trans h13)
  refine walk hp he s2 63 w54 (g1.trans f.pc.2) [] (hw p2 cap2 len2) [(0, 0, 8)]
    ⟨s2.frm.rsp, s2.rbp, hbx2.trans (hz _).symm, trivial⟩ ⟨fun st3 f3 ↦ ?_, trivial⟩
  have s3 := f3.state 0 (by decide +kernel) (by decide +kernel)
  have elen : (Sym.load 1 16 8).eval (wenv 96 m0 (hdr [v] ++ []) [(fd, 4)] st2.data (Host.addrOf (k + 63)).toBitVec) =
      BitVec.ofNat 64 len2 := s2.gl (g := 0) (o := 16) (by simp [hw])
  have eptr : (Sym.load 1 8 8).eval (wenv 96 m0 (hdr [v] ++ []) [(fd, 4)] st2.data (Host.addrOf (k + 63)).toBitVec) =
      p2 := s2.gl (g := 0) (o := 8) (by simp [hw])
  have e13 : (Sym.reg .r13).eval (wenv 96 m0 (hdr [v] ++ []) [(fd, 4)] st2.data (Host.addrOf (k + 63)).toBitVec) =
      0#64 := h132
  have hdi3 : reg st3.data .rdi = fr 96 m0 + BitVec.ofNat 64 16 := regV f3.hm .rdi (.ptr 0 16)
  have hsi3 : reg st3.data .rsi = p2 := by
    rw [regV f3.hm .rsi (.bin .add .W64 (.reg .r13) (.load 1 8 8)), add64, e13, eptr, BitVec.zero_add]
  have hdx3 : (reg st3.data .rdx).toNat = len2 := by
    rw [regV f3.hm .rdx (.bin .sub .W64 (.load 1 16 8) (.reg .r13)), sub64, elen, e13, BitVec.sub_zero,
      lit_nat (by omega)]
  -- `from_utf8`.
  refine Eventually.bind (s3.utf8 he.ctx hu h24 hSu f3.pc (p := p2) (cap := cap2) (n := len2) (fun h0 ↦ by
    rw [bufBlk, ite_eq_right h0]
    exact List.mem_singleton_self _) hl2 (o := 16) (by decide) (by decide) hdi3 hsi3 hdx3 [] (fun _ h ↦ h) (by rfl))
    fun st4 ⟨⟨g4, σ4, s4⟩, hsv4, hk4, w, hw4, hstr⟩ ↦ ?_
  have hbx4 : reg st4.data .rbx = v := (hsv4 .rbx rfl).trans ((regV f3.hm .rbx (.ptr 1 0)).trans (hz _))
  have h124 : reg st4.data .r12 = BitVec.ofNat 64 len2 :=
    (hsv4 .r12 rfl).trans ((regV f3.hm .r12 (.load 1 16 8)).trans elen)
  have h134 : reg st4.data .r13 = 0#64 := (hsv4 .r13 rfl).trans ((regK f3.hm .r13).trans h132)
  have h144 : reg st4.data .r14 = reg st2.data .rdx := (hsv4 .r14 rfl).trans (regV f3.hm .r14 (.reg .rdx))
  have h154 : reg st4.data .r15 = reg st2.data .rax := (hsv4 .r15 rfl).trans (regV f3.hm .r15 (.reg .rax))
  -- What follows the check: the length is stored.
  have from76 : ∀ (st5 : MachineState) (n : Nat), St rt S 96 σ0 (bufBlk p cap) R [v] m0 8 σ4 (bufBlk p2 cap2) []
      (hw p2 cap2 len2) st5.data → reg st5.data .rbx = v → reg st5.data .r12 = BitVec.ofNat 64 n → n ≤ cap2 →
      StrAt st5.data.dmem p2 n → (reg st5.data .rcx ≠ 0#64 → IoErrOk (reg st5.data .rdx)) →
      st5.pc = Host.addrOf (k + 76) → Eventually (step1 Host.exe) (Goal rt S σ0 p cap v m0) st5 :=
    fun st5 n s5 hbx5 h125 hn hstr5 herr5 hpc5 ↦ by
      refine walk hp he s5 0 w76 hpc5 [] [(0, 0, BitVec.ofNat 64 cap2), (0, 8, p2)] [(1, 16, 24)]
        ⟨s5.frm.rsp, s5.rbp, hbx5.trans (hz _).symm, trivial⟩ ⟨fun st6 f6 ↦ ?_, trivial⟩
      have s6 := f6.state 8 (by decide +kernel) (by decide +kernel)
      have w16 := f6.gw 0 16 (.reg .r12) (by simp) (by decide) (by decide +kernel)
      rw [show (Sym.reg .r12).eval (wenv 96 m0 (hdr [v] ++ []) [(fd, 4)] st5.data (Host.addrOf (k + 0)).toBitVec) =
        BitVec.ofNat 64 n from h125] at w16
      have s6' := (s6.gadd (g := 0) (o := 16) (by simp) (by decide) w16).sub (ex' := []) (ws' := hw p2 cap2 n)
        (fun _ h ↦ h) fun q hq ↦ by
          simp only [hw, List.mem_cons, List.not_mem_nil, or_false] at hq ⊢
          rcases hq with rfl | rfl | rfl <;> simp
      refine from77 hp he s6' hc2 hn ((regV f6.hm .rbx (.ptr 1 0)).trans (hz _)) ?_ ?_ f6.pc
      · exact str_keep hstr5 hn s5.body fun q hq ↦ f6.blk he.ctx s5.body rfl (s5.body.zone q hq)
      · rw [regK f6.hm .rcx, regK f6.hm .rdx]
        exact herr5
  refine walk hp he s4 0 w63 g4 [] (hw p2 cap2 len2) [] ⟨s4.frm.rsp, s4.rbp, hbx4.trans (hz _).symm, trivial⟩
    ⟨fun st5 f5 ↦ ?_, fun st5 f5 ↦ ?_, trivial⟩
  · -- UTF-8.
    have hw0 : w = 0 := by
      have h1 := of_eq f5.hc.1
      have h2 : (Sym.load 0 16 8).eval (wenv 96 m0 (hdr [v] ++ []) [(fd, 4)] st4.data (Host.addrOf (k + 0)).toBitVec) =
          BitVec.ofNat 64 w := load_word rfl hw4
      have h3 : w < 2 ^ 64 := hw4.2 ▸ Nat.lt_of_lt_of_eq (wordOf_lt_pow _ _ 8) (by decide)
      have h4 := congrArg BitVec.toNat (h2.symm.trans h1)
      rw [lit_nat h3] at h4
      exact h4
    refine from76 st5 len2 (f5.state 8 (by decide +kernel) (by decide +kernel))
      ((regV f5.hm .rbx (.ptr 1 0)).trans (hz _)) ((regK f5.hm .r12).trans h124) hl2
      (str_keep (hstr hw0) hl2 s4.body fun q hq ↦
        f5.blk he.ctx s4.body rfl (s4.body.zone q hq)) ?_ f5.pc
    rw [regV f5.hm .rcx (.reg .r15), regV f5.hm .rdx (.reg .r14)]
    show reg st4.data .r15 ≠ 0#64 → IoErrOk (reg st4.data .r14)
    rw [h144, h154]
    exact fun h1 ↦ (hres.resolve_left h1).2
  · -- Not UTF-8: the `String` is empty again, and the error is the read's or a constant message.
    refine from76 st5 0 (f5.state 8 (by decide +kernel) (by decide +kernel)) ((regV f5.hm .rbx (.ptr 1 0)).trans (hz _))
      ((regV f5.hm .r12 (.reg .r13)).trans h134) (Nat.zero_le _) str_nil (fun _ ↦ ?_) f5.pc
    rw [regV f5.hm .rdx (.ite (.cmp .eq .W8 (.bin .and .W8 (.reg .r15) (.lit 1)) (.lit 0))
      (.label ".Lanon.d74135bdccc798679365a46b1d65ca28.54") (.reg .r14))]
    have hmsg := he.ctx.keys.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ".Lanon.d74135bdccc798679365a46b1d65ca28.54"
      (by simp [topoMessages])
    rcases hres with h0 | ⟨h1, h2⟩
    · rw [HashSet.ite_true ((bit_test (env := wenv 96 m0 (hdr [v] ++ []) [(fd, 4)] st4.data
        (Host.addrOf (k + 0)).toBitVec) (a := .reg .r15)).1 (h154.trans h0))]
      unfold IoErrOk
      show (Kraken.label! ".Lanon.d74135bdccc798679365a46b1d65ca28.54").toBitVec.toNat % 4 ≠ 1
      omega
    · rw [HashSet.ite_false ((bit_test (env := wenv 96 m0 (hdr [v] ++ []) [(fd, 4)] st4.data
        (Host.addrOf (k + 0)).toBitVec) (a := .reg .r15)).2 (h154.trans h1))]
      show IoErrOk (reg st4.data .r14)
      rw [h144]
      exact h2

/-- **The entry**: the prologue, to the call of `buffer_capacity_required`. -/
theorem entry (hp : NativeRustcX64.Placed code k) (he : Ent rt S σ0 tb p cap R (reg m0 .rsi) (reg m0 .rdi) m0)
    (hv : VecAt m0.dmem (reg m0 .rsi) p cap 0) {Q : MachineState → Prop}
    (cont : ∀ st, St rt S 96 σ0 (bufBlk p cap) R [reg m0 .rsi] m0 0 σ0 (bufBlk p cap) [] (hw p cap 0) st.data →
      reg st.data .rbx = reg m0 .rsi → reg st.data .r14 = reg m0 .rdi →
      (st.pc = Kraken.label! bufferCapacityLabel ∧ retOf st.data = Host.addrOf (k + 13)) →
      Eventually (step1 Host.exe) Q st) : Eventually (step1 Host.exe) Q ⟨m0, Host.addrOf (k + 0)⟩ := by
  have c := he.ctx
  have hF := c.hF
  have hz : ∀ x : BitVec 64, x + 0#64 = x := BitVec.add_zero
  have hWw : ∀ w ∈ hdr [reg m0 .rsi], Win S m0 m0 w := fun w hw ↦ by
    obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hw
    exact c.hdr_win HashSet.kept_start hg
  have hrd := he.rd (m := m0) HashSet.kept_start
  have hB : Body rt σ0 (bufBlk p cap) (Inner.Wr S [reg m0 .rsi] m0) R m0 σ0 (bufBlk p cap) m0 :=
    Body.start c.pre c.live
  refine wstep (st := ⟨m0, Host.addrOf (k + 0)⟩) (F := 96) (Ws := hdr [reg m0 .rsi]) (Rs := [(reg m0 .rdi, 4)]) (j :=
      13)
    hp wEntry (wenv_wf c.stk c.hF (HashSet.stack_kept HashSet.kept_start c.pre c.ok.2.2) (fun r hr ↦ ?_) (List.pairwise_singleton _ _) fun w hw r hr ↦ ?_) rfl
    rfl rfl ⟨rfl, rfl, rfl, trivial⟩ ⟨(BitVec.sub_add_cancel _ _).symm, (hz _).symm, (hz _).symm, trivial⟩ trivial
    (fun _ h ↦ nomatch h) trivial trivial [(0, 0, 8), (0, 48, 96)] (by decide +kernel) fun lf hlf st h hk hs ↦ ?_
  · rcases List.mem_append.mp hr with hr | hr
    · exact hWw r hr
    · rw [List.mem_singleton] at hr
      subst hr
      exact hrd.1
  · obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hw
    rw [List.mem_singleton] at hr
    subst hr
    exact hrd.2 g hg
  rw [List.mem_singleton] at hlf
  subst hlf
  obtain ⟨hm, -, hpc⟩ := h
  have hB1 := hB.leaf c.wr c.stk c.hF hWw hk hs rfl (Nat.le_refl _) (fun _ h ↦ .inl h) fun w hw q hq ↦ by
    obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hw
    exact .inl (.inr (.inl ⟨g, hg, hq⟩))
  have hFr : Fr 96 0 [] (pu 96) [] m0 st.data :=
    Fr.start c.stk c.hF hWw c.ok.1.2.1 hm hs rfl (by decide +kernel) (by decide +kernel) rfl
  have s1 : St rt S 96 σ0 (bufBlk p cap) R [reg m0 .rsi] m0 0 σ0 (bufBlk p cap) [] [] st.data :=
    ⟨hB1, hFr, regV hm .rbp (.ptr 0 88), fun _ h ↦ nomatch h⟩
  -- The prologue writes nothing of the header.
  have hvw : ∀ o < 24, st.data.dmem.get? (reg m0 .rsi + BitVec.ofNat 64 o) =
      m0.dmem.get? (reg m0 .rsi + BitVec.ofNat 64 o) :=
    fun o ho ↦ hs _ fun ⟨q, hq, b, sz, hb, h4, h5⟩ ↦ by
      have hsc := ((c.hs _ (List.mem_singleton_self _)).1.1.1.2.2 o ho).2
      have h0 : q.1 = 0 ∧ q.2.2 ≤ 96 := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl <;> simp
      rw [h0.1] at hb
      have hb' : some (fr 96 m0, 96 + 8) = some (b, sz) := hb
      cases hb'
      refine hsc ((scratchRet_iff c.stk.1 c.stk.2.1).mpr ?_)
      have h1 := c.stk.1
      have h2 := fr_toNat c.stk c.hF
      omega
  have hv1 : VecAt st.data.dmem (reg m0 .rsi) p cap 0 := by
    refine ⟨hv.1.of_agree fun i hi ↦ hvw i (by omega), hv.2.1.of_agree fun i hi ↦ ?_, hv.2.2.1.of_agree fun i hi ↦ ?_,
      Nat.zero_le _⟩
    · rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, addr_add]
      exact hvw _ (by omega)
    · rw [show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, addr_add]
      exact hvw _ (by omega)
  exact cont st (of_vec s1 hv1) ((regV hm .rbx (.ptr 1 0)).trans (hz _)) ((regV hm .r14 (.ptr 2 0)).trans (hz _)) hpc

/-- The new size is at least 8 bytes. -/
theorem size_pos {env : Env} {a : Sym} :
    0 < ((Sym.ite (.not (.cmp .ult .W64 a (.lit 9))) a (.lit 8)).eval env).toNat := by
  cases h : (SBool.not (.cmp .ult .W64 a (.lit 9))).eval env
  · rw [HashSet.ite_false h]
    show 0 < (BitVec.ofNat 64 8).toNat
    decide
  · rw [HashSet.ite_true h]
    have h1 := HashSet.le64 (HashSet.not_true h)
    rw [show ((Sym.lit 9).eval env).toNat = 9 from rfl] at h1
    omega

/-- The test of `finish_grow`'s tag. -/
theorem tag38 {x : Nat} (hx : x < 256 ^ 4) (h : WordAt m.dmem (fr 96 m0 + BitVec.ofNat 64 16) 8 x) {ret : BitVec 64} :
    (SBool.cmp .eq .W32 (.load 0 16 4) (.lit 1)).eval (wenv 96 m0 (hdr [v] ++ []) [(fd, 4)] m ret) =
      CmpOp.apply .eq .W32 (BitVec.ofNat 64 x) (BitVec.ofNat 64 1) := by
  show CmpOp.apply .eq .W32 ((Sym.load 0 16 4).eval _) (BitVec.ofNat 64 1) = _
  rw [show (Sym.load 0 16 4).eval (wenv 96 m0 (hdr [v] ++ []) [(fd, 4)] m ret) = BitVec.ofNat 64 x from
    load_word rfl (Reserve.low_word h hx)]

omit [Host] in
/-- An error of the kind `OutOfMemory`. -/
theorem oom_ok : IoErrOk (BitVec.ofNat 64 163208757251) := by
  unfold IoErrOk
  decide

/-- **From `38`, the growth failed**: the `String` is as it was. -/
theorem failed38 {st3 : MachineState} (hp : NativeRustcX64.Placed code k) (he : Ent rt S σ0 tb p cap R v fd m0)
    (s4 : St rt S 96 σ0 (bufBlk p cap) R [v] m0 8 σ (bufBlk p cap) [] (hw p cap 0) st3.data) (hc : cap < 2 ^ 64)
    (hbx4 : reg st3.data .rbx = v) (h144 : reg st3.data .r14 = fd)
    (w1 : WordAt st3.data.dmem (fr 96 m0 + BitVec.ofNat 64 16) 8 1) (hpc3 : st3.pc = Host.addrOf (k + 38)) :
    Eventually (step1 Host.exe) (Goal rt S σ0 p cap v m0) st3 := by
  have hz : ∀ x : BitVec 64, x + 0#64 = x := BitVec.add_zero
  refine walk hp he s4 0 w38 hpc3 [] [(0, 16, 0#64)] [(1, 0, 16)]
    ⟨h144.trans (hz _).symm, s4.frm.rsp, s4.rbp, hbx4.trans (hz _).symm, trivial⟩
    ⟨fun st4 f4 ↦ ?_, fun st4 f4 ↦ ?_, trivial⟩ (hsw := by simp [hw])
  · have h1 := of_not_t f4.hc.1
    rw [tag38 (by decide) w1] at h1
    exact absurd h1 (by decide)
  · have s5 := f4.state 8 (by decide +kernel) (by decide +kernel)
    have hv5 : VecAt st4.data.dmem v p cap 0 := by
      have hv4 := vec_of s4 hc (Nat.zero_le _)
      have hd : st4.data.dmem = st3.data.dmem := by
        refine f4.hm.dmem_eq_ro (wenv_wf he.ctx.stk he.ctx.hF (s4.body.stack he.ctx.pre he.ctx.ok.2.2) (fun r hr ↦ ?_)
          (List.pairwise_singleton _ _) fun w hw r hr ↦ ?_) (by decide +kernel)
        · rcases List.mem_append.mp hr with hr | hr
          · rw [List.append_nil] at hr
            obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hr
            exact he.ctx.hdr_win s4.body.kept hg
          · rw [List.mem_singleton] at hr
            subst hr
            exact (he.rd s4.body.kept).1
        · rw [List.append_nil] at hw
          obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hw
          rw [List.mem_singleton] at hr
          subst hr
          exact (he.rd s4.body.kept).2 g hg
      rw [hd]
      exact hv4
    exact from77 hp he (of_vec (s5.sub (fun _ h ↦ h) fun _ h ↦ nomatch h) hv5) hc (Nat.zero_le _)
      ((regV f4.hm .rbx (.ptr 1 0)).trans (hz _)) str_nil
      (fun _ ↦ by rw [regV f4.hm .rdx (.lit 163208757251)]; exact oom_ok) f4.pc

/-- The new block's address, loaded from the result. -/
theorem load24 {q : BitVec 64} (w8 : WordAt m.dmem (fr 96 m0 + BitVec.ofNat 64 16 + 8#64) 8 q.toNat)
    {ret : BitVec 64} : (Sym.load 0 24 8).eval (wenv 96 m0 (hdr [v] ++ []) [(fd, 4)] m ret) = q := by
  refine (load_word (a := fr 96 m0 + BitVec.ofNat 64 16 + 8#64) ?_ w8).trans (ofNat_self q)
  exact (addr_add _ 16 8).symm

/-- The header after the growth: the walk writes the new capacity and address. -/
theorem header38 {q ret : BitVec 64} {n : Nat} {lim : List (Nat × Nat × Nat)} {lf : Leaf}
    (f : Lf rt S 96 σ0 (bufBlk p cap) R [v] m0 σ L ex ws (wenv 96 m0 (hdr [v] ++ []) [(fd, 4)] m ret) k lim m lf st)
    (h : St rt S 96 σ0 (bufBlk p cap) R [v] m0 8 σ L ex [(0, 16, 0#64)] st.data)
    (h12 : reg m .r12 = BitVec.ofNat 64 n)
    (w8 : WordAt m.dmem (fr 96 m0 + BitVec.ofNat 64 16 + 8#64) 8 q.toNat)
    (h0 : ((List.range 8).all fun i ↦ decide (findWrite 1 (0 + i) lf.S.mem = some (.reg .r12, i))) = true)
    (h8 : ((List.range 8).all fun i ↦ decide (findWrite 1 (8 + i) lf.S.mem = some (.load 0 24 8, i))) = true) :
    St rt S 96 σ0 (bufBlk p cap) R [v] m0 8 σ L ex (hw q n 0) st.data := by
  have hw0 := f.gw 0 0 (.reg .r12) (Nat.succ_pos 0) (by decide) h0
  have hw8 := f.gw 0 8 (.load 0 24 8) (Nat.succ_pos 0) (by decide) h8
  rw [show (Sym.reg .r12).eval (wenv 96 m0 (hdr [v] ++ []) [(fd, 4)] m ret) = BitVec.ofNat 64 n from h12] at hw0
  rw [load24 w8] at hw8
  exact (h.gadd (Nat.succ_pos 0) (by decide) hw8).gadd (Nat.succ_pos 0) (by decide) hw0

/-- **From `38`, there is a new block** of `n` bytes at `q`: the header has it. -/
theorem grown38 {st3 : MachineState} {q : BitVec 64} {n : Nat} (hp : NativeRustcX64.Placed code k) (hte : ToEndSpec rt Se)
    (hu : ProverX64V3Clmul.Shim.StartK.FromUtf8Spec Su) (h24 : 24 ≤ Su) (he : Ent rt S σ0 tb p cap R v fd m0)
    (hSe : 96 + Se ≤ S) (hSu : 96 + Su ≤ S)
    (s4 : St rt S 96 σ0 (bufBlk p cap) R [v] m0 8 σ (bufBlk q n) [] (hw p cap 0) st3.data) (hn : n < 2 ^ 64)
    (hbx4 : reg st3.data .rbx = v) (h144 : reg st3.data .r14 = fd) (h134 : reg st3.data .r13 = 0#64)
    (h124 : reg st3.data .r12 = BitVec.ofNat 64 n) (w0 : WordAt st3.data.dmem (fr 96 m0 + BitVec.ofNat 64 16) 8 0)
    (w8 : WordAt st3.data.dmem (fr 96 m0 + BitVec.ofNat 64 16 + 8#64) 8 q.toNat)
    (hpc3 : st3.pc = Host.addrOf (k + 38)) : Eventually (step1 Host.exe) (Goal rt S σ0 p cap v m0) st3 := by
  have hz : ∀ x : BitVec 64, x + 0#64 = x := BitVec.add_zero
  refine walk hp he s4 0 w38 hpc3 [] [(0, 16, 0#64)] [(1, 0, 16)]
    ⟨h144.trans (hz _).symm, s4.frm.rsp, s4.rbp, hbx4.trans (hz _).symm, trivial⟩
    ⟨fun st4 f4 ↦ ?_, fun st4 f4 ↦ ?_, trivial⟩ (hsw := by simp [hw])
  swap
  · have h1 := of_not_f f4.hc.1
    rw [tag38 (by decide) w0] at h1
    exact absurd h1 (by decide)
  exact from48 hp hte hu h24 he hSe hSu (header38 f4 (f4.state 8 (by decide +kernel) (by decide +kernel)) h124 w8
    (by decide +kernel) (by decide +kernel)) hn ((regV f4.hm .rbx (.ptr 1 0)).trans (hz _))
    ((regV f4.hm .r14 (.ptr 2 0)).trans (hz _)) ((regK f4.hm .r13).trans h134) f4.pc

/-- **The whole function**, from its entry. -/
theorem from0 (hp : NativeRustcX64.Placed code k) (hbc : BufferCapacitySpec rt Sb tb) (hga : GrowAllocSpec rt Sg)
    (hte : ToEndSpec rt Se) (hu : ProverX64V3Clmul.Shim.StartK.FromUtf8Spec Su) (h24 : 24 ≤ Su)
    (he : Ent rt S σ0 tb p cap R (reg m0 .rsi) (reg m0 .rdi) m0) (hv : VecAt m0.dmem (reg m0 .rsi) p cap 0)
    (hSb : 96 + Sb ≤ S) (hSg : 96 + Sg ≤ S) (hSe : 96 + Se ≤ S) (hSu : 96 + Su ≤ S) :
    Eventually (step1 Host.exe) (Goal rt S σ0 p cap (reg m0 .rsi) m0) ⟨m0, Host.addrOf (k + 0)⟩ := by
  have hnil : ∀ l : List Blk, l.Perm (l ++ []) := fun l ↦ .of_eq (List.append_nil l).symm
  have hz : ∀ x : BitVec 64, x + 0#64 = x := BitVec.add_zero
  have hc : cap < 2 ^ 64 := hv.1.2 ▸ Nat.lt_of_lt_of_eq (wordOf_lt_pow _ _ 8) (by decide)
  refine entry hp he hv fun st s1 hbx h14 hpc ↦ ?_
  generalize reg m0 .rsi = v at he s1 hbx ⊢
  generalize reg m0 .rdi = fd at he h14
  -- `buffer_capacity_required`.
  refine Eventually.bind (Inner.stop_apply (hbc σ0) hpc.1
    (s1.ioOk he.ctx hSb (tk := []) (L' := bufBlk p cap) (.refl _))) fun st1 hq ↦ ?_
  rcases hq with ⟨g1, g2, σ1, e, -⟩ | hstop
  swap
  · exact .done _ (.inr hstop)
  have s2 := s1.call he.ctx hSb e g2 (L' := bufBlk p cap) (.refl _) [] [] (fun _ h ↦ .inr (.inr h)) [] (hw p cap 0)
  rw [List.nil_append] at s2
  have hsv := e.post.1.1
  have hbx1 : reg st1.data .rbx = v := (hsv .rbx rfl).trans hbx
  have h141 : reg st1.data .r14 = fd := (hsv .r14 rfl).trans h14
  have elen : ∀ {ret : BitVec 64}, (Sym.load 1 16 8).eval (wenv 96 m0 (hdr [v] ++ []) [(fd, 4)] st1.data ret) = 0#64 :=
    s2.gl (g := 0) (o := 16) (by simp [hw])
  refine walk hp he s2 38 w13 (g1.trans hpc.2) [] (hw p cap 0) [(0, 0, 8), (0, 40, 48)]
    ⟨h141.trans (hz _).symm, s2.frm.rsp, s2.rbp, hbx1.trans (hz _).symm, trivial⟩
    ⟨fun st2 f ↦ ?_, fun st2 f ↦ ?_, fun st2 f ↦ ?_, trivial⟩
  · exact from48 hp hte hu h24 he hSe hSu (f.state 8 (by decide +kernel) (by decide +kernel)) hc
      ((regV f.hm .rbx (.ptr 1 0)).trans (hz _)) ((regV f.hm .r14 (.ptr 2 0)).trans (hz _))
      ((regV f.hm .r13 (.load 1 16 8)).trans elen) f.pc
  · exact from77 hp he (f.state 8 (by decide +kernel) (by decide +kernel)) hc (Nat.zero_le _)
      ((regV f.hm .rbx (.ptr 1 0)).trans (hz _)) str_nil
      (fun _ ↦ by rw [regV f.hm .rdx (.lit 163208757251)]; exact oom_ok) f.pc
  -- The growth.
  have s3 := f.state 0 (by decide +kernel) (by decide +kernel)
  have hdi : reg st2.data .rdi = fr 96 m0 + BitVec.ofNat 64 16 := regV f.hm .rdi (.ptr 0 16)
  have hsi : (reg st2.data .rsi).toNat = cap := by
    rw [regV f.hm .rsi (.load 1 0 8), show (Sym.load 1 0 8).eval _ = BitVec.ofNat 64 cap from
      s2.gl (g := 0) (o := 0) (by simp [hw]), lit_nat hc]
  have hdx : reg st2.data .rdx = p := (regV f.hm .rdx (.load 1 8 8)).trans (s2.gl (g := 0) (o := 8) (by simp [hw]))
  have h12 : reg st2.data .r12 = reg st2.data .rcx := (f.hm.regs .r12 sizeS (by decide +kernel)).trans
    (f.hm.regs .rcx sizeS (by decide +kernel)).symm
  have hpos : 0 < (reg st2.data .rcx).toNat := by
    rw [regV f.hm .rcx sizeS]
    exact size_pos
  obtain ⟨hout, hob⟩ := s3.fOut he.ctx hSg (o := 16) (n := 24) (by decide) (by decide) (by decide)
  refine Eventually.bind (Spec.apply (hga σ1) f.pc.1 ⟨?_, ?_, ?_, hpos⟩) fun st3 ⟨g3, g3', σ3, hq⟩ ↦ ?_
  · rw [hdx, hsi]
    exact s3.callOk he.ctx hSg (hnil _)
  · rw [hdi]
    exact hout.1
  · rw [hdi, hdx, hsi]
    exact hob
  rw [hdi, hdx, hsi] at hq
  have after : ∀ {gv : List Blk}, Eff rt Sg σ1 σ3 (InRange (fr 96 m0 + BitVec.ofNat 64 16) 24) (bufBlk p cap) gv
      st2.data st3.data → St rt S 96 σ0 (bufBlk p cap) R [v] m0 8 σ3 gv [] (hw p cap 0) st3.data ∧
        reg st3.data .rbx = v ∧ reg st3.data .r14 = fd ∧ reg st3.data .r13 = 0#64 ∧
        reg st3.data .r12 = reg st2.data .rcx := fun {gv} e ↦ by
    have h1 := s3.call he.ctx hSg e g3' (hnil _) [(16, 24)] [] (fun _ h ↦ .inl ⟨_, List.mem_singleton_self _, h⟩) []
      (hw p cap 0)
    rw [List.append_nil] at h1
    have hs := e.post.1.1
    exact ⟨h1, (hs .rbx rfl).trans ((regV f.hm .rbx (.ptr 1 0)).trans (hz _)),
      (hs .r14 rfl).trans ((regV f.hm .r14 (.ptr 2 0)).trans (hz _)),
      (hs .r13 rfl).trans ((regV f.hm .r13 (.load 1 16 8)).trans elen), (hs .r12 rfl).trans h12⟩
  have hpc3 : st3.pc = Host.addrOf (k + 38) := g3.trans f.pc.2
  rcases hq with ⟨e, w1⟩ | ⟨q, e, -, w0, w8⟩
  · obtain ⟨s4, hbx4, h144, -, -⟩ := after e
    exact failed38 hp he s4 hc hbx4 h144 w1 hpc3
  obtain ⟨s4, hbx4, h144, h134, h124⟩ := after e
  have hblk : [(q, (reg st2.data .rcx).toNat)] = bufBlk q (reg st2.data .rcx).toNat := by
    rw [bufBlk, ite_eq_right (Nat.ne_of_gt hpos)]
  rw [hblk] at s4
  exact grown38 hp hte hu h24 he hSe hSu s4 (BitVec.isLt _) hbx4 h144 h134 (h124.trans (ofNat_self _).symm) w0 w8 hpc3

end

/-- **`<&File as Read>::read_to_string` meets its contract**, with 96 bytes of stack besides its calls'. -/
theorem fileRead_spec [Host] {k : Nat} (hp : NativeRustcX64.Placed code k) {rt : Runtime} {S Sb Sg Se Su : Nat} {tb : BitVec 64}
    (hbc : BufferCapacitySpec rt Sb tb) (hga : GrowAllocSpec rt Sg) (hte : ToEndSpec rt Se)
    (hu : ProverX64V3Clmul.Shim.StartK.FromUtf8Spec Su) (h24 : 24 ≤ Su) (hSb : 96 + Sb ≤ S) (hSg : 96 + Sg ≤ S)
    (hSe : 96 + Se ≤ S) (hSu : 96 + Su ≤ S) : FileReadSpec rt S tb := by
  intro σ0 p cap m0 ⟨⟨⟨h1, h2, h3⟩, h4, h5, h6⟩, h7, h8, h9, h10⟩
  obtain ⟨R, hR⟩ := h1.2.1
  rw [show Kraken.label! fileReadLabel = Host.addrOf (k + 0) from hp.label (j := 0) rfl]
  refine from0 hp hbc hga hte hu h24 ⟨⟨h1, hR, h2, h3, fun g hg ↦ ?_, List.pairwise_singleton _ _, by omega, by decide,
    by decide⟩, h7, h8, h9, h10⟩ h6 hSb hSg hSe hSu
  rw [List.mem_singleton] at hg
  subst hg
  exact ⟨h4, h5⟩

#guard_axioms fileRead_spec

end

end ProverAsm.Runtime.Topo.ReadStr
