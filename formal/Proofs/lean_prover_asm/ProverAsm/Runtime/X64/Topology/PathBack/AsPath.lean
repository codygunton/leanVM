module

public import ProverAsm.Runtime.X64.Topology.PathBack.Contract
public import ProverAsm.Runtime.X64.Topology.PathBack.Val
public import ProverAsm.Runtime.X64.Topology.PathBack.AsPathWalks
-- The registers' indices, and the walks' states, which this file unfolds.
import all Kraken.X64.Semantics
import all ProverAsm.Runtime.X64.Topology.PathBack.AsPathWalks

/-!
# `Components::as_path`: the loops over the path's end

The function copies `self` into its frame and drops what does not count, first at the path's start, when the front is
past the root (`AsPathSpec.lean`), then at its end: while the last component is none, it cuts it off. The compiler made
three loops of the second, by the front's state and the root: `at88` (a root before the front), `at109` (the front past
the root), `at147` (no root: each round tests a first `.` again).

`Part` is a part of the path, `St` the registers of every state, `Loc` the copy's words, `Lp` a loop's state.
`parse_call` is the call that all three make.
-/

namespace ProverAsm.Runtime.Topo.PathBack.AsPath

open NativeRustcX64 NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Runtime.Hrk
open NativeRustcX64.Sym hiding toNat_sub_of_le
open ProverX64V3Clmul.KeccakGkr (scratch_iff scratchRet_iff)
open ProverX64V3Clmul.Runtime.PathAsPath (code jumpTargets)

@[expose] public section

/-- The front is past the root at the entry. -/
def Past (m0 : MachineData) : Prop := WordAt m0.dmem (reg m0 .rdi + 56#64) 1 2

/-- The root byte is `1` only for a path that starts with `/`. -/
def Slash (m0 : MachineData) (p : BitVec 64) : Prop := WordAt m0.dmem (reg m0 .rdi + 58#64) 1 1 → bts m0.dmem p 0 = 47

/-- The `len` bytes at `q` are a part of the `n` bytes at `p`. They start later only for a front past the root. If not, their end
is next to a byte of ASCII. -/
def Part (m0 : MachineData) (p : BitVec 64) (n : Nat) (q : BitVec 64) (len : Nat) : Prop :=
  ∃ i, q = p + BitVec.ofNat 64 i ∧ i + len ≤ n ∧ (i = 0 ∨ Past m0) ∧ (i = 0 → Slash m0 p → len < n → Edge (bts m0.dmem p) len)

/-- What the function's run reaches. -/
def Goal (S : Nat) (p : BitVec 64) (n : Nat) (m0 : MachineData) (st : MachineState) : Prop :=
  st.pc = retOf m0 ∧ rspOf st.data = rspOf m0 + 8#64 ∧ MemEff S NoG m0 st.data ∧
    ∃ i j, i ≤ j ∧ j ≤ n ∧ reg st.data .rax = p + BitVec.ofNat 64 i ∧ (reg st.data .rdx).toNat = j - i ∧
      (i = 0 ∨ Past m0) ∧ (i = 0 → Slash m0 p → j < n → Edge (bts m0.dmem p) j)

/-- **A state of the body**, what is left of the path the `len` bytes at `q`. -/
structure St (S : Nat) (p : BitVec 64) (n : Nat) (m0 : MachineData) (q : BitVec 64) (len : Nat) (m : MachineData) :
    Prop where
  i : In S 192 NoG rs kp m0 m
  rsp : reg m .rsp = fr 192 m0 + 8#64
  rbp : reg m .rbp = fr 192 m0 + 184#64
  r14 : reg m .r14 = q
  rbx : (reg m .rbx).toNat = len
  part : Part m0 p n q len

/-- **The copy of `self`** in the frame, with the entry's front and root byte. -/
structure Loc (m0 : MachineData) (q : BitVec 64) (len F R : Nat) (m : MachineData) : Prop where
  ptr : WordAt m.dmem (fr 192 m0 + BitVec.ofNat 64 80) 8 q.toNat
  len : WordAt m.dmem (fr 192 m0 + BitVec.ofNat 64 88) 8 len
  front : WordAt m.dmem (fr 192 m0 + BitVec.ofNat 64 136) 1 F
  root : WordAt m.dmem (fr 192 m0 + BitVec.ofNat 64 138) 1 R
  front0 : WordAt m0.dmem (reg m0 .rdi + 56#64) 1 F
  root0 : WordAt m0.dmem (reg m0 .rdi + 58#64) 1 R

/-- **A loop's state.** -/
structure Lp (S : Nat) (p : BitVec 64) (n F R : Nat) (m0 : MachineData) (q : BitVec 64) (len : Nat) (m : MachineData) :
    Prop extends St S p n m0 q len m where
  loc : Loc m0 q len F R m
  r15 : reg m .r15 = fr 192 m0 + 8#64
  r12 : reg m .r12 = fr 192 m0 + 80#64

end

public section

section
variable {S S0 : Nat} {p q : BitVec 64} {n len F R : Nat} {m0 m : MachineData}

theorem fn0 (h : StackOk m0 S) (hS : 192 ≤ S) : Fn S 192 192 NoG [] m0 :=
  ⟨h, hS, Nat.le_refl _, fun _ h ↦ (nomatch h), fun _ hp ↦ hp.elim⟩

theorem fn (h : StackOk m0 S) (hS : 192 ≤ S) : Fn S 192 144 NoG rs m0 := (fn0 h hS).re (by decide) (by decide)

/-- The bytes of a part of the path. -/
theorem Part.off (h : Part m0 p n q len) (hP : Off S m0 p n) : Off S m0 q len := by
  obtain ⟨i, rfl, hi, -⟩ := h
  by_cases h0 : len = 0
  · subst h0
    exact ⟨fun _ hi ↦ absurd hi (Nat.not_lt_zero _), Nat.le_of_lt (BitVec.isLt _), fun _ hi ↦ absurd hi
      (Nat.not_lt_zero _)⟩
  · exact hP.part hi (Nat.pos_of_ne_zero h0)

/-- The part without its last component. -/
theorem Part.cut (h : Part m0 p n q len) (hl : Loc m0 q len F R m) (hR : R ≤ 1) {c z t : Nat}
    (hz : LastComp len (lbe F R len (bts m0.dmem q)) (bts m0.dmem q) c z t) : Part m0 p n q (len - z) := by
  obtain ⟨i, h1, h2, h3, -⟩ := h
  refine ⟨i, h1, by omega, h3, fun h0 hs _ ↦ ?_⟩
  subst h0
  obtain rfl : q = p := h1.trans (BitVec.add_zero _)
  exact hz.edge (lbe_le _ _ _ _) (lbe_ascii hR fun h4 ↦ hs (h4 ▸ hl.root0))

/-- The part without its first bytes. -/
theorem Part.skip (h : Part m0 p n q len) (hf : Past m0) {k : Nat} (h0 : 0 < k) (hk : k ≤ len) :
    Part m0 p n (q + BitVec.ofNat 64 k) (len - k) := by
  obtain ⟨i, rfl, h2, -⟩ := h
  exact ⟨i + k, addr_add _ _ _, by omega, .inr hf, fun h ↦ absurd h (by omega)⟩

/-- The registers of the body, as the walks name them. -/
theorem St.regs [Kraken.Labels] (h : St S p n m0 q len m) {E : Env} {Rs : List (BitVec 64 × Nat)}
    (hE : EnvOf E m (regsOf 192 m0 [] Rs)) : AllOf (fun v : Reg64 × Sym ↦ m.regs.get64 v.1 = v.2.eval E) body :=
  ⟨h.rsp.trans (hE.ptr (r := 0) (o := 8) rfl rfl).symm, h.rbp.trans (hE.ptr (r := 0) (o := 184) rfl rfl).symm, trivial⟩

theorem Lp.regs [Kraken.Labels] (h : Lp S p n F R m0 q len m) {E : Env} {Rs : List (BitVec 64 × Nat)}
    (hE : EnvOf E m (regsOf 192 m0 [] Rs)) : AllOf (fun v : Reg64 × Sym ↦ m.regs.get64 v.1 = v.2.eval E) loop :=
  ⟨h.rsp.trans (hE.ptr (r := 0) (o := 8) rfl rfl).symm, h.rbp.trans (hE.ptr (r := 0) (o := 184) rfl rfl).symm,
    h.r15.trans (hE.ptr (r := 0) (o := 8) rfl rfl).symm, h.r12.trans (hE.ptr (r := 0) (o := 80) rfl rfl).symm, trivial⟩

/-- The body's state at a leaf that keeps its registers. -/
theorem St.leaf [Kraken.Labels] (h : St S p n m0 q len m) {E : Env} {Rs : List (BitVec 64 × Nat)}
    (hE : EnvOf E m (regsOf 192 m0 [] Rs)) {L : SState} {m1 : MachineData} (hm : Match E L m1)
    (h1 : In S 192 NoG rs kp m0 m1) (q1 : L.reg .rsp = some (.ptr 0 8)) (q2 : L.reg .rbp = some (.ptr 0 184))
    (q3 : L.reg .r14 = some (.reg .r14)) (q4 : L.reg .rbx = some (.reg .rbx)) : St S p n m0 q len m1 where
  i := h1
  rsp := (hm.regs .rsp _ q1).trans (hE.ptr (r := 0) (o := 8) rfl rfl)
  rbp := (hm.regs .rbp _ q2).trans (hE.ptr (r := 0) (o := 184) rfl rfl)
  r14 := (hE.keepR hm q3).trans h.r14
  rbx := hE.keepN hm q4 h.rbx
  part := h.part

/-- The copy at a leaf that does not write it. -/
theorem Loc.leaf [Kraken.Labels] (h : Loc m0 q len F R m) {E : Env} {Os Rs : List (BitVec 64 × Nat)}
    (hE : EnvOf E m (regsOf 192 m0 Os Rs)) {L : SState} {m1 : MachineData} (hm : Match E L m1)
    (hw : ((List.range 59).all fun i ↦ findWrite 0 (80 + i) L.mem == none) = true) : Loc m0 q len F R m1 := by
  have hn : ∀ o k, 80 ≤ o → o + k ≤ 139 → ∀ i < k, findWrite 0 (o + i) L.mem = none := fun o k h1 h2 i hi ↦ by
    have h3 := beq_iff_eq.mp (List.all_eq_true.mp hw (o + i - 80) (List.mem_range.mpr (by omega)))
    rwa [show 80 + (o + i - 80) = o + i by omega] at h3
  exact ⟨hE.wordKeep hm (r := 0) rfl (by decide) (hn 80 8 (by decide) (by decide)) h.ptr,
    hE.wordKeep hm (r := 0) rfl (by decide) (hn 88 8 (by decide) (by decide)) h.len,
    hE.wordKeep hm (r := 0) rfl (by decide) (hn 136 1 (by decide) (by decide)) h.front,
    hE.wordKeep hm (r := 0) rfl (by decide) (hn 138 1 (by decide) (by decide)) h.root, h.front0, h.root0⟩

/-- The copy at a leaf that writes its length. -/
theorem Loc.cut [Kraken.Labels] (h : Loc m0 q len F R m) {E : Env} {Os Rs : List (BitVec 64 × Nat)}
    (hE : EnvOf E m (regsOf 192 m0 Os Rs)) {L : SState} {m1 : MachineData} (hm : Match E L m1) {v : Sym} {k : Nat}
    (hw : ((List.range 51).all fun i ↦ i < 8 || findWrite 0 (80 + 8 + i) L.mem == none) = true)
    (hp : ∀ i < 8, findWrite 0 (80 + i) L.mem = none) (hv : ∀ i < 8, findWrite 0 (88 + i) L.mem = some (v, i))
    (hk : (v.eval E).toNat = k) : Loc m0 q k F R m1 := by
  have hn : ∀ o k, 96 ≤ o → o + k ≤ 139 → ∀ i < k, findWrite 0 (o + i) L.mem = none := fun o k h1 h2 i hi ↦ by
    have h3 := List.all_eq_true.mp hw (o + i - 88) (List.mem_range.mpr (by omega))
    simp only [Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at h3
    have h4 := h3.resolve_left (by omega)
    rwa [show 80 + 8 + (o + i - 88) = o + i by omega] at h4
  have h1 := word_written hm (r := 0) (o := 88) (n := 8) (b := fr 192 m0) (sz := 200) (hE.at_ rfl) (by decide) hv
    (Nat.lt_of_lt_of_eq (BitVec.isLt _) (by decide))
  rw [hk] at h1
  exact ⟨hE.wordKeep hm (r := 0) rfl (by decide) hp h.ptr, h1,
    hE.wordKeep hm (r := 0) rfl (by decide) (hn 136 1 (by decide) (by decide)) h.front,
    hE.wordKeep hm (r := 0) rfl (by decide) (hn 138 1 (by decide) (by decide)) h.root, h.front0, h.root0⟩

end

section
variable [Host] {S S0 k : Nat} {p q : BitVec 64} {n len F R : Nat} {m0 : MachineData}

/-- **The return**, the part of the path that is left. -/
theorem at128 (hp : NativeRustcX64.Placed code k) (hs : StackOk m0 S) (hS : 192 ≤ S) {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + 128)) (h : St S p n m0 q len st.data) :
    Eventually (step1 Host.exe) (Goal S p n m0) st := by
  refine h.i.walk hp (fn hs hS) [] [] (fun _ hr ↦ nomatch hr) .nil (fun _ hr ↦ nomatch hr) w128 0 [] (by decide)
    ⟨rfl, trivial⟩ rfl hpc (fun E hE ↦ h.regs hE) (fun _ _ ↦ trivial) (fun _ _ _ hw ↦ nomatch hw)
    (fun _ _ _ hq ↦ absurd hq inLim_nil) fun lf hlf E st1 hE ⟨hm, hc, hpc1⟩ h1 _ ↦ ?_
  rw [List.mem_singleton] at hlf
  subst hlf
  obtain ⟨h2, h3, h4⟩ := h.i.done (Os := []) (Rs := []) hE hm h1 (by decide) hpc1
  obtain ⟨i, h5, h6, h7, h8⟩ := h.part
  refine .done _ ⟨h2, h3, h4, i, i + len, by omega, h6, ?_, ?_, h7, fun h0 hs hj ↦ by
    subst h0
    rw [Nat.zero_add] at hj ⊢
    exact h8 rfl hs hj⟩
  · exact (((hm.regs .rax _ rfl).trans (hE.regv .r14)).trans h.r14).trans h5
  · rw [show reg st1.data .rdx = _ from (hm.regs .rdx _ rfl).trans (hE.regv .rbx)]
    exact h.rbx.trans (by omega)

/-- **The call of `parse_next_component_back`** on the copy, for a path longer than what does not count. -/
theorem parse_call (hC : ParseSpec S0) (hs : StackOk m0 S) (hS : 192 + S0 ≤ S) (hP : Off S m0 p n) (hR : R ≤ 1)
    {st : MachineState} {E : Env} {i : Nat} (h : In S 192 NoG rs kp m0 st.data) (hpt : Part m0 p n q len)
    (hl : Loc m0 q len F R st.data) (hsp : reg st.data .rsp = fr 192 m0) (hdi : reg st.data .rdi = fr 192 m0 + 8#64)
    (hsi : reg st.data .rsi = fr 192 m0 + 80#64) (hb : lbe F R len (bts m0.dmem q) < len)
    (hpc : Stop.Ok E k st (.call parseLabel i)) {Q : MachineState → Prop}
    (cont : ∀ st' c z t, st'.pc = Host.addrOf (k + i) → In S 192 NoG rs kp m0 st'.data →
      reg st'.data .rsp = fr 192 m0 + 8#64 → Saved st.data st'.data → Loc m0 q len F R st'.data →
      LastComp len (lbe F R len (bts m0.dmem q)) (bts m0.dmem q) c z t →
      WordAt st'.data.dmem (fr 192 m0 + BitVec.ofNat 64 8) 8 z →
      WordAt st'.data.dmem (fr 192 m0 + BitVec.ofNat 64 16) 1 t → Eventually (step1 Host.exe) Q st') :
    Eventually (step1 Host.exe) Q st := by
  have F' := fn hs (Nat.le_trans (Nat.le_add_right 192 S0) hS)
  have h0 : 0 < len := Nat.lt_of_le_of_lt (Nat.zero_le _) hb
  have hq := hpt.off hP
  have hbyte : ∀ j < len, bts st.data.dmem q j = bts m0.dmem q j := fun j hj ↦ by
    unfold bts bt
    rw [h.get F' hq hj not_false]
  have hout := h.frameOff F' hsp hS (o := 8) (n := 32) (by decide) (by decide) (by decide)
  have hself := h.frameOff F' hsp hS (o := 80) (n := 59) (by decide) (by decide) (by decide)
  have e8 : fr 192 m0 + BitVec.ofNat 64 8 = reg st.data .rdi := hdi.symm
  have e80 : fr 192 m0 + BitVec.ofNat 64 80 = reg st.data .rsi := hsi.symm
  have n8 := F'.at_ (o := 8) (by decide)
  have n80 := F'.at_ (o := 80) (by decide)
  have hpre : ParsePre S0 q len F R st.data := by
    refine ⟨h.stack F' hsp hS, h.df, e8 ▸ hout, e80 ▸ hself, h.off F' hsp hS hq, ?_, ?_, ?_, hR, ?_⟩
    · rw [← e8, ← e80]
      unfold Apart
      rw [n8, n80]
      omega
    · refine apart_of_off (by decide) h0 (e8 ▸ hout).2.1 hq.2.1 fun j hj hin ↦ ?_
      obtain ⟨j', hj', he⟩ := inRange_off hin
      refine hq.2.2 j' hj' (he ▸ ?_)
      rw [← e8, addr_add, scratchRet_iff hs.1 hs.2.1, F'.at_ (by omega)]
      have h1 := hs.1
      omega
    · refine ⟨e80 ▸ hl.ptr, ?_, ?_, ?_⟩ <;> rw [← e80]
      · show WordAt _ (fr 192 m0 + BitVec.ofNat 64 80 + BitVec.ofNat 64 8) 8 len
        rw [addr_add]
        exact hl.len
      · show WordAt _ (fr 192 m0 + BitVec.ofNat 64 80 + BitVec.ofNat 64 56) 1 F
        rw [addr_add]
        exact hl.front
      · show WordAt _ (fr 192 m0 + BitVec.ofNat 64 80 + BitVec.ofNat 64 58) 1 R
        rw [addr_add]
        exact hl.root
    · rw [lbe_congr hbyte]
      exact hb
  refine Eventually.bind (Spec.apply (hC q len F R) hpc.1 hpre) fun st' ⟨h1, h2, h3, c, z, t, h4, h5, h6⟩ ↦ ?_
  have hG : ∀ v, InRange (reg st.data .rdi) 32 v →
      (rspOf m0).toNat - 192 + 8 ≤ v.toNat ∧ v.toNat < (rspOf m0).toNat - 192 + 40 := fun v hv ↦ by
    rw [Sym.inRange_iff (e8 ▸ hout).2.1, ← e8, n8] at hv
    omega
  have hrs : (rspOf st.data).toNat = (rspOf m0).toNat - 192 := (congrArg BitVec.toNat hsp).trans F'.fr_toNat
  have hsame := h3.same
  have keep : ∀ {o j v : Nat}, 80 ≤ o → o + j ≤ 139 → WordAt st.data.dmem (fr 192 m0 + BitVec.ofNat 64 o) j v →
      WordAt st'.data.dmem (fr 192 m0 + BitVec.ofNat 64 o) j v := fun {o j v} h7 h8 hw ↦ by
    have h9 := F'.at_ (o := o) (by omega)
    have h10 := hs.1
    have h11 := hs.2.1
    refine word_kept hsame (by omega) (fun v hv ↦ .inl ?_) hw
    rcases hv with hv | hv
    · rw [scratch_iff (by omega)] at hv
      omega
    · have := hG v hv
      omega
  have hlast : LastComp len (lbe F R len (bts m0.dmem q)) (bts m0.dmem q) c z t := by
    rw [lbe_congr hbyte] at h4
    exact h4.congr hbyte
  refine cont st' c z t (h1.trans hpc.2) (h.call F' hsp hS h3 (fun v hv ↦ .inl ?_) (fun _ h ↦ nomatch h))
    (h2.trans (congrArg (· + 8#64) hsp)) h3.saved
    ⟨keep (by decide) (by decide) hl.ptr, keep (by decide) (by decide) hl.len, keep (by decide) (by decide) hl.front,
      keep (by decide) (by decide) hl.root, hl.front0, hl.root0⟩ hlast (e8 ▸ h5) ?_
  · have := hG v hv
    unfold Low
    omega
  · rw [show fr 192 m0 + BitVec.ofNat 64 16 = reg st.data .rdi + 8#64 by
      rw [← e8, show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, addr_add]]
    exact h6

/-- **The loop of a path with a root before its front.** -/
theorem at88 (hp : NativeRustcX64.Placed code k) (hC : ParseSpec S0) (hs : StackOk m0 S) (hS : 192 + S0 ≤ S) (hP : Off S m0 p n)
    (hR : R ≤ 1) (hl : ∀ len, lbe F R len (bts m0.dmem q) = 1) (len : Nat) : ∀ st : MachineState, 1 < len →
      st.pc = Host.addrOf (k + 88) → Lp S p n F R m0 q len st.data → (reg st.data .r13).toNat = 1 →
      Eventually (step1 Host.exe) (Goal S p n m0) st := by
  have hS' : 192 ≤ S := Nat.le_trans (Nat.le_add_right 192 S0) hS
  induction len using Nat.strongRecOn with
  | ind len ih =>
  intro st h0 hpc h h13
  have hb : lbe F R len (bts m0.dmem q) < len := by rw [hl]; exact h0
  refine h.i.walk hp (fn hs hS') [] [] (fun _ hr ↦ nomatch hr) .nil (fun _ hr ↦ nomatch hr) w88 93 [] (by decide)
    ⟨rfl, trivial⟩ rfl hpc (fun E hE ↦ h.regs hE) (fun _ _ ↦ trivial) (fun _ _ _ hw ↦ nomatch hw)
    (fun _ _ _ hq ↦ absurd hq inLim_nil) fun lf hlf E st1 hE ⟨hm, hc, hpc1⟩ h1 _ ↦ ?_
  rw [List.mem_singleton] at hlf
  subst hlf
  refine parse_call hC hs hS hP hR h1 h.part (h.loc.leaf hE hm (by decide)) (hE.ptrR hm (r := 0) rfl rfl)
    ((hm.regs .rdi _ rfl).trans (hE.ptr (r := 0) (o := 8) rfl rfl))
    ((hm.regs .rsi _ rfl).trans (hE.ptr (r := 0) (o := 80) rfl rfl)) hb hpc1
      fun st2 c z t hpc2 h2 hsp2 hsv hl2 hz h5 h6 ↦ ?_
  have hL : Lp S p n F R m0 q len st2.data :=
    { i := h2
      rsp := hsp2
      rbp := (hsv.1 .rbp rfl).trans ((hm.regs .rbp _ rfl).trans (hE.ptr (r := 0) (o := 184) rfl rfl))
      r14 := (hsv.1 .r14 rfl).trans ((hE.keepR hm rfl).trans h.r14)
      rbx := (congrArg BitVec.toNat (hsv.1 .rbx rfl)).trans (hE.keepN hm rfl h.rbx)
      part := h.part
      loc := hl2
      r15 := (hsv.1 .r15 rfl).trans ((hm.regs .r15 _ rfl).trans (hE.ptr (r := 0) (o := 8) rfl rfl))
      r12 := (hsv.1 .r12 rfl).trans ((hm.regs .r12 _ rfl).trans (hE.ptr (r := 0) (o := 80) rfl rfl)) }
  have h132 : (reg st2.data .r13).toNat = 1 :=
    (congrArg BitVec.toNat (hsv.1 .r13 rfl)).trans (hE.keepN hm rfl h13)
  clear hm hc hE
  have hsize := hz.size
  refine h2.walk hp (fn hs hS') [] [] (fun _ hr ↦ nomatch hr) .nil (fun _ hr ↦ nomatch hr) w93 0 [] (by decide)
    ⟨rfl, trivial⟩ rfl hpc2 (fun E hE ↦ hL.regs hE) (fun _ _ ↦ trivial) (fun _ _ _ hw ↦ nomatch hw)
    (fun _ _ _ hq ↦ absurd hq inLim_nil) fun lf hlf E st3 hE ⟨hm, hc, hpc3⟩ h3 _ ↦ ?_
  have ht : t < 256 := by rw [← h6.2]; exact wordOf_lt_pow _ _ 1
  have hz64 : z < 2 ^ 64 := by rw [← h5.2]; exact Nat.lt_of_lt_of_eq (wordOf_lt_pow _ _ 8) (by decide)
  have vt : ((Sym.load 0 16 1).eval E).toNat = t := hE.loadN (r := 0) rfl h6 (Nat.lt_trans ht (by decide))
  have vz : ((Sym.load 0 8 8).eval E).toNat = z := hE.loadN (r := 0) rfl h5 hz64
  have vb : ((Sym.reg .rbx).eval E).toNat = len := hE.regN hL.rbx
  have v13 : ((Sym.reg .r13).eval E).toNat = 1 := hE.regN h132
  have vd : ((Sym.bin .sub .W64 (.reg .rbx) (.load 0 8 8)).eval E).toNat = len - z := sub_val vb vz (by omega)
  have e0 := ne_val (env := E) (w := .W8) (b := .lit 18446744073709551615) (w8 vt ht) (lit8 (x := 255) (by decide)
    (by decide))
  have e1 := ult_val (env := E) (w := .W64) (w64 vb) (w64 vz)
  have e2 := above_val (env := E) (w := .W64) (w64 vd) (w64 v13)
  have hS3 : ∀ L : SState, Match E L st3.data → L.reg .rsp = some (.ptr 0 8) → L.reg .rbp = some (.ptr 0 184) →
      L.reg .r14 = some (.reg .r14) → L.reg .rbx = some (.bin .sub .W64 (.reg .rbx) (.load 0 8 8)) →
      St S p n m0 q (len - z) st3.data := fun L hm q1 q2 q3 q4 ↦
    { i := h3
      rsp := (hm.regs .rsp _ q1).trans (hE.ptr (r := 0) (o := 8) rfl rfl)
      rbp := (hm.regs .rbp _ q2).trans (hE.ptr (r := 0) (o := 184) rfl rfl)
      r14 := (hE.keepR hm q3).trans hL.r14
      rbx := by rw [show reg st3.data .rbx = _ from hm.regs .rbx _ q4]; exact vd
      part := h.part.cut hl2 hR hz }
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hlf
  rcases hlf with rfl | rfl | rfl | rfl
  · -- A component.
    exact at128 hp hs hS' hpc3 (hL.toSt.leaf hE hm h3 rfl rfl rfl rfl)
  · -- The slice check holds.
    have h7 := of_decide_eq_true (e1.symm.trans hc.1)
    omega
  · -- None: once more.
    have h7 := of_decide_eq_true (e2.symm.trans hc.1)
    have h8 := Classical.not_not.mp (of_decide_eq_false (e0.symm.trans hc.2.2.1))
    subst h8
    have h9 := hz.pos hb
    exact ih (len - z) (by omega) st3 h7 hpc3
      { hS3 _ hm rfl rfl rfl rfl with
        loc := hl2.cut hE hm (v := .bin .sub .W64 (.reg .rbx) (.load 0 8 8)) (by decide) (by decide) (by decide) vd
        r15 := (hm.regs .r15 _ rfl).trans (hE.ptr (r := 0) (o := 8) rfl rfl)
        r12 := (hm.regs .r12 _ rfl).trans (hE.ptr (r := 0) (o := 80) rfl rfl) }
      (hE.keepN hm rfl h132)
  · exact at128 hp hs hS' hpc3 (hS3 _ hm rfl rfl rfl rfl)

/-- **The loop of a path whose front is past the root.** -/
theorem at109 (hp : NativeRustcX64.Placed code k) (hC : ParseSpec S0) (hs : StackOk m0 S) (hS : 192 + S0 ≤ S) (hP : Off S m0 p n)
    (hR : R ≤ 1) (hl : ∀ len, lbe F R len (bts m0.dmem q) = 0) (len : Nat) : ∀ st : MachineState, 0 < len →
      st.pc = Host.addrOf (k + 109) → Lp S p n F R m0 q len st.data → (reg st.data .r13).toNat = 0 →
      Eventually (step1 Host.exe) (Goal S p n m0) st := by
  have hS' : 192 ≤ S := Nat.le_trans (Nat.le_add_right 192 S0) hS
  induction len using Nat.strongRecOn with
  | ind len ih =>
  intro st h0 hpc h h13
  have hb : lbe F R len (bts m0.dmem q) < len := by rw [hl]; exact h0
  refine h.i.walk hp (fn hs hS') [] [] (fun _ hr ↦ nomatch hr) .nil (fun _ hr ↦ nomatch hr) w109 114 [] (by decide)
    ⟨rfl, trivial⟩ rfl hpc (fun E hE ↦ h.regs hE) (fun _ _ ↦ trivial) (fun _ _ _ hw ↦ nomatch hw)
    (fun _ _ _ hq ↦ absurd hq inLim_nil) fun lf hlf E st1 hE ⟨hm, hc, hpc1⟩ h1 _ ↦ ?_
  rw [List.mem_singleton] at hlf
  subst hlf
  refine parse_call hC hs hS hP hR h1 h.part (h.loc.leaf hE hm (by decide)) (hE.ptrR hm (r := 0) rfl rfl)
    ((hm.regs .rdi _ rfl).trans (hE.ptr (r := 0) (o := 8) rfl rfl))
    ((hm.regs .rsi _ rfl).trans (hE.ptr (r := 0) (o := 80) rfl rfl)) hb hpc1
      fun st2 c z t hpc2 h2 hsp2 hsv hl2 hz h5 h6 ↦ ?_
  have hL : Lp S p n F R m0 q len st2.data :=
    { i := h2
      rsp := hsp2
      rbp := (hsv.1 .rbp rfl).trans ((hm.regs .rbp _ rfl).trans (hE.ptr (r := 0) (o := 184) rfl rfl))
      r14 := (hsv.1 .r14 rfl).trans ((hE.keepR hm rfl).trans h.r14)
      rbx := (congrArg BitVec.toNat (hsv.1 .rbx rfl)).trans (hE.keepN hm rfl h.rbx)
      part := h.part
      loc := hl2
      r15 := (hsv.1 .r15 rfl).trans ((hm.regs .r15 _ rfl).trans (hE.ptr (r := 0) (o := 8) rfl rfl))
      r12 := (hsv.1 .r12 rfl).trans ((hm.regs .r12 _ rfl).trans (hE.ptr (r := 0) (o := 80) rfl rfl)) }
  have h132 : (reg st2.data .r13).toNat = 0 :=
    (congrArg BitVec.toNat (hsv.1 .r13 rfl)).trans (hE.keepN hm rfl h13)
  clear hm hc hE
  have hsize := hz.size
  refine h2.walk hp (fn hs hS') [] [] (fun _ hr ↦ nomatch hr) .nil (fun _ hr ↦ nomatch hr) w114 0 [] (by decide)
    ⟨rfl, trivial⟩ rfl hpc2 (fun E hE ↦ hL.regs hE) (fun _ _ ↦ trivial) (fun _ _ _ hw ↦ nomatch hw)
    (fun _ _ _ hq ↦ absurd hq inLim_nil) fun lf hlf E st3 hE ⟨hm, hc, hpc3⟩ h3 _ ↦ ?_
  have ht : t < 256 := by rw [← h6.2]; exact wordOf_lt_pow _ _ 1
  have hz64 : z < 2 ^ 64 := by rw [← h5.2]; exact Nat.lt_of_lt_of_eq (wordOf_lt_pow _ _ 8) (by decide)
  have vt : ((Sym.load 0 16 1).eval E).toNat = t := hE.loadN (r := 0) rfl h6 (Nat.lt_trans ht (by decide))
  have vz : ((Sym.load 0 8 8).eval E).toNat = z := hE.loadN (r := 0) rfl h5 hz64
  have vb : ((Sym.reg .rbx).eval E).toNat = len := hE.regN hL.rbx
  have v13 : ((Sym.reg .r13).eval E).toNat = 0 := hE.regN h132
  have vd : ((Sym.bin .sub .W64 (.reg .rbx) (.load 0 8 8)).eval E).toNat = len - z := sub_val vb vz (by omega)
  have e0 := ne_val (env := E) (w := .W8) (b := .lit 18446744073709551615) (w8 vt ht) (lit8 (x := 255) (by decide)
    (by decide))
  have e1 := ult_val (env := E) (w := .W64) (w64 vb) (w64 vz)
  have e2 := above_val (env := E) (w := .W64) (w64 vd) (w64 v13)
  have hS3 : ∀ L : SState, Match E L st3.data → L.reg .rsp = some (.ptr 0 8) → L.reg .rbp = some (.ptr 0 184) →
      L.reg .r14 = some (.reg .r14) → L.reg .rbx = some (.bin .sub .W64 (.reg .rbx) (.load 0 8 8)) →
      St S p n m0 q (len - z) st3.data := fun L hm q1 q2 q3 q4 ↦
    { i := h3
      rsp := (hm.regs .rsp _ q1).trans (hE.ptr (r := 0) (o := 8) rfl rfl)
      rbp := (hm.regs .rbp _ q2).trans (hE.ptr (r := 0) (o := 184) rfl rfl)
      r14 := (hE.keepR hm q3).trans hL.r14
      rbx := by rw [show reg st3.data .rbx = _ from hm.regs .rbx _ q4]; exact vd
      part := h.part.cut hl2 hR hz }
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hlf
  rcases hlf with rfl | rfl | rfl | rfl
  · -- A component.
    exact at128 hp hs hS' hpc3 (hL.toSt.leaf hE hm h3 rfl rfl rfl rfl)
  · -- The slice check holds.
    have h7 := of_decide_eq_true (e1.symm.trans hc.1)
    omega
  · -- None: once more.
    have h7 := of_decide_eq_true (e2.symm.trans hc.1)
    have h8 := Classical.not_not.mp (of_decide_eq_false (e0.symm.trans hc.2.2.1))
    subst h8
    have h9 := hz.pos hb
    exact ih (len - z) (by omega) st3 h7 hpc3
      { hS3 _ hm rfl rfl rfl rfl with
        loc := hl2.cut hE hm (v := .bin .sub .W64 (.reg .rbx) (.load 0 8 8)) (by decide) (by decide) (by decide) vd
        r15 := (hm.regs .r15 _ rfl).trans (hE.ptr (r := 0) (o := 8) rfl rfl)
        r12 := (hm.regs .r12 _ rfl).trans (hE.ptr (r := 0) (o := 80) rfl rfl) }
      (hE.keepN hm rfl h132)
  · exact at128 hp hs hS' hpc3 (hS3 _ hm rfl rfl rfl rfl)

/-! ### The loop of a path without a root -/

/-- **The call and its answer**, `IH` the loop for a shorter path. -/
theorem at175 (hp : NativeRustcX64.Placed code k) (hC : ParseSpec S0) (hs : StackOk m0 S) (hS : 192 + S0 ≤ S) (hP : Off S m0 p n)
    (hb : lbe F 0 len (bts m0.dmem q) < len)
    (IH : ∀ len' < len, ∀ st : MachineState, 0 < len' → st.pc = Host.addrOf (k + 147) →
      Lp S p n F 0 m0 q len' st.data → Eventually (step1 Host.exe) (Goal S p n m0) st)
    (IH0 : ∀ st : MachineState, st.pc = Host.addrOf (k + 172) → St S p n m0 q 0 st.data →
      (reg st.data .rax).toNat = 0 → Eventually (step1 Host.exe) (Goal S p n m0) st)
    {st : MachineState} (hpc : st.pc = Host.addrOf (k + 175)) (h : Lp S p n F 0 m0 q len st.data) :
    Eventually (step1 Host.exe) (Goal S p n m0) st := by
  have hS' : 192 ≤ S := Nat.le_trans (Nat.le_add_right 192 S0) hS
  refine h.i.walk hp (fn hs hS') [] [] (fun _ hr ↦ nomatch hr) .nil (fun _ hr ↦ nomatch hr) w175 180 [] (by decide)
    ⟨rfl, trivial⟩ rfl hpc (fun E hE ↦ h.regs hE) (fun _ _ ↦ trivial) (fun _ _ _ hw ↦ nomatch hw)
    (fun _ _ _ hq ↦ absurd hq inLim_nil) fun lf hlf E st1 hE ⟨hm, hc, hpc1⟩ h1 _ ↦ ?_
  rw [List.mem_singleton] at hlf
  subst hlf
  refine parse_call hC hs hS hP (Nat.zero_le 1) h1 h.part (h.loc.leaf hE hm (by decide)) (hE.ptrR hm (r := 0) rfl rfl)
    ((hm.regs .rdi _ rfl).trans (hE.ptr (r := 0) (o := 8) rfl rfl))
    ((hm.regs .rsi _ rfl).trans (hE.ptr (r := 0) (o := 80) rfl rfl)) hb hpc1
      fun st2 c z t hpc2 h2 hsp2 hsv hl2 hz h5 h6 ↦ ?_
  have hL : Lp S p n F 0 m0 q len st2.data :=
    { i := h2
      rsp := hsp2
      rbp := (hsv.1 .rbp rfl).trans ((hm.regs .rbp _ rfl).trans (hE.ptr (r := 0) (o := 184) rfl rfl))
      r14 := (hsv.1 .r14 rfl).trans ((hE.keepR hm rfl).trans h.r14)
      rbx := (congrArg BitVec.toNat (hsv.1 .rbx rfl)).trans (hE.keepN hm rfl h.rbx)
      part := h.part
      loc := hl2
      r15 := (hsv.1 .r15 rfl).trans ((hm.regs .r15 _ rfl).trans (hE.ptr (r := 0) (o := 8) rfl rfl))
      r12 := (hsv.1 .r12 rfl).trans ((hm.regs .r12 _ rfl).trans (hE.ptr (r := 0) (o := 80) rfl rfl)) }
  clear hm hc hE
  have hsize := hz.size
  refine h2.walk hp (fn hs hS') [] [] (fun _ hr ↦ nomatch hr) .nil (fun _ hr ↦ nomatch hr) w180 0 [] (by decide)
    ⟨rfl, trivial⟩ rfl hpc2 (fun E hE ↦ hL.regs hE) (fun _ _ ↦ trivial) (fun _ _ _ hw ↦ nomatch hw)
    (fun _ _ _ hq ↦ absurd hq inLim_nil) fun lf hlf E st3 hE ⟨hm, hc, hpc3⟩ h3 _ ↦ ?_
  have ht : t < 256 := by rw [← h6.2]; exact wordOf_lt_pow _ _ 1
  have hz64 : z < 2 ^ 64 := by rw [← h5.2]; exact Nat.lt_of_lt_of_eq (wordOf_lt_pow _ _ 8) (by decide)
  have vt : ((Sym.load 0 16 1).eval E).toNat = t := hE.loadN (r := 0) rfl h6 (Nat.lt_trans ht (by decide))
  have vz : ((Sym.load 0 8 8).eval E).toNat = z := hE.loadN (r := 0) rfl h5 hz64
  have vb : ((Sym.reg .rbx).eval E).toNat = len := hE.regN hL.rbx
  have vd : ((Sym.bin .sub .W64 (.reg .rbx) (.load 0 8 8)).eval E).toNat = len - z := sub_val vb vz (by omega)
  have e0 := ne_val (env := E) (w := .W8) (b := .lit 18446744073709551615) (w8 vt ht) (lit8 (x := 255) (by decide)
    (by decide))
  have e1 := ult_val (env := E) (w := .W64) (w64 vb) (w64 vz)
  have e2 := ne_val (env := E) (w := .W64) (b := .lit 0) (w64 (and_self_toNat vd)) (w64 (lit_toNat (by decide)))
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hlf
  have hS3 : ∀ L : SState, Match E L st3.data → L.reg .rsp = some (.ptr 0 8) → L.reg .rbp = some (.ptr 0 184) →
      L.reg .r14 = some (.reg .r14) → L.reg .rbx = some (.bin .sub .W64 (.reg .rbx) (.load 0 8 8)) →
      St S p n m0 q (len - z) st3.data := fun L hm q1 q2 q3 q4 ↦
    { i := h3
      rsp := (hm.regs .rsp _ q1).trans (hE.ptr (r := 0) (o := 8) rfl rfl)
      rbp := (hm.regs .rbp _ q2).trans (hE.ptr (r := 0) (o := 184) rfl rfl)
      r14 := (hE.keepR hm q3).trans hL.r14
      rbx := by rw [show reg st3.data .rbx = _ from hm.regs .rbx _ q4]; exact vd
      part := h.part.cut hl2 (Nat.zero_le 1) hz }
  rcases hlf with rfl | rfl | rfl | rfl
  · exact at128 hp hs hS' hpc3 (hL.toSt.leaf hE hm h3 rfl rfl rfl rfl)
  · have h7 := of_decide_eq_true (e1.symm.trans hc.1)
    omega
  · have h7 := of_decide_eq_true (e2.symm.trans hc.1)
    have h8 := Classical.not_not.mp (of_decide_eq_false (e0.symm.trans hc.2.2.1))
    subst h8
    have h9 := hz.pos hb
    exact IH (len - z) (by omega) st3 (by omega) hpc3
      { hS3 _ hm rfl rfl rfl rfl with
        loc := hl2.cut hE hm (v := .bin .sub .W64 (.reg .rbx) (.load 0 8 8)) (by decide) (by decide) (by decide) vd
        r15 := (hm.regs .r15 _ rfl).trans (hE.ptr (r := 0) (o := 8) rfl rfl)
        r12 := (hm.regs .r12 _ rfl).trans (hE.ptr (r := 0) (o := 80) rfl rfl) }
  · have h7 := Classical.not_not.mp (of_decide_eq_false (e2.symm.trans hc.1))
    have h8 := hS3 _ hm rfl rfl rfl rfl
    rw [h7] at h8
    refine IH0 st3 hpc3 h8 ?_
    rw [show reg st3.data .rax = _ from hm.regs .rax _ rfl, vd, h7]

/-- The end of the loop on an empty path. -/
theorem at172_empty (hp : NativeRustcX64.Placed code k) (hs : StackOk m0 S) (hS : 192 ≤ S) (st : MachineState)
    (hpc : st.pc = Host.addrOf (k + 172)) (h : St S p n m0 q 0 st.data) (hax : (reg st.data .rax).toNat = 0) :
    Eventually (step1 Host.exe) (Goal S p n m0) st := by
  refine h.i.walk hp (fn hs hS) [] [] (fun _ hr ↦ nomatch hr) .nil (fun _ hr ↦ nomatch hr) w172 0 [] (by decide)
    ⟨rfl, trivial⟩ rfl hpc (fun E hE ↦ h.regs hE) (fun _ _ ↦ trivial) (fun _ _ _ hw ↦ nomatch hw)
    (fun _ _ _ hq ↦ absurd hq inLim_nil) fun lf hlf E st1 hE ⟨hm, hc, hpc1⟩ h1 _ ↦ ?_
  have e0 := be_val (env := E) (w := .W64) (a := .reg .rbx) (b := .reg .rax) (w64 (hE.regN h.rbx))
    (w64 (hE.regN hax))
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hlf
  rcases hlf with rfl | rfl
  · exact at128 hp hs hS hpc1 (h.leaf hE hm h1 rfl rfl rfl rfl)
  · exact absurd (Nat.le_refl 0) (of_decide_eq_false (e0.symm.trans hc.1))

/-- **The loop**: the test of a first `.`, then the call. -/
theorem at147 (hp : NativeRustcX64.Placed code k) (hC : ParseSpec S0) (hs : StackOk m0 S) (hS : 192 + S0 ≤ S) (hP : Off S m0 p n)
    (hF : F < 2) (len : Nat) : ∀ st : MachineState, 0 < len → st.pc = Host.addrOf (k + 147) →
      Lp S p n F 0 m0 q len st.data → Eventually (step1 Host.exe) (Goal S p n m0) st := by
  have hS' : 192 ≤ S := Nat.le_trans (Nat.le_add_right 192 S0) hS
  induction len using Nat.strongRecOn with
  | ind len ih =>
  intro st h0 hpc h
  obtain ⟨i, hqi, hin, -⟩ := h.part
  have hq := h.part.off hP
  -- The call, from a leaf that keeps the loop's state.
  have call : ∀ st1 : MachineState, st1.pc = Host.addrOf (k + 175) → Lp S p n F 0 m0 q len st1.data →
      lbe F 0 len (bts m0.dmem q) < len → Eventually (step1 Host.exe) (Goal S p n m0) st1 := fun st1 hpc1 h1 hb ↦
    at175 hp hC hs hS hP hb ih (at172_empty hp hs hS') hpc1 h1
  have leaf : ∀ {st st1 : MachineState} {E : Env} {Rs : List (BitVec 64 × Nat)} {L : SState},
      Lp S p n F 0 m0 q len st.data → EnvOf E st.data (regsOf 192 m0 [] Rs) → Match E L st1.data →
      In S 192 NoG rs kp m0 st1.data → L.reg .rsp = some (.ptr 0 8) → L.reg .rbp = some (.ptr 0 184) →
      reg st1.data .r14 = q → L.reg .rbx = some (.reg .rbx) → L.reg .r15 = some (.ptr 0 8) →
      L.reg .r12 = some (.ptr 0 80) →
      ((List.range 59).all fun i ↦ findWrite 0 (80 + i) L.mem == none) = true → Lp S p n F 0 m0 q len st1.data :=
    fun h hE hm h1 q1 q2 q3 q4 q5 q6 q7 ↦
      { i := h1
        rsp := (hm.regs .rsp _ q1).trans (hE.ptr (r := 0) (o := 8) rfl rfl)
        rbp := (hm.regs .rbp _ q2).trans (hE.ptr (r := 0) (o := 184) rfl rfl)
        r14 := q3
        rbx := hE.keepN hm q4 h.rbx
        part := h.part
        loc := h.loc.leaf hE hm q7
        r15 := (hm.regs .r15 _ q5).trans (hE.ptr (r := 0) (o := 8) rfl rfl)
        r12 := (hm.regs .r12 _ q6).trans (hE.ptr (r := 0) (o := 80) rfl rfl) }
  refine h.i.walk hp (fn hs hS') [] [] (fun _ hr ↦ nomatch hr) .nil (fun _ hr ↦ nomatch hr) w147 0 [] (by decide)
    ⟨rfl, trivial⟩ rfl hpc (fun E hE ↦ h.regs hE) (fun _ _ ↦ trivial) (fun _ _ _ hw ↦ nomatch hw)
    (fun _ _ _ hq ↦ absurd hq inLim_nil) fun lf hlf E st1 hE ⟨hm, hc, hpc1⟩ h1 _ ↦ ?_
  have e0 := ne_val (env := E) (w := .W64) (a := .reg .rbx) (b := .lit 1) (w64 (hE.regN h.rbx))
    (w64 (lit_toNat (by decide)))
  have hq0 : q + BitVec.ofNat 64 0 = q := BitVec.add_zero _
  have F' := fn hs hS'
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hlf
  rcases hlf with rfl | rfl
  · -- Two bytes or more.
    have h2 := of_decide_eq_true (e0.symm.trans hc.1)
    have hL := leaf h hE hm h1 rfl rfl ((hE.keepR hm rfl).trans h.r14) rfl rfl rfl (by decide)
    clear hm hc hE e0
    refine hL.i.walk hp F' [] [(q, 2)] (fun r hr ↦ ?_) .nil (fun _ hr ↦ nomatch hr) w159 0 [] (by decide)
      ⟨rfl, rfl, trivial⟩ rfl hpc1 (fun E hE ↦ ?_) (fun _ _ ↦ trivial) (fun _ _ _ hw ↦ nomatch hw)
      (fun _ _ _ hq ↦ absurd hq inLim_nil) fun lf hlf E st2 hE ⟨hm, hc, hpc2⟩ h3 _ ↦ ?_
    · simp only [List.nil_append, List.mem_singleton] at hr
      subst hr
      have := hq.part (o := 0) (k := 2) (by omega) (by decide)
      rw [hq0] at this
      exact ⟨this, Nat.two_pos⟩
    · obtain ⟨g1, g2, g3, g4, -⟩ := hL.regs hE
      exact ⟨g1, g2, g3, g4, hL.r14.trans (hE.ptr0 (r := 1) rfl).symm, trivial⟩
    have vb : ((Sym.reg .rbx).eval E).toNat = len := hE.regN hL.rbx
    have b0 := hL.i.pathByte F' hq (fun _ _ ↦ not_false) hE (r := 1) (i := 0) (o := 0) (sz := 2) (by rw [hq0]; rfl)
      (by omega)
    have b1 := hL.i.pathByte F' hq (fun _ _ ↦ not_false) hE (r := 1) (i := 0) (o := 1) (sz := 2) (by rw [hq0]; rfl)
      (by omega)
    have g0 := ne_val (env := E) (w := .W8) (b := .lit 46) (w8 b0 (bt_lt _ _)) (w8 (lit_toNat (by decide)) (by decide))
    have g1 := eq_val (env := E) (w := .W8) (b := .lit 47) (w8 b1 (bt_lt _ _)) (w8 (lit_toNat (by decide)) (by decide))
    have a1 := above_val (env := E) (w := .W64) (b := .lit 1) (w64 vb) (w64 (lit_toNat (by decide)))
    have a0 := above_val (env := E) (w := .W64) (b := .lit 0) (w64 vb) (w64 (lit_toNat (by decide)))
    have hr14 : ∀ L : SState, Match E L st2.data → L.reg .r14 = some (.ptr 1 0) → reg st2.data .r14 = q := fun L hm h ↦
      hE.ptrR hm (r := 1) rfl h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hlf
    rcases hlf with rfl | rfl | rfl | rfl | rfl
    · -- No first `.`: once more the bound check, at `172`.
      have h4 := of_decide_eq_true (g0.symm.trans hc.1)
      have hL2 := leaf hL hE hm h3 rfl rfl (hr14 _ hm rfl) rfl rfl rfl (by decide)
      have hax : (reg st2.data .rax).toNat = 0 := by
        rw [show reg st2.data .rax = _ from hm.regs .rax _ rfl]; exact lit_toNat (by decide)
      clear hm hc hE vb b0 b1 g0 g1 a1 a0 hr14
      refine hL2.i.walk hp F' [] [] (fun _ hr ↦ nomatch hr) .nil (fun _ hr ↦ nomatch hr) w172l 0 [] (by decide)
        ⟨rfl, trivial⟩ rfl hpc2 (fun E hE ↦ hL2.regs hE) (fun _ _ ↦ trivial) (fun _ _ _ hw ↦ nomatch hw)
        (fun _ _ _ hq ↦ absurd hq inLim_nil) fun lf hlf E st3 hE ⟨hm, hc, hpc3⟩ h5 _ ↦ ?_
      have e1 := be_val (env := E) (w := .W64) (a := .reg .rbx) (b := .reg .rax)
        (w64 (hE.regN hL2.rbx)) (w64 (hE.regN hax))
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hlf
      rcases hlf with rfl | rfl
      · have h6 := of_decide_eq_true (e1.symm.trans hc.1)
        omega
      · refine call st3 hpc3 (leaf hL2 hE hm h5 rfl rfl ((hE.keepR hm rfl).trans hL2.r14) rfl rfl rfl (by decide)) ?_
        rw [lbe_dot hF, ite_eq_right fun h6 ↦ h4 h6.2.1]
        exact h0
    · -- `./`
      refine call st2 hpc2 (leaf hL hE hm h3 rfl rfl (hr14 _ hm rfl) rfl rfl rfl (by decide)) ?_
      rw [lbe_dot hF]
      split <;> omega
    · have h5 := of_decide_eq_false (a1.symm.trans hc.1)
      omega
    · -- `.` and another byte.
      have h4 := of_decide_eq_false (g1.symm.trans hc.2.1)
      refine call st2 hpc2 (leaf hL hE hm h3 rfl rfl (hr14 _ hm rfl) rfl rfl rfl (by decide)) ?_
      rw [lbe_dot hF]
      split <;> omega
    · have h5 := of_decide_eq_false (a0.symm.trans hc.1)
      omega
  · -- One byte.
    have h2 := Classical.not_not.mp (of_decide_eq_false (e0.symm.trans hc.1))
    have hL := leaf h hE hm h1 rfl rfl ((hE.keepR hm rfl).trans h.r14) rfl rfl rfl (by decide)
    clear hm hc hE e0
    refine hL.i.walk hp F' [] [(q, 1)] (fun r hr ↦ ?_) .nil (fun _ hr ↦ nomatch hr) w150 0 [] (by decide)
      ⟨rfl, rfl, trivial⟩ rfl hpc1 (fun E hE ↦ ?_) (fun _ _ ↦ trivial) (fun _ _ _ hw ↦ nomatch hw)
      (fun _ _ _ hq ↦ absurd hq inLim_nil) fun lf hlf E st2 hE ⟨hm, hc, hpc2⟩ h3 _ ↦ ?_
    · simp only [List.nil_append, List.mem_singleton] at hr
      subst hr
      have := hq.part (o := 0) (k := 1) (by omega) (by decide)
      rw [hq0] at this
      exact ⟨this, Nat.one_pos⟩
    · obtain ⟨g1, g2, g3, g4, -⟩ := hL.regs hE
      exact ⟨g1, g2, g3, g4, hL.r14.trans (hE.ptr0 (r := 1) rfl).symm, trivial⟩
    have vb : ((Sym.reg .rbx).eval E).toNat = len := hE.regN hL.rbx
    have b0 := hL.i.pathByte F' hq (fun _ _ ↦ not_false) hE (r := 1) (i := 0) (o := 0) (sz := 1) (by rw [hq0]; rfl)
      (by omega)
    have g0 := ne_val (env := E) (w := .W8) (b := .lit 46) (w8 b0 (bt_lt _ _)) (w8 (lit_toNat (by decide)) (by decide))
    have a1 := above_val (env := E) (w := .W64) (b := .lit 1) (w64 vb) (w64 (lit_toNat (by decide)))
    have a0 := above_val (env := E) (w := .W64) (b := .lit 0) (w64 vb) (w64 (lit_toNat (by decide)))
    have hr14 : ∀ L : SState, Match E L st2.data → L.reg .r14 = some (.ptr 1 0) → reg st2.data .r14 = q := fun L hm h ↦
      hE.ptrR hm (r := 1) rfl h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hlf
    rcases hlf with rfl | rfl | rfl | rfl
    · have h4 := of_decide_eq_true (g0.symm.trans hc.2.1)
      refine call st2 hpc2 (leaf hL hE hm h3 rfl rfl (hr14 _ hm rfl) rfl rfl rfl (by decide)) ?_
      rw [lbe_dot hF, ite_eq_right fun h6 ↦ h4 h6.2.1]
      exact h0
    · have h5 := of_decide_eq_false (a0.symm.trans hc.1)
      omega
    · have h5 := of_decide_eq_true (a1.symm.trans hc.1)
      omega
    · -- `.` alone is left.
      exact at128 hp hs hS' hpc2 (leaf hL hE hm h3 rfl rfl (hr14 _ hm rfl) rfl rfl rfl (by decide)).toSt

end

end

end ProverAsm.Runtime.Topo.PathBack.AsPath
