module

public import ProverAsm.Runtime.X64.Topology.Mount.Line
public import ProverAsm.Runtime.X64.Topology.IoEnv
import all ProverAsm.Runtime.X64.Topology.Mount.Walks
import all ProverAsm.Runtime.X64.Topology.Mount.ScanWalks

/-!
# `find_mountpoint`: a line is read

`at150`: `read` for the next chunk, again after `EINTR`, which `Retries` bounds. `at143`: the loop over the chunks of a
line, which ends as every round takes a byte of the file or finds its end. It leaves with a line (`Done`) or with an
error (`Fail`).
-/

namespace ProverAsm.Runtime.Topo.Mount

open NativeRustcX64 NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Runtime.Hrk ProverX64V3Clmul.Runtime
open ProverAsm.Runtime.Topo.HashSet ProverAsm.Runtime.Topo.PerfCores
open NativeRustcX64.Sym hiding toNat_sub_of_le bytesOf
open ProverX64V3Clmul.KeccakGkr (toNat_sub_of_le toNat_add_of_lt scratchRet_iff scratch_iff stackOk_mapped)
open ProverX64V3Clmul.Runtime.FindMountpoint (code jumpTargets)

@[expose] public section

/-- The registers while `read` is repeated. -/
abbrev rgR (m0 : MachineData) (w : W) (n : Nat) : List (Reg64 × BitVec 64) :=
  [(.r13, fb m0 + BitVec.ofNat 64 448), (.r15, w.B), (.r12, BitVec.ofNat 64 n), (.r14, BitVec.ofNat 64 n)]

/-- **The state at `310` after an error** `v`: R13's low byte is set, `T` has been read. -/
structure Fail [Kraken.Labels] {rt : Runtime} (M : MountInfo rt) (S : Nat) (σ0 : RtState) (R : List Blk)
    (m0 : MachineData) (σ : RtState) (w : W) (T : List UInt8) (v : BitVec 64) (m : MachineData) : Prop where
  ok : w.Ok
  an : An M S σ0 R m0 8 σ w [] [(.r12, BitVec.ofNat 64 T.length), (.r14, v)] 0 T m
  r13 : (reg m .r13).setWidth 8 ≠ 0#8
  err : IoErrOk v
  len : T.length ≤ w.cap

/-- The way on after an error. -/
abbrev FailTo [Host] {rt : Runtime} (M : MountInfo rt) (S k : Nat) (σ0 : RtState) (R : List Blk) (m0 : MachineData) :
    Prop :=
  ∀ st' σ' w' T' v, st'.pc = Host.addrOf (k + 310) → Fail M S σ0 R m0 σ' w' T' v st'.data →
    Eventually (step1 Host.exe) (Goal rt S σ0 m0) st'

end

public section

/-- `errno`, sign-extended and cut again. -/
theorem errno_low (x : BitVec 64) :
    (UnOp.apply .trunc .W32 (UnOp.apply (.sext .W32) .W64 x)).setWidth 32 = x.setWidth 32 := by
  show (((((((x.setWidth 32).signExtend 64).setWidth 64).setWidth 32).setWidth 64)).setWidth 32) = _
  rw [BitVec.setWidth_eq]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_signExtend, hi, decide_true, Bool.true_and,
    show i < 64 by omega, ite_true]

/-- A word whose bytes are the same. -/
theorem wordOf_same {d d' : DataMem} {a : BitVec 64} {n : Nat} (hm : Mapped d a n)
    (h : ∀ i < n, d'.get? (a + BitVec.ofNat 64 i) = d.get? (a + BitVec.ofNat 64 i)) : wordOf d' a n = wordOf d a n := by
  have h1 := wordAt_self hm
  have h2 : WordAt d' a n (wordOf d a n) := h1.of_agree h
  exact (wordAt_self h2.1).2.symm.trans h2.2

section
variable [Kraken.Labels] {rt : Runtime} {S S' : Nat} {σ0 σ σ' : RtState} {tb e : BitVec 64} {R L : List Blk}
  {m0 m m1 : MachineData}

/-- **`read` into a block** of the caller's. -/
theorem eff_read {p : BitVec 64} {n : Nat} (h1 : RtPost rt S' σ σ' (InRange p n) m m1) (h2 : NoGift σ σ' m)
    (h3 : σ'.live = σ.live) (h4 : HoleKept m m1) (h5 : m1.df = false) :
    Eff rt S' σ σ' NoG [(p, n)] [(p, n)] m m1 :=
  ⟨rtPost_mono h1 (fun _ h ↦ .inr (inBlks_single.mpr h)) fun _ h ↦ h.elim, fun q hq ↦ (h2 q hq).imp id .inl,
    fun R hR ↦ ⟨[], by rw [h3]; exact hR⟩, fun b hb _ hp ↦ .inr (.inr ⟨b, hb, hp⟩), h4, h5, fun _ hb ↦ .inl (h3 ▸ hb)⟩

/-- `errno`, as a walk's range. -/
theorem Ent.errno_win (he : Ent rt S σ0 tb m0) (hB : Body rt σ0 [] (WrF S m0) R m0 σ L m) (ho : ErrnoOwned σ m.dmem e) :
    Win S m0 m (e, 4) :=
  ⟨Nat.succ_pos 3, ho.1, ho.2.1, fun i hi hq ↦ zone_off_stack he.pre no_blk hq (hB.own _ (ho.2.2 i hi))⟩

theorem osTab_mem : ((Kraken.label! hrkOsTable).toBitVec, 24) ∈ hrkReads :=
  List.mem_append_left _ (List.mem_append_left _ (List.mem_cons_of_mem _ List.mem_cons_self))

end

section
variable [Host] {rt : Runtime} {Rt : Retries rt} {M : MountInfo rt} {S S0 k j : Nat} {σ0 σ : RtState}
  {tb e : BitVec 64} {R : List Blk} {m0 : MachineData} {w : W} {T : List UInt8} {i : Nat}
  {ex : List (Nat × BitVec 64)} {rg : List (Reg64 × BitVec 64)} {st : MachineState}

/-- A walk leaves the runtime's bytes. -/
theorem FmLeaf.own {L : List Blk} {m : MachineData} {Ws : List Blk} {env : Env} {lf : Leaf}
    (l : FmLeaf rt S σ0 R m0 σ L ex m Ws env k lf st) {p : BitVec 64} (hp : σ.own p) :
    st.data.dmem.get? p = m.dmem.get? p := l.zone p (l.body.own p hp)

/-- **`__errno_location`.** -/
theorem An.errno (h : An M S σ0 R m0 0 σ w ex rg i T st.data) (c : Cx Rt M S S0 k σ0 tb e R m0) (hw : w.Ok)
    (hT : i + T.length ≤ w.cap) (hpc : st.pc = Kraken.label! "__errno_location" ∧ retOf st.data = Host.addrOf (k + j))
    (hks : keptOk (ex ++ core m0 w) = true) (hg : (rg.all fun q ↦ calleeSaved q.1) = true)
    (cont : ∀ st', st'.pc = Host.addrOf (k + j) → An M S σ0 R m0 8 σ w ex rg i T st'.data → reg st'.data .rax = e →
      ErrnoOwned σ st'.data.dmem e → (∀ p, σ.own p → st'.data.dmem.get? p = st.data.dmem.get? p) →
      Eventually (step1 Host.exe) (Goal rt S σ0 m0) st') : Eventually (step1 Host.exe) (Goal rt S σ0 m0) st := by
  have hp := h.fm.callPre c.he c.hS
  refine Eventually.bind (Spec.apply (c.hD.errno σ) hpc.1 hp) fun st2 ⟨p1, p2, r1, r2, r3, r4⟩ ↦ ?_
  have hown : ∀ p, σ.own p → st2.data.dmem.get? p = st.data.dmem.get? p := fun p ho ↦ r1.1 p fun hq ↦
    zone_off_stack hp.1 (fun _ h ↦ absurd h not_inBlks_nil) (scr_ret hp.1.1 hq) (.inl ho)
  have b := h.fm.ret0 c.he c.hS hpc.2 p1 p2 (eff_scratch hp r1 r4) (List.Perm.refl _) hks
  obtain ⟨h1, h2⟩ := h.back hw hT b (M.frame _ _ _ _ _ h.rest hown) (fun _ _ _ _ h ↦ h) hg
  exact cont st2 h1 h2 r2 r3 hown

/-- **From `158`**: the error of the call in `errno`; is it `EINTR`? -/
theorem at158 (c : Cx Rt M S S0 k σ0 tb e R m0) (hw : w.Ok) (hT : T.length ≤ w.cap)
    (h : An M S σ0 R m0 8 σ w [(520, BitVec.ofNat 64 T.length)] (rgR m0 w T.length) 0 T st.data)
    (hax : reg st.data .rax = e) (ho : ErrnoOwned σ st.data.dmem e) (hpc : st.pc = Host.addrOf (k + 158))
    (cont : ∀ st', st'.pc = Host.addrOf (k + 169) →
      An M S σ0 R m0 8 σ w [(520, BitVec.ofNat 64 T.length)] (rgR m0 w T.length) 0 T st'.data →
      ((reg st'.data .rax).setWidth 8 ≠ 0#8 → Interrupted st.data.dmem e) →
      (∀ p, σ.own p → st'.data.dmem.get? p = st.data.dmem.get? p) →
      Eventually (step1 Host.exe) (Goal rt S σ0 m0) st') : Eventually (step1 Host.exe) (Goal rt S σ0 m0) st := by
  have hT0 : 0 + T.length ≤ w.cap := by omega
  have hwE := c.he.errno_win h.fm.body ho
  have hwO : ∀ {m : MachineData}, KeptOff (Zone σ0 [] m0) m0.dmem m.dmem → Win S m0 m ((Kraken.label! hrkOsFunctions).toBitVec, 8) :=
    fun hk ↦ caller_nil hk c.he.osf (Nat.succ_pos 7)
  have htm : Mapped m0.dmem (Kraken.label! hrkOsTable).toBitVec 24 := hrkReads_mapped c.he.keys osTab_mem
  have hwT : ∀ {m : MachineData}, KeptOff (Zone σ0 [] m0) m0.dmem m.dmem → Win S m0 m ((Kraken.label! hrkOsTable).toBitVec, 24) :=
    fun hk ↦ c.he.hrk_win hk osTab_mem htm (Nat.succ_pos 23)
  have hOT := c.he.random.2.2.2.2.2.1 _ osf_mem _ osTab_mem
  have hOE : Apart (Kraken.label! hrkOsFunctions).toBitVec 8 e 4 := by
    refine apart_of_off (Nat.succ_pos 7) (Nat.succ_pos 3) c.he.osf.2.1 hwE.2.2.1 fun y hy hq ↦ ?_
    obtain ⟨z, hz, hq⟩ := inRange_off hq
    exact (c.he.wr.1 _ (.inr (.inr (Hrk.inRange_at c.he.osf.2.1 hy)))).2 (h.fm.body.own _ (hq ▸ ho.2.2 z hz))
  -- From `163`, `OS_FUNCTIONS` holding std's table.
  have go : ∀ st1, st1.pc = Host.addrOf (k + 163) →
      An M S σ0 R m0 8 σ w [(520, BitVec.ofNat 64 T.length)] (rgR m0 w T.length) 0 T st1.data →
      WordAt st1.data.dmem (Kraken.label! hrkOsFunctions).toBitVec 8 (Kraken.label! hrkOsTable).toBitVec.toNat →
      reg st1.data .rbx = UnOp.apply (.sext .W32) .W64 (BitVec.ofNat 64 (wordOf st.data.dmem e 4)) →
      (∀ p, σ.own p → st1.data.dmem.get? p = st.data.dmem.get? p) →
      Eventually (step1 Host.exe) (Goal rt S σ0 m0) st1 := fun st1 p1 h1 w1 hbx own1 ↦ by
    have w2 := c.he.hrk_word h1.fm.body osTab_mem htm (o := 16) (n := 8) (show 16 + 8 ≤ 24 by decide)
      (v := (Kraken.label! hrkIsInterrupted).toBitVec.toNat) c.he.random.2.2.1
    refine Fm.stepR (j := 169) c.hp w163 c.he c.hS' h1.fm [((Kraken.label! hrkOsFunctions).toBitVec, 8),
      ((Kraken.label! hrkOsTable).toBitVec, 24)] p1 rfl rfl ⟨rfl, rfl, rfl, trivial⟩ (fun r hr ↦ by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl
        · exact hwO h1.fm.body.kept
        · exact hwT h1.fm.body.kept)
      ⟨(h1.rv (r := .r13) (by simp)).trans (eval_ptr (sz := fsz + 8) rfl 448).symm, trivial⟩ ⟨rfl, rfl, trivial⟩
      (fun x hx ↦ by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl
        · exact slot_kn w1
        · refine WordAt.bytes ?_
          exact w2) trivial [(0, 0, 8), (0, 448, 464)] (by decide +kernel) rfl (fun _ h ↦ h) rfl
      ⟨fun st2 l ↦ ?_, trivial⟩
    have h2 := (h1.leaf hw hT0 l (d := 0) (rg' := [(.r15, w.B), (.r12, BitVec.ofNat 64 T.length),
      (.r14, BitVec.ofNat 64 T.length)]) rfl rfl rfl (by simp)).addReg (r := .r13)
      ((l.hm.regs .r13 _ rfl).trans (eval_ptr (sz := fsz + 8) rfl 448))
    have hst : StackOk st2.data S0 := (h2.fm.callPre c.he c.hS).1.1
    refine Eventually.bind (Spec.apply c.hD.intr l.pc.1 (StackOk.down hst (Nat.zero_le _))) fun st3 ⟨g1, g2, g3, g4,
        g5, g6⟩ ↦ ?_
    refine cont st3 (g1.trans l.pc.2) ⟨⟨h2.fm.body.congr g3, ⟨by rw [g2, h2.fm.fr.rsp0], fun q hq ↦ by
      rw [g3]; exact h2.fm.fr.saved q hq, fun _ h ↦ (nomatch h), g5.trans h2.fm.fr.df⟩,
      (g4 .rbp rfl (by decide)).trans h2.fm.rbp⟩, by rw [g3]; exact h2.rest, by rw [g3]; exact h2.chunk,
      by rw [g3]; exact h2.text, fun q hq ↦ ?_⟩ (fun hne ↦ ?_) fun p hp ↦ by rw [g3, l.own hp, own1 p hp]
    · refine Eq.trans (g4 q.1 ?_ ?_) (h2.regs q hq) <;>
        (simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;>
          first | rfl | (intro h; cases h))
    · have h4 : (reg st2.data .rdi).setWidth 32 = 4#32 := Classical.byContradiction fun h ↦ hne (g6.mpr h)
      rw [show reg st2.data .rdi = UnOp.apply .trunc .W32 (reg st1.data .rbx) from l.hm.regs .rdi _ rfl, hbx,
        errno_low] at h4
      have h5 := congrArg BitVec.toNat h4
      have h6 : wordOf st.data.dmem e 4 < 2 ^ 32 := Nat.lt_of_lt_of_eq (wordOf_lt_pow _ _ 4) (by decide)
      rw [BitVec.toNat_setWidth, nlit (by omega), Nat.mod_eq_of_lt h6] at h5
      exact h5
  have ev : ∀ ret, (Sym.un (.sext .W32) .W64 (.load 3 0 4)).eval (fenv m0 [((Kraken.label! hrkOsFunctions).toBitVec, 8)]
      [((Kraken.label! hrkOsTable).toBitVec, 24), (e, 4)] st.data ret) =
      UnOp.apply (.sext .W32) .W64 (BitVec.ofNat 64 (wordOf st.data.dmem e 4)) := fun ret ↦
    congrArg (UnOp.apply (.sext .W32) .W64) (load_word (a := e) (BitVec.add_zero e) (wordAt_self ho.1))
  refine Fm.step (j := 0) c.hp w158 c.he c.hS' h.fm [((Kraken.label! hrkOsFunctions).toBitVec, 8)]
    [((Kraken.label! hrkOsTable).toBitVec, 24), (e, 4)] hpc rfl rfl ⟨rfl, rfl, rfl, rfl, trivial⟩ (fun r hr ↦ by
      simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl
      · exact hwO h.fm.body.kept
      · exact hwT h.fm.body.kept
      · exact hwE) (List.pairwise_singleton _ _) (fun x hx r hr ↦ by
      rw [List.mem_singleton] at hx
      subst hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact hOT
      · exact hOE) ⟨hax.trans (BitVec.add_zero _).symm, trivial⟩ ⟨rfl, rfl, trivial⟩ (fun _ h ↦ nomatch h) trivial
    [(1, 0, 8)] (by decide +kernel) rfl (fun _ h ↦ h) rfl (fun x hx p hp ↦ by
      rw [List.mem_singleton] at hx
      subst hx
      exact .inr (.inr hp)) ⟨fun st1 l ↦ ?_, fun st1 l ↦ ?_, trivial⟩
  · refine go st1 l.pc (h.leaf hw hT0 l (d := 8) rfl rfl rfl fun _ h ↦ h) ?_ ((l.hm.regs .rbx _ rfl).trans (ev _))
      fun p hp ↦ l.own hp
    have h1 := word_written l.hm (r := 1) (o := 0) (n := 8) (b := (Kraken.label! hrkOsFunctions).toBitVec) (sz := 8) rfl
      (by decide) (v := .label hrkOsTable) (by decide +kernel) (Nat.lt_of_lt_of_eq (BitVec.isLt _) (by decide))
    rwa [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at h1
  · refine go st1 l.pc (h.leaf hw hT0 l (d := 8) rfl rfl rfl fun _ h ↦ h) ?_ ((l.hm.regs .rbx _ rfl).trans (ev _))
      fun p hp ↦ l.own hp
    have hm := c.he.osf.1
    have hm' : Mapped st.data.dmem (Kraken.label! hrkOsFunctions).toBitVec 8 := fun y hy ↦ h.fm.body.kept _ (not_zone c.he.osf (fun _ _ ↦ not_inBlks_nil) y hy) (hm y hy)
    have h1 := wordAt_self hm'
    have h2 := of_decide_eq_true (eq64.symm.trans (of_not_f l.hc.1))
    have h3 : BitVec.ofNat 64 (wordOf st.data.dmem (Kraken.label! hrkOsFunctions).toBitVec 8) =
        (Kraken.label! hrkOsTable).toBitVec := (load_word (a := (Kraken.label! hrkOsFunctions).toBitVec)
      (BitVec.add_zero _) h1).symm.trans h2
    have h4 : wordOf st.data.dmem (Kraken.label! hrkOsFunctions).toBitVec 8 < 2 ^ 64 :=
      Nat.lt_of_lt_of_eq (wordOf_lt_pow _ _ 8) (by decide)
    rw [← h3, nlit h4]
    exact h1.of_agree fun y _ ↦ l.same [] rfl _ fun ⟨_, h, _⟩ ↦ nomatch h

/-- The bytes of a call that writes the read buffer only. -/
theorem An.fromB (h : An M S σ0 R m0 0 σ w ex rg 0 T st.data) (hT : T.length ≤ w.cap) {σ' : RtState} {st2 :
    MachineState}
    (b : Bk rt S k σ0 R m0 (ex ++ core m0 w) j NoG [(w.p, w.cap)] st.data σ' w.L st2)
    (hg : (rg.all fun q ↦ calleeSaved q.1) = true) {P : Nat} {C bs : List UInt8} (hr : M.Rest σ' st2.data.dmem w.fd bs)
    (hC : BytesAt st2.data.dmem (w.B + BitVec.ofNat 64 P) C) :
    An M S σ0 R m0 8 σ' { w with P := P, C := C, bs := bs } ex rg 0 T st2.data :=
  ⟨b.fm, hr, hC, bytes_keep (h.fm.blkRd An.memP).2 (by omega) h.text fun q hq ↦
    b.blk _ (List.mem_singleton_self _) q hq id, fun q hq ↦ (b.sv q.1 (List.all_eq_true.mp hg q hq)).trans (h.regs q
        hq)⟩

/-- The descriptor, loaded. -/
theorem An.fd (h : An M S σ0 R m0 8 σ w ex rg i T st.data) (hw : w.Ok) {Rs : List Blk} {ret : BitVec 64} :
    (Sym.load 0 588 4).eval (fenv m0 [] Rs st.data ret) = BitVec.ofNat 64 w.fd.toNat := by
  have h1 : WordAt st.data.dmem (fb m0 + BitVec.ofNat 64 584) 8 w.f.toNat := h.fm.fr.saved (584, w.f) (by simp)
  have h2 := word_high h1 (BitVec.isLt _)
  rw [addr_add, hw.fd] at h2
  exact load_word (a := fb m0 + BitVec.ofNat 64 588) rfl h2

/-- **From `150`**: the next chunk is read. The bound `n` counts the repetitions that are left. -/
theorem at150 (c : Cx Rt M S S0 k σ0 tb e R m0) (hw : w.Ok) (hC : w.C = []) (hno : 10 ∉ T)
    (hi : MountInfoOk (T ++ w.bs)) (hT : T.length ≤ w.cap)
    (nx : Next M S k σ0 R m0 (T.length + w.bs.length) w.bs.length) (fail : FailTo M S k σ0 R m0) {n : Nat}
    (hn : Rt.Left σ st.data.dmem n)
    (h : An M S σ0 R m0 8 σ w [(520, BitVec.ofNat 64 T.length)] (rgR m0 w T.length) 0 T st.data)
    (hpc : st.pc = Host.addrOf (k + 150)) : Eventually (step1 Host.exe) (Goal rt S σ0 m0) st := by
  induction n using Nat.strongRecOn generalizing σ st with
  | _ n ih =>
  have hT0 : 0 + T.length ≤ w.cap := by omega
  refine Fm.stepS (j := 155) c.hp w150 c.he c.hS' h.fm (c.he.hrk_slot h.fm.body (by simp [hrkLibcSyms])) hpc rfl
    [(0, 0, 8)] (by decide +kernel) rfl (fun _ h ↦ h) rfl ⟨fun st1 l ↦ ?_, trivial⟩
  have h1 := h.leaf hw hT0 l (d := 0) rfl rfl rfl fun _ h ↦ h
  have a1 : reg st1.data .rdi = BitVec.ofNat 64 w.fd.toNat := (l.hm.regs .rdi _ rfl).trans (h.fd hw)
  have a2 : reg st1.data .rsi = w.B := (l.hm.regs .rsi _ rfl).trans (h.rv (r := .r15) (by simp))
  have a3 : (reg st1.data .rdx).toNat = 8192 := congrArg BitVec.toNat (l.hm.regs .rdx _ rfl)
  have a4 : (reg st1.data .rdi).setWidth 32 = w.fd := by
    rw [a1]
    apply BitVec.eq_of_toNat_eq
    have := w.fd.isLt
    rw [BitVec.toNat_setWidth, nlit (by omega), Nat.mod_eq_of_lt this]
  have hcb : CallerBytes σ S0 st1.data w.B 8192 := by
    have := h1.fm.blkCb c.he c.hS An.memB (o := 0) (k := 8192) (Nat.le_refl _)
    rwa [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at this
  refine Eventually.bind (Spec.apply (c.hD.file.read σ w.bs) l.pc.1 ⟨h1.fm.callPre c.he c.hS, by rw [a3]; decide,
    by rw [a2, a3]; exact hcb, by rw [a4]; exact h1.rest⟩) fun st2 ⟨p1, p2, ⟨σ', q1, q2, q3, q4, q5, q6⟩, q7⟩ ↦ ?_
  rw [a2, a3] at q1 q6
  rw [a4] at q6
  have b := h1.fm.ret0 c.he c.hS l.pc.2 p1 p2 (eff_read q1 q2 q3 q4 q7) (List.Perm.refl _) rfl
  rcases q6 with ⟨r1, hr⟩ | ⟨r1, r2, r3, r4, hr⟩
  · -- A failure.
    have h2 : An M S σ0 R m0 8 σ' w [(520, BitVec.ofNat 64 T.length)] (rgR m0 w T.length) 0 T st2.data :=
      h1.fromB hT b rfl hr (C := w.C) (by rw [hC]; exact fun _ h ↦ absurd h (Nat.not_lt_zero _))
    refine Fm.stepS (j := 158) c.hp w155 c.he c.hS' h2.fm (c.he.hrk_slot h2.fm.body (by simp [hrkLibcSyms])) b.pc rfl
      [(0, 0, 8), (0, 448, 464)] (by decide +kernel) rfl (fun _ h ↦ h) rfl ⟨fun st3 l3 ↦ ?_, fun st3 l3 ↦ ?_, trivial⟩
    · exact absurd (r1.trans (show -1#64 = BitVec.ofNat 64 18446744073709551615 by decide +kernel)) (of_ne (of_not_t
        l3.hc.1))
    refine (h2.leaf hw hT0 l3 (d := 0) rfl rfl rfl fun _ h ↦ h).errno c hw hT0 (j := 158) l3.pc rfl rfl
      fun st4 p4 h4 e4 o4 own4 ↦ ?_
    refine at158 c hw hT h4 e4 o4 p4 fun st5 p5 h5 i5 own5 ↦ ?_
    refine Fm.step0 (ex' := [(520, BitVec.ofNat 64 T.length)] ++ core m0 w) (j := 0) c.hp w169 c.he c.hS' h5.fm p5 rfl
      [] (by decide +kernel) rfl (fun _ h ↦ h) rfl ⟨fun st6 l6 ↦ ?_, fun st6 l6 ↦ ?_, trivial⟩
    · have hne : (reg st5.data .rax).setWidth 8 ≠ 0#8 := of_decide_eq_false (zero8.symm.trans (of_not_t l6.hc.1))
      have own2 : ∀ p, σ'.own p → st4.data.dmem.get? p = st2.data.dmem.get? p := fun p hp ↦
        (own4 p hp).trans (l3.own hp)
      have hfi : FailedIntr e st2.data := ⟨r1, by
        have h6 := i5 hne
        unfold Interrupted at h6 ⊢
        exact (wordOf_same o4.1 fun y hy ↦ (own2 _ (o4.2.2 y hy)).symm).trans h6⟩
      obtain ⟨n', hn', hl⟩ := q5 hfi n (Rt.frame _ _ _ _ hn fun p hp ↦ l.own hp)
      exact ih n' hn' (Rt.frame _ _ _ _ hl fun p hp ↦ (l6.own hp).trans ((own5 p hp).trans (own2 p hp)))
        (h5.leaf hw hT0 l6 (d := 8) rfl rfl rfl fun _ h ↦ h) l6.pc
    · obtain ⟨v, hv⟩ : ∃ v, v = reg st6.data .r14 := ⟨_, rfl⟩
      refine fail st6 σ' w T v l6.pc ⟨hw, ((h5.leaf hw hT0 l6 (d := 8) (rg' := [(.r12, BitVec.ofNat 64 T.length)]) rfl
        rfl rfl (by simp)).addReg (r := .r14) hv.symm).sub (fun _ h ↦ nomatch h) (by simp), ?_, ?_, hT⟩
      · rw [show reg st6.data .r13 = _ from l6.hm.regs .r13 _ rfl]
        show BitVec.setWidth 8 (BitVec.replaceLow _ ((BitVec.ofNat 64 1).setWidth 8)) ≠ _
        rw [setWidth_replaceLow]
        decide
      · unfold IoErrOk
        rw [hv, show reg st6.data .r14 = _ from l6.hm.regs .r14 _ rfl, tag_code]
        decide
  · -- `m` bytes.
    obtain ⟨m, hm⟩ : ∃ m, m = (reg st2.data .rax).toNat := ⟨_, rfl⟩
    rw [← hm] at r1 r2 r4 hr
    have eax : reg st2.data .rax = BitVec.ofNat 64 m := by rw [hm, ofNat_self]
    have hlen : (w.bs.take m).length = m := by rw [List.length_take]; omega
    have hsum : (w.bs.take m).length + (w.bs.drop m).length = w.bs.length := by
      rw [List.length_take, List.length_drop]
      omega
    have hw2 : ({ w with P := 0, C := w.bs.take m, bs := w.bs.drop m } : W).Ok :=
      ⟨hw.cap, hw.fd, by show 0 + (w.bs.take m).length ≤ 8192; omega⟩
    have h2 := h1.fromB hT b rfl (P := 0) hr (C := w.bs.take m) (by
      rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
      exact r4)
    refine Fm.stepS (j := 158) c.hp w155 c.he c.hS' h2.fm (c.he.hrk_slot h2.fm.body (by simp [hrkLibcSyms])) b.pc rfl
      [(0, 0, 8), (0, 448, 464)] (by decide +kernel) rfl (fun _ h ↦ h) rfl ⟨fun st3 l3 ↦ ?_, fun st3 l3 ↦ ?_, trivial⟩
    · have hrb : BitVec.ofNat 64 (0 + (w.bs.take m).length) = BitVec.ofNat 64 m := by rw [Nat.zero_add, hlen]
      refine at182 c hw2 hno ?_ hT (fun h0 ↦ ?_) (((((h2.leaf hw2 hT0 l3 (d := 8)
        (rg' := [(.r12, BitVec.ofNat 64 T.length), (.r14, BitVec.ofNat 64 T.length)]) rfl rfl rfl (by simp)).addReg
        (r := .rbx) ((l3.hm.regs .rbx _ rfl).trans (eax.trans hrb.symm))).addReg (r := .r15)
        ((l3.hm.regs .r15 _ rfl).trans (eax.trans (congrArg _ hlen.symm))))).sub (fun _ h ↦ List.mem_append_left _ h)
        (by simp)) (l3.hm.regs .rcx _ rfl) l3.pc ?_
      · show MountInfoOk (T ++ (w.bs.take m ++ w.bs.drop m))
        rwa [List.take_append_drop]
      · replace h0 : w.bs.take m = [] := h0
        have h3 : m = 0 := by rw [← hlen, h0]; rfl
        show w.bs.drop m = []
        rw [r3 (by rw [eax, h3])]
        exact List.drop_nil
      · show Next M S k σ0 R m0 (T.length + ((w.bs.take m).length + (w.bs.drop m).length))
          ((w.bs.take m).length + (w.bs.drop m).length)
        rw [hsum]
        exact nx
    · have h3 := of_decide_eq_true (eq64.symm.trans (of_not_f l3.hc.1))
      have h4 := ofNat_inj' (eax.symm.trans h3) (by omega) (by decide)
      omega

/-- **From `143`**: the line is read to its end; `N` bytes are in the line, the chunk and the file. -/
theorem at143 (c : Cx Rt M S S0 k σ0 tb e R m0) (fail : FailTo M S k σ0 R m0) {N : Nat}
    (done : ∀ st' σ' w' T', st'.pc = Host.addrOf (k + 310) → Done M S σ0 R m0 σ' w' T' st'.data →
      T'.length + (w'.C.length + w'.bs.length) = N → Eventually (step1 Host.exe) (Goal rt S σ0 m0) st')
    (h : Ln M S σ0 R m0 σ w T st.data) (hN : T.length + (w.C.length + w.bs.length) = N)
    (hpc : st.pc = Host.addrOf (k + 143)) : Eventually (step1 Host.exe) (Goal rt S σ0 m0) st := by
  induction hn : w.C.length + w.bs.length using Nat.strongRecOn generalizing σ w T st with
  | _ n ih =>
  have hT0 : 0 + T.length ≤ w.cap := by have := h.len; omega
  have hch := h.ok.chunk
  have ebx : reg st.data .rbx = BitVec.ofNat 64 (w.P + w.C.length) := h.an.rv (r := .rbx) (by simp)
  have nx : Next M S k σ0 R m0 (T.length + (w.C.length + w.bs.length)) (w.C.length + w.bs.length) :=
    ⟨fun st' σ' w' T' p' h' hl hs ↦ ih _ (by omega) h' (by omega) p' rfl,
      fun st' σ' w' T' p' h' hs ↦ done st' σ' w' T' p' h' (by omega)⟩
  refine Fm.stepS (j := 0) c.hp w143 c.he c.hS' h.an.fm (c.he.hrk_slot h.an.fm.body (by simp [hrkLibcSyms])) hpc rfl []
    (by decide +kernel) rfl (fun _ h ↦ h) rfl ⟨fun st1 l ↦ ?_, fun st1 l ↦ ?_, trivial⟩
  · have h1 := gt_of_above l.hc.1 ebx h.rcx (by omega) (by omega)
    refine at182 c h.ok h.no h.info h.len (fun h0 ↦ ?_) ((h.an.leaf h.ok hT0 l (d := 8) rfl rfl rfl
      fun _ h ↦ h).addReg (r := .r15) ((l.hm.regs .r15 _ rfl).trans (Eq.trans (subv ebx h.rcx (by omega))
        (congrArg _ (Nat.add_sub_cancel_left _ _))))) ((l.hm.regs .rcx _ rfl).trans h.rcx) l.pc nx
    rw [h0] at h1
    exact absurd h1 (Nat.lt_irrefl _)
  · have h1 := le_of_above l.hc.1 ebx h.rcx (by omega) (by omega)
    have hC : w.C = [] := List.eq_nil_of_length_eq_zero (by omega)
    have hC0 : w.C.length = 0 := by rw [hC]; rfl
    rw [hC0, Nat.zero_add] at nx
    have hinf := h.info
    rw [hC, List.nil_append] at hinf
    obtain ⟨n0, hn0⟩ := Rt.total σ st1.data.dmem l.body.at_.1
    exact at150 c h.ok hC h.no hinf h.len nx fail hn0 (((h.an.leaf h.ok hT0 l (d := 8)
      (rg' := [(.r12, BitVec.ofNat 64 T.length), (.r14, BitVec.ofNat 64 T.length)]) rfl rfl rfl (by simp)).addReg
      (r := .r15) ((l.hm.regs .r15 _ rfl).trans (h.an.load (by simp)))).addReg (r := .r13)
      ((l.hm.regs .r13 _ rfl).trans (eval_ptr (sz := fsz + 8) rfl 448))) l.pc

end

end

end ProverAsm.Runtime.Topo.Mount
