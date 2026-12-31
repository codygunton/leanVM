module

public import ProverAsm.Runtime.X64.Topology.HashSet.Kit
public import ProverAsm.Runtime.X64.Topology.HashSet.HashOneWalks
public import ProverAsm.Heavy
-- The walks' states, whose registers and writes the proofs read.
import all ProverAsm.Runtime.X64.Topology.HashSet.HashOneWalks

/-!
# `hash_one` meets its contract

The hasher is in the frame, at `16`; `Hasher::write` reads the string, then the byte at `15` that ends it. The last
rounds only compute.
-/

namespace ProverAsm.Runtime.Topo.HashSet.HashOne

open NativeRustcX64 NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Runtime.Hrk ProverX64V3Clmul.Runtime
open NativeRustcX64.Sym hiding toNat_sub_of_le
open ProverX64V3Clmul.KeccakGkr (scratch_iff)
open ProverX64V3Clmul.Std.StringString2 (code jumpTargets)

@[expose] public section

/-- **The entry**: the contract's precondition. -/
structure Ent [Kraken.Labels] (S : Nat) (m0 : MachineData) : Prop where
  stack : StackOk m0 S
  df : m0.df = false
  msg : ReadOk S m0 (reg m0 .rdx) (reg m0 .rcx).toNat
  init : ReadOk S m0 (Kraken.label! sipInitLabel).toBitVec 32

/-- The pushed register, and the callee-saved ones the code leaves alone. -/
def pu : List (Reg64 × Nat) := [(.rbx, 88)]

@[inherit_doc pu]
def cs : List Reg64 := [.rbp, .r12, .r13, .r14, .r15]

/-- **The state between two walks.** -/
structure St (S d : Nat) (m0 m : MachineData) : Prop where
  fr : Fr 96 d [] pu cs m0 m
  kept : Kept m0.dmem m.dmem
  same : SameOutside m0.dmem m.dmem (scratch m0 S)

/-- What the function's run reaches: its return. -/
def Goal (S : Nat) (m0 : MachineData) (st : MachineState) : Prop :=
  st.pc = retOf m0 ∧ rspOf st.data = rspOf m0 + 8#64 ∧ NoEffectPost S m0 st.data ∧ st.data.df = false

/-- A walk's environment. -/
abbrev envH [Kraken.Labels] (m0 m : MachineData) (ret : BitVec 64) : Env :=
  wenv 96 m0 [] [((Kraken.label! sipInitLabel).toBitVec, 32)] m ret

end

public section

theorem saved_all (r : Reg64) (h : calleeSaved r = true) : r ∈ cs ∨ r ∈ pu.map (·.1) := by
  cases r <;> first
    | (cases h; done)
    | simp [cs, pu]

variable [Host] {S S0 k d : Nat} {m0 : MachineData} {st : MachineState}

theorem env_wf {m : MachineData} {ret : BitVec 64} (he : Ent S m0) (hS : 96 ≤ S) (hk : Kept m0.dmem m.dmem) :
    (envH m0 m ret).WFRo :=
  wenv_wf he.stack hS (stackAt_of_kept he.stack hk) (fun r hr ↦ by
    rw [List.nil_append, List.mem_singleton] at hr
    subst hr
    exact he.init.win hk (by decide)) .nil fun _ h ↦ nomatch h

/-- A walk's writes, in the frame below `b`, are the function's. -/
theorem same_next {m m1 : MachineData} {ret : BitVec 64} {b : Nat} {lim : List (Nat × Nat × Nat)} (he : Ent S m0)
    (hS : 96 ≤ S) (h : SameOutside m0.dmem m.dmem (scratch m0 S))
    (hs : SameOutside m.dmem m1.dmem (InLim (envH m0 m ret) lim)) (hl : limOk b [] lim = true) (hb : b ≤ 96) :
    SameOutside m0.dmem m1.dmem (scratch m0 S) := (h.trans hs).mono fun p hp ↦ hp.elim id fun hp ↦ by
  rcases inLim (Ws := []) hl hp with h | ⟨_, h, _⟩
  · have h1 := he.stack.1
    rw [fr_toNat he.stack hS] at h
    rw [scratch_iff h1]
    omega
  · exact nomatch h

/-- **A cut to the next**, when the code only computes. -/
theorem pass {i j : Nat} {S1 : SState} (hp : NativeRustcX64.Placed code k) (he : Ent S m0) (hS : 96 ≤ S)
    (hw : run code jumpTargets cuts i (cutH body) = some [⟨[], S1, .at j⟩]) (h : St S 8 m0 st.data)
    (hpc : st.pc = Host.addrOf (k + i))
    (hlim : ([⟨[], S1, .at j⟩] : List Leaf).all (fun lf ↦ writesWithin lf.S []) = true)
    (h1 : S1.reg .rsp = some (.ptr 0 8)) (h2 : keepsAll cs S1 = true)
    (cont : ∀ st1 : MachineState, St S 8 m0 st1.data → st1.pc = Host.addrOf (k + j) →
      Eventually (step1 Host.exe) (Goal S m0) st1) : Eventually (step1 Host.exe) (Goal S m0) st := by
  refine wstep (Ws := []) (Rs := [((Kraken.label! sipInitLabel).toBitVec, 32)]) (j := 0) hp hw (env_wf he hS h.kept)
    hpc rfl rfl ⟨rfl, rfl, trivial⟩ ⟨h.fr.rsp, trivial⟩ ⟨rfl, trivial⟩ (fun _ h ↦ nomatch h) trivial trivial [] hlim
    fun lf hlf st1 hh hk hs ↦ ?_
  rw [List.mem_singleton] at hlf
  subst hlf
  exact cont st1 ⟨h.fr.next (Ws := []) he.stack hS (fun _ h ↦ nomatch h) hh.1 hs (b := 0) rfl (by decide) h1 h2,
    fun p hp ↦ hk p (h.kept p hp), same_next he hS h.same hs (b := 0) rfl (by decide)⟩ hh.2.2

/-- The end: the hash in RAX, and the return. -/
theorem at71 (hp : NativeRustcX64.Placed code k) (he : Ent S m0) (hS : 96 ≤ S) (h : St S 8 m0 st.data)
    (hpc : st.pc = Host.addrOf (k + 71)) : Eventually (step1 Host.exe) (Goal S m0) st := by
  refine wstep (Ws := []) (Rs := [((Kraken.label! sipInitLabel).toBitVec, 32)]) (j := 0) hp w71 (env_wf he hS h.kept)
    hpc (by decide +kernel) rfl ⟨rfl, rfl, trivial⟩ ⟨h.fr.rsp, trivial⟩ ⟨rfl, trivial⟩ (fun _ h ↦ nomatch h) trivial
    trivial [] (by decide +kernel) fun lf hlf st1 hh hk hs ↦ ?_
  rw [List.mem_singleton] at hlf
  subst hlf
  obtain ⟨h1, h2, h3, h4⟩ := h.fr.back hh.1 rfl (by decide +kernel) (by decide +kernel) saved_all hh.2.2
  exact .done _ ⟨h1, h2, ⟨same_next he hS h.same hs (b := 0) rfl (by decide), h3, fun p hp ↦ hk p (h.kept p hp)⟩, h4⟩

/-- **From the second `write`'s return**: the last rounds. -/
theorem at25 (hp : NativeRustcX64.Placed code k) (he : Ent S m0) (hS : 96 ≤ S) (h : St S 8 m0 st.data)
    (hpc : st.pc = Host.addrOf (k + 25)) : Eventually (step1 Host.exe) (Goal S m0) st :=
  pass hp he hS w25 h hpc (by decide +kernel) rfl (by decide +kernel) fun _ h1 hpc1 ↦
  pass hp he hS w42 h1 hpc1 (by decide +kernel) rfl (by decide +kernel) fun _ h2 hpc2 ↦
  pass hp he hS w57 h2 hpc2 (by decide +kernel) rfl (by decide +kernel) fun _ h3 hpc3 ↦ at71 hp he hS h3 hpc3

/-- **A call of `write`** on the hasher in the frame, from the frame's base. -/
theorem call_write (hw : SipWriteSpec S0) (he : Ent S m0) (hS : 96 + S0 ≤ S) (h : St S 0 m0 st.data) {j : Nat}
    (hpc : st.pc = Kraken.label! sipWriteLabel ∧ retOf st.data = Host.addrOf (k + j))
    (hdi : reg st.data .rdi = fr 96 m0 + BitVec.ofNat 64 16) {a : BitVec 64} {n : Nat} (hsi : reg st.data .rsi = a)
    (hdx : (reg st.data .rdx).toNat = n) (hm : ReadOk S0 st.data a n)
    (hoff : ∀ i < n, ¬ InRange (fr 96 m0 + BitVec.ofNat 64 16) 72 (a + BitVec.ofNat 64 i))
    (cont : ∀ st1 : MachineState, St S 8 m0 st1.data → st1.pc = Host.addrOf (k + j) →
      reg st1.data .rbx = reg st.data .rbx → Eventually (step1 Host.exe) (Goal S m0) st1) :
    Eventually (step1 Host.exe) (Goal S m0) st := by
  have hS' : 96 ≤ S := by omega
  have hr := h.fr.rsp0
  have hself := frame_read (S' := S0) (o := 16) (n := 72) he.stack (stackAt_of_kept he.stack h.kept) hr hS (by decide) (by decide) (by decide)
  have h0 := he.stack.1
  have h2 := fr_toNat he.stack hS'
  refine Eventually.bind (Spec.apply hw hpc.1 ⟨stackOk_down he.stack (stackAt_of_kept he.stack h.kept) hr hS, h.fr.df,
    by rw [hdi]; exact hself, by rw [hsi, hdx]; exact hm, by rw [hdi, hsi, hdx]; exact hoff⟩)
    fun st1 ⟨h3, h4, h5, h6, h7⟩ ↦ ?_
  rw [hdi] at h6
  -- What it writes: its stack and the hasher.
  have hV : ∀ p, scratch st.data S0 p ∨ InRange (fr 96 m0 + BitVec.ofNat 64 16) 72 p →
      (rspOf m0).toNat - S ≤ p.toNat ∧ p.toNat < (rspOf m0).toNat - 96 + 88 := fun p hp ↦ by
    rcases hp with hp | hp
    · rw [scratch_iff (by rw [hr]; omega), hr, h2] at hp
      omega
    · rw [Sym.inRange_iff hself.2.1, fr_off he.stack hS' (by omega)] at hp
      omega
  refine cont st1 ⟨h.fr.call h5.1 h4 h7 h6 (b := 88) (by decide) (fun o h8 h9 hp ↦ ?_) (by decide),
    fun p hp ↦ h5.2 p (h.kept p hp), (h.same.trans h6).mono fun p hp ↦ hp.elim id fun hp ↦ ?_⟩ (h3.trans hpc.2)
    (h5.1 .rbx rfl)
  · have := hV _ hp
    rw [fr_off he.stack hS' (by omega)] at this
    omega
  · have := hV _ hp
    rw [scratch_iff h0]
    omega

/-- **From the first `write`'s return**: the byte `0xFF` that ends the string. -/
theorem at20 (hp : NativeRustcX64.Placed code k) (hw : SipWriteSpec S0) (he : Ent S m0) (hS : 96 + S0 ≤ S) (h : St S 8 m0 st.data)
    (hbx : reg st.data .rbx = fr 96 m0 + BitVec.ofNat 64 16) (hpc : st.pc = Host.addrOf (k + 20)) :
    Eventually (step1 Host.exe) (Goal S m0) st := by
  have hS' : 96 ≤ S := by omega
  refine wstep (Ws := []) (Rs := [((Kraken.label! sipInitLabel).toBitVec, 32)]) (j := 25) hp w20
    (env_wf he hS' h.kept) hpc (by decide +kernel) rfl ⟨rfl, rfl, trivial⟩ ⟨h.fr.rsp, hbx, trivial⟩ ⟨rfl, trivial⟩
    (fun _ h ↦ nomatch h) trivial trivial [(0, 0, 16)] (by decide +kernel) fun lf hlf st1 hh hk hs ↦ ?_
  rw [List.mem_singleton] at hlf
  subst hlf
  obtain ⟨hm, -, hpc1⟩ := hh
  have h1 : St S 0 m0 st1.data := ⟨h.fr.next (Ws := []) he.stack hS' (fun _ h ↦ nomatch h) hm hs
    (b := 16) rfl (by decide) rfl (by decide +kernel),
    fun p hp ↦ hk p (h.kept p hp), same_next he hS' h.same hs (b := 16) rfl (by decide)⟩
  have hby := frame_read (S' := S0) (o := 15) (n := 1) he.stack (stackAt_of_kept he.stack h1.kept) h1.fr.rsp0 hS (by decide) (by decide)
    (by decide)
  refine call_write (a := fr 96 m0 + BitVec.ofNat 64 15) (n := 1) hw he hS h1 hpc1
    ((hm.regs .rdi _ rfl).trans (eval_ptr (sz := 104) rfl 16))
    ((hm.regs .rsi _ rfl).trans (eval_ptr (sz := 104) rfl 15))
    (congrArg BitVec.toNat (hm.regs .rdx _ rfl)) hby (fun i hi hq ↦ ?_) fun st2 h2 hpc2 _ ↦ at25 hp he hS' h2 hpc2
  have hself := frame_read (S' := S0) (o := 16) (n := 72) he.stack (stackAt_of_kept he.stack h1.kept) h1.fr.rsp0 hS (by decide) (by decide)
    (by decide)
  rw [addr_add, Sym.inRange_iff hself.2.1, fr_off he.stack hS' (by omega), fr_off he.stack hS' (by omega)] at hq
  omega

/-- **The entry**: the hasher's start, and the string's `write`. -/
theorem at0 (hp : NativeRustcX64.Placed code k) (hw : SipWriteSpec S0) (he : Ent S m0) (hS : 96 + S0 ≤ S) :
    Eventually (step1 Host.exe) (Goal S m0) ⟨m0, Host.addrOf (k + 0)⟩ := by
  have hS' : 96 ≤ S := by omega
  have hk0 : Kept m0.dmem m0.dmem := fun _ h ↦ h
  refine wstep (Ws := []) (Rs := [((Kraken.label! sipInitLabel).toBitVec, 32)]) (j := 20) hp w0
    (st := ⟨m0, Host.addrOf (k + 0)⟩) (env_wf he hS' hk0) rfl (by decide +kernel) rfl ⟨rfl, rfl, trivial⟩
    ⟨(BitVec.sub_add_cancel _ _).symm, trivial⟩ ⟨rfl, trivial⟩ (fun _ h ↦ nomatch h) trivial trivial [(0, 0, 96)]
    (by decide +kernel) fun lf hlf st1 hh hk hs ↦ ?_
  rw [List.mem_singleton] at hlf
  subst hlf
  obtain ⟨hm, -, hpc1⟩ := hh
  have h1 : St S 0 m0 st1.data := ⟨Fr.start (Ws := []) he.stack hS' (fun _ h ↦ nomatch h) he.df hm hs rfl rfl
    (by decide +kernel) (by decide +kernel), hk, same_next he hS' (fun _ _ ↦ rfl) hs (b := 96) rfl (Nat.le_refl _)⟩
  refine call_write (a := reg m0 .rdx) (n := (reg m0 .rcx).toNat) hw he hS h1 hpc1
    ((hm.regs .rdi _ rfl).trans (eval_ptr (sz := 104) rfl 16)) (hm.regs .rsi _ rfl)
    (congrArg BitVec.toNat (hm.regs .rdx _ rfl)) (he.msg.down he.stack h1.kept h1.fr.rsp0 hS) (fun i hi hq ↦ ?_)
    fun st2 h2 hpc2 hbx ↦ at20 hp hw he hS h2
      (hbx.trans ((hm.regs .rbx _ rfl).trans (eval_ptr (sz := 104) rfl 16))) hpc2
  obtain ⟨j, hj, hq⟩ := inRange_off hq
  refine he.msg.2.2 i hi ?_
  rw [hq, addr_add]
  exact frame_scr he.stack hS' (by omega)

/-- **`hash_one` meets its contract**, with 96 bytes of stack besides `write`'s. -/
theorem hash_one_spec (hp : NativeRustcX64.Placed code k) (hw : SipWriteSpec S0) (hS : 96 + S0 ≤ S) : HashOneSpec S := by
  rintro m0 ⟨h1, h2, h3, h4⟩
  rw [show Kraken.label! hashOneLabel = Host.addrOf (k + 0) from hp.label (j := 0) rfl]
  exact at0 hp hw ⟨h1, h2, h3, h4⟩ hS

#guard_axioms hash_one_spec

end

end ProverAsm.Runtime.Topo.HashSet.HashOne
