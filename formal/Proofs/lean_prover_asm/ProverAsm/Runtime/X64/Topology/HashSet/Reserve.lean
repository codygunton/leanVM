module

public import ProverAsm.Runtime.X64.Topology.Stops
public import ProverAsm.Runtime.X64.Topology.HashSet.Kit
public import ProverAsm.Runtime.X64.Topology.HashSet.Values
public import ProverAsm.Runtime.X64.Topology.HashSet.ReserveWalks
public import ProverAsm.Heavy
-- The walks' states, whose registers and writes the proofs read.
import all ProverAsm.Runtime.X64.Topology.HashSet.ReserveWalks

/-!
# `do_reserve_and_handle` meets its contract

The new capacity is the greatest of `len + add`, twice the old one and `4`; `finish_grow` makes the block, its result
in the frame. An overflow or an error is a call of `handle_error`, a stop.
-/

namespace ProverAsm.Runtime.Topo.HashSet.Reserve

open NativeRustcX64 NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Runtime.Hrk ProverX64V3Clmul.Runtime
open NativeRustcX64.Sym hiding toNat_sub_of_le
open ProverX64V3Clmul.KeccakGkr (toNat_add_of_lt scratch_iff scratchRet_iff)
open ProverX64V3Clmul.Std.AllocGlobal3 (code jumpTargets)

@[expose] public section

/-- **The entry**: the contract's precondition. -/
structure Ent [Kraken.Labels] (rt : Runtime) (S : Nat) (σ0 : RtState) (p : BitVec 64) (cap : Nat)
    (m0 : MachineData) : Prop where
  ok : CallOk rt S σ0 (wordsBlk p cap) m0
  out : OutOk σ0 S m0 (reg m0 .rdi) 16
  off : ∀ i < 16, ¬ InBlks (wordsBlk p cap) (reg m0 .rdi + BitVec.ofNat 64 i)
  cap0 : WordAt m0.dmem (reg m0 .rdi) 8 cap
  ptr0 : WordAt m0.dmem (reg m0 .rdi + 8#64) 8 p.toNat
  len : (reg m0 .rsi).toNat ≤ cap
  add : (reg m0 .rdx).toNat ≤ (reg m0 .r13).toNat - (reg m0 .rbp).toNat + 1

/-- The function's writes. -/
def Wr (S : Nat) (m0 : MachineData) (p : BitVec 64) : Prop := scratch m0 S p ∨ InRange (reg m0 .rdi) 16 p

/-- The pushed registers, and the callee-saved ones the code leaves alone. -/
def pu : List (Reg64 × Nat) := [(.rbx, 32), (.r14, 40)]

@[inherit_doc pu]
def cs : List Reg64 := [.rbp, .r12, .r13, .r15]

/-- A walk's environment. -/
abbrev envR (m0 m : MachineData) (ret : BitVec 64) : Env := wenv 48 m0 [(reg m0 .rdi, 16)] [] m ret

/-- What the function's run reaches: its return, or a stop. -/
def Goal [Host] (rt : Runtime) (S : Nat) (σ0 : RtState) (p : BitVec 64) (cap : Nat) (m0 : MachineData)
    (st : MachineState) : Prop :=
  (st.pc = retOf m0 ∧ rspOf st.data = rspOf m0 + 8#64 ∧ ∃ σ' q cap',
    Eff rt S σ0 σ' (InRange (reg m0 .rdi) 16) (wordsBlk p cap) (wordsBlk q cap') m0 st.data ∧
      WordAt st.data.dmem (reg m0 .rdi) 8 cap' ∧ WordAt st.data.dmem (reg m0 .rdi + 8#64) 8 q.toNat ∧
      (reg m0 .rsi).toNat + (reg m0 .rdx).toNat ≤ cap' ∧ cap ≤ cap' ∧ 0 < cap') ∨ TopoStop st

end

public section

theorem saved_all (r : Reg64) (h : calleeSaved r = true) : r ∈ cs ∨ r ∈ pu.map (·.1) := by
  cases r <;> first
    | (cases h; done)
    | simp [cs, pu]

section
variable [Kraken.Labels] {rt : Runtime} {S : Nat} {σ0 σ : RtState} {p : BitVec 64} {cap : Nat} {L R : List Blk}
  {m0 m m1 : MachineData} {ret : BitVec 64}

theorem Ent.pre (he : Ent rt S σ0 p cap m0) : RtPre rt S σ0 m0 := he.ok.1.1

theorem Ent.wr (he : Ent rt S σ0 p cap m0) : WrOk σ0 (wordsBlk p cap) m0 (Wr S m0) := WrOk.of he.ok he.out he.off

theorem hdr_win (he : Ent rt S σ0 p cap m0) (hB : Body rt σ0 (wordsBlk p cap) (Wr S m0) R m0 σ L m) :
    ∀ w ∈ [((reg m0 .rdi, 16) : Blk)], Win S m0 m w := fun w hw ↦ by
  rw [List.mem_singleton] at hw
  subst hw
  exact caller_win hB he.out.1 he.off (Nat.succ_pos _)

theorem env_wf (he : Ent rt S σ0 p cap m0) (hS : 48 ≤ S) (hB : Body rt σ0 (wordsBlk p cap) (Wr S m0) R m0 σ L m) :
    (envR m0 m ret).WFRo :=
  wenv_wf he.pre.1 hS (hB.stack he.pre he.ok.2.2) (fun r hr ↦ hdr_win he hB r (by rwa [List.append_nil] at hr))
    (List.pairwise_singleton _ _)
    fun _ _ _ h ↦ nomatch h

/-- A walk's writes are the function's. -/
theorem body_leaf (he : Ent rt S σ0 p cap m0) (hS : 48 ≤ S)
    (hB : Body rt σ0 (wordsBlk p cap) (Wr S m0) R m0 σ L m) (hk : Kept m.dmem m1.dmem) {b : Nat}
    {lim : List (Nat × Nat × Nat)} (hs : SameOutside m.dmem m1.dmem (InLim (envR m0 m ret) lim))
    (hl : limOk b [16] lim = true) (hb : b ≤ 48) : Body rt σ0 (wordsBlk p cap) (Wr S m0) R m0 σ L m1 :=
  hB.leaf he.wr he.pre.1 hS (hdr_win he hB) hk hs hl hb (fun _ h ↦ .inl h) fun w hw p hp ↦ by
    rw [List.mem_singleton] at hw
    subst hw
    exact .inl (.inr hp)

/-- Twice the old capacity does not overflow: the old block is live. -/
theorem cap_lt (he : Ent rt S σ0 p cap m0) : 2 * cap < 2 ^ 63 := by
  rcases Nat.eq_zero_or_pos cap with rfl | h
  · decide
  · obtain ⟨R, hR⟩ := he.ok.2.1
    have hm : (p, 8 * cap) ∈ σ0.live := hR.mem_iff.mpr (List.mem_append_left _ (by
      rw [wordsBlk, bufBlk, ite_eq_right (by omega)]
      exact List.mem_singleton_self _))
    have := (he.pre.2.2.1.2.2 _ hm).2.2.2.1
    simp only at this
    omega

end

section
variable [Host] {rt : Runtime} {S S0 k : Nat} {σ0 σ : RtState} {p : BitVec 64} {cap : Nat} {L R : List Blk}
  {m0 : MachineData} {st : MachineState}

/-- **A size that is too large** comes from a large live block, or from a range of `2 ^ 56` CPUs or more. -/
theorem big_of (he : Ent rt S σ0 p cap m0) (hR : σ0.live.Perm (wordsBlk p cap ++ R)) {m : MachineData}
    (hB : Body rt σ0 (wordsBlk p cap) (Wr S m0) R m0 σ (wordsBlk p cap) m)
    (h : 2 ^ 60 ≤ (reg m0 .rsi).toNat + (reg m0 .rdx).toNat ∨ 2 ^ 60 ≤ cap + cap) : BigRange m.dmem ∨ BigCpuRange m0 := by
  have h1 := he.len
  have h2 := he.add
  by_cases h3 : 2 ^ 58 ≤ cap
  · exact .inl (hB.big hR (big_buf hR (by omega)))
  · refine .inr ?_
    unfold BigCpuRange
    omega

omit [Host] in
/-- The range is in two registers that the function does not write. -/
theorem cpus_reg {m m1 : MachineData} (h : BigCpuRange m) (h1 : ∀ r ∈ [Reg64.r13, .rbp], reg m1 r = reg m r) : BigCpuRange m1 := by
  unfold BigCpuRange
  rw [h1 .r13 (by simp), h1 .rbp (by simp)]
  exact h

/-- The overflow's call of `handle_error`. -/
theorem at28 (hp : NativeRustcX64.Placed code k) (he : Ent rt S σ0 p cap m0) (hS : 48 ≤ S)
    (hB : Body rt σ0 (wordsBlk p cap) (Wr S m0) R m0 σ L st.data)
    (hr : rspOf st.data = fr 48 m0 + BitVec.ofNat 64 8) (hw : BigRange st.data.dmem ∨ BigCpuRange st.data)
    (hpc : st.pc = Host.addrOf (k + 28)) : Eventually (step1 Host.exe) (Goal rt S σ0 p cap m0) st := by
  refine wstep (Ws := [(reg m0 .rdi, 16)]) (Rs := []) (j := 31) hp w28 (env_wf he hS hB) hpc (by decide +kernel) rfl
    ⟨rfl, rfl, trivial⟩ ⟨hr, trivial⟩ trivial (fun _ h ↦ nomatch h) trivial trivial [(0, 0, 8)] (by decide +kernel)
    fun lf hlf st1 h hk _ ↦ ?_
  rw [List.mem_singleton] at hlf
  subst hlf
  refine .done _ (.inr (.of_call .cpusSum hp h.2.2 (hw.imp (·.kept hk) fun hw ↦ cpus_reg hw fun r hr ↦ ?_)))
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · exact h.1.regs .r13 (.reg .r13) rfl
  · exact h.1.regs .rbp (.reg .rbp) rfl

/-- The error's call of `handle_error`: RDI is the word at `16` in the frame. -/
theorem at31 (hp : NativeRustcX64.Placed code k) (he : Ent rt S σ0 p cap m0) (hS : 48 ≤ S)
    (hB : Body rt σ0 (wordsBlk p cap) (Wr S m0) R m0 σ L st.data)
    (hr : rspOf st.data = fr 48 m0 + BitVec.ofNat 64 8) {a : BitVec 64}
    (ha : WordAt st.data.dmem (fr 48 m0 + BitVec.ofNat 64 16) 8 a.toNat)
    (hw : a = 0 → BigRange st.data.dmem ∨ BigCpuRange st.data)
    (hpc : st.pc = Host.addrOf (k + 31)) : Eventually (step1 Host.exe) (Goal rt S σ0 p cap m0) st := by
  refine wstep (Ws := [(reg m0 .rdi, 16)]) (Rs := []) (j := 35) hp w31 (env_wf he hS hB) hpc (by decide +kernel) rfl
    ⟨rfl, rfl, trivial⟩ ⟨hr, trivial⟩ trivial (fun _ h ↦ nomatch h) trivial trivial [(0, 0, 8)] (by decide +kernel)
    fun lf hlf st1 h hk _ ↦ ?_
  rw [List.mem_singleton] at hlf
  subst hlf
  have hl : (Sym.load 0 16 8).eval (envR m0 st.data (Host.addrOf (k + 35)).toBitVec) = a :=
    (load_word rfl ha).trans (by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq])
  have hdi : reg st1.data .rdi = a := (h.1.regs .rdi (.load 0 16 8) rfl).trans hl
  refine .done _ (.inr (.of_call .cpusGrow hp h.2.2 ?_))
  by_cases h0 : a = 0
  · refine .inr ((hw h0).imp (·.kept hk) fun hw ↦ cpus_reg hw fun r hr ↦ ?_)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact h.1.regs .r13 (.reg .r13) rfl
    · exact h.1.regs .rbp (.reg .rbp) rfl
  · exact .inl (hdi ▸ h0)

/-- **From `finish_grow`'s return**: `n` words are asked for; its result is at `8` in the frame. -/
theorem back19 (hp : NativeRustcX64.Placed code k) (he : Ent rt S σ0 p cap m0) (hS : 48 ≤ S)
    (hR : σ0.live.Perm (wordsBlk p cap ++ R)) {n : BitVec 64}
    (hB : Body rt σ0 (wordsBlk p cap) (Wr S m0) R m0 σ L st.data) (hf : Fr 48 8 [] pu cs m0 st.data)
    (hbx : reg st.data .rbx = reg m0 .rdi) (h14 : reg st.data .r14 = n) (hpc : st.pc = Host.addrOf (k + 19))
    (hout : (WordAt st.data.dmem (fr 48 m0 + BitVec.ofNat 64 8) 8 1 ∧ ∃ a : BitVec 64,
      WordAt st.data.dmem (fr 48 m0 + BitVec.ofNat 64 16) 8 a.toNat ∧ (a = 0 → BigRange st.data.dmem ∨ BigCpuRange m0)) ∨ ∃ q : BitVec 64,
      L.Perm (wordsBlk q n.toNat) ∧ WordAt st.data.dmem (fr 48 m0 + BitVec.ofNat 64 16) 8 q.toNat ∧
      WordAt st.data.dmem (fr 48 m0 + BitVec.ofNat 64 8) 8 0)
    (h1 : (reg m0 .rsi).toNat + (reg m0 .rdx).toNat ≤ n.toNat) (h2 : cap ≤ n.toNat) (h3 : 0 < n.toNat) :
    Eventually (step1 Host.exe) (Goal rt S σ0 p cap m0) st := by
  refine wstep (Ws := [(reg m0 .rdi, 16)]) (Rs := []) (j := 0) hp w19 (env_wf he hS hB) hpc (by decide +kernel)
    rfl ⟨rfl, rfl, trivial⟩ ⟨hf.rsp, hbx.trans (BitVec.add_zero _).symm, trivial⟩ trivial (fun _ h ↦ nomatch h)
    trivial trivial [(1, 0, 16)] (by decide +kernel) fun lf hlf st1 h hk hs ↦ ?_
  have hB1 := body_leaf he hS hB hk hs (b := 0) rfl (by decide)
  rcases List.mem_cons.mp hlf with rfl | hlf
  · obtain ⟨hm, hc, hpc1⟩ := h
    rcases hout with ⟨-, a, ha, hb⟩ | ⟨q, -, -, hw⟩
    · have hs1 : SameOutside st.data.dmem st1.data.dmem (InLim (envR m0 st.data (Host.addrOf (k + 0)).toBitVec) []) :=
        hm.sameOutside_within (env_wf he hS hB) (by decide +kernel)
      refine at31 hp he hS hB1 ((hm.regs .rsp _ rfl).trans (eval_ptr (sz := 56) rfl 8))
        (ha.of_agree fun i _ ↦ hs1 _ fun ⟨_, h, _⟩ ↦ nomatch h) (fun h0 ↦ (hb h0).imp (·.kept hk) fun hb ↦ cpus_reg hb fun r hr ↦ ?_) hpc1
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact (hm.regs .r13 (.reg .r13) rfl).trans (hf.cs .r13 (by simp [cs]))
      · exact (hm.regs .rbp (.reg .rbp) rfl).trans (hf.cs .rbp (by simp [cs]))
    · -- The result is a block: the other branch.
      have hw' : WordAt st.data.dmem (fr 48 m0 + BitVec.ofNat 64 8) 8 (0#64).toNat := hw
      have h4 : WordAt st.data.dmem (fr 48 m0 + BitVec.ofNat 64 8) 4 (0#64).toNat :=
        wordAt_of_bytes (by decide) fun i hi ↦ by rw [addr_add]; exact hw'.bytes i (by omega)
      have hl : (Sym.load 0 8 4).eval (envR m0 st.data (Host.addrOf (k + 0)).toBitVec) = 0#64 := load_word rfl h4
      have hc' : (SBool.cmp .eq .W32 (.load 0 8 4) (.lit 1)).eval (envR m0 st.data (Host.addrOf (k + 0)).toBitVec) =
        true := hc.1
      rw [SBool.eval, hl] at hc'
      exact absurd (show CmpOp.apply .eq .W32 0#64 (BitVec.ofNat 64 1) = true from hc') (by decide)
  rw [List.mem_singleton] at hlf
  subst hlf
  obtain ⟨hm, hc, hpc1⟩ := h
  rcases hout with ⟨hw, -⟩ | ⟨q, hL, hw, -⟩
  · -- The result is an error: the other branch.
    have hc' : (SBool.cmp .eq .W32 (.load 0 8 4) (.lit 1)).eval (envR m0 st.data (Host.addrOf (k + 0)).toBitVec) =
      false := hc.1
    have hw' : WordAt st.data.dmem (fr 48 m0 + BitVec.ofNat 64 8) 8 (1#64).toNat := hw
    have h4 : WordAt st.data.dmem (fr 48 m0 + BitVec.ofNat 64 8) 4 (1#64).toNat :=
      wordAt_of_bytes (by decide) fun i hi ↦ by rw [addr_add]; exact hw'.bytes i (by omega)
    have hl : (envR m0 st.data (Host.addrOf (k + 0)).toBitVec).load 0 8 4 = 1#64 := load_word rfl h4
    rw [SBool.eval, show (Sym.load 0 8 4).eval (envR m0 st.data (Host.addrOf (k + 0)).toBitVec) = 1#64 from hl] at hc'
    exact absurd (show CmpOp.apply .eq .W32 1#64 (BitVec.ofNat 64 1) = false from hc') (by decide)
  obtain ⟨h4, h5, h6, h7⟩ := hf.back hm rfl (by decide +kernel) (by decide +kernel) saved_all hpc1
  have hlt : ∀ x : BitVec 64, x.toNat < 256 ^ 8 := fun x ↦ Nat.lt_of_lt_of_eq x.isLt (by decide)
  have w0 := word_written hm (r := 1) (o := 0) (n := 8) (b := reg m0 .rdi) (sz := 16) rfl (by decide) (v := .reg .r14)
    (by decide +kernel) (hlt _)
  have w8 := word_written hm (r := 1) (o := 8) (n := 8) (b := reg m0 .rdi) (sz := 16) rfl (by decide)
    (v := .load 0 16 8) (by decide +kernel) (hlt _)
  rw [show (Sym.reg .r14).eval (envR m0 st.data (Host.addrOf (k + 0)).toBitVec) = n from h14,
    show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at w0
  have hq : (Sym.load 0 16 8).eval (envR m0 st.data (Host.addrOf (k + 0)).toBitVec) = q :=
    (load_word rfl hw).trans (by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq])
  rw [hq] at w8
  exact .done _ (.inl ⟨h4, h5, σ, q, n.toNat, hB1.eff hR hL (fun _ h ↦ h) h6 h7, w0, w8, h1, h2, h3⟩)

/-- **The entry**: the new capacity, and `finish_grow`'s call. -/
theorem at0 (hp : NativeRustcX64.Placed code k) (hg : GrowUsizeSpec rt S0) (he : Ent rt S σ0 p cap m0) (hS : 48 + S0 ≤ S) :
    Eventually (step1 Host.exe) (Goal rt S σ0 p cap m0) ⟨m0, Host.addrOf (k + 0)⟩ := by
  have hS' : 48 ≤ S := by omega
  obtain ⟨R, hR⟩ := he.ok.2.1
  have hB0 : Body rt σ0 (wordsBlk p cap) (Wr S m0) R m0 σ0 (wordsBlk p cap) m0 := Body.start he.pre hR
  refine wstep (Ws := [(reg m0 .rdi, 16)]) (Rs := []) (j := 19) hp w0 (st := ⟨m0, Host.addrOf (k + 0)⟩)
    (env_wf he hS' hB0) rfl (by decide +kernel) rfl ⟨rfl, rfl, trivial⟩
    ⟨(BitVec.sub_add_cancel _ _).symm, (BitVec.add_zero _).symm, trivial⟩ trivial (fun _ h ↦ nomatch h) trivial trivial
    [(0, 0, 48)] (by decide +kernel) fun lf hlf st1 h hk hs ↦ ?_
  have hB1 := body_leaf he hS' hB0 hk hs (b := 48) rfl (by decide)
  rcases List.mem_cons.mp hlf with rfl | hlf
  · obtain ⟨hm, hc, hpc1⟩ := h
    have hsum := addC_big (show (SBool.cmp .addC .W64 (.reg .rdx) (.reg .rsi)).eval (envR m0 m0 (Host.addrOf (k + 19)).toBitVec) =
      true from hc.1)
    refine at28 hp he hS' hB1 ((hm.regs .rsp _ rfl).trans (eval_ptr (sz := 56) rfl 8)) ((big_of he hR hB1 (.inl ?_)).imp id
      fun hb ↦ cpus_reg hb fun r hr ↦ ?_) hpc1
    · have h2 : 2 ^ 64 ≤ (reg m0 .rdx).toNat + (reg m0 .rsi).toNat := hsum
      omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact hm.regs .r13 (.reg .r13) rfl
      · exact hm.regs .rbp (.reg .rbp) rfl
  rw [List.mem_singleton] at hlf
  subst hlf
  obtain ⟨hm, hc, hpc1⟩ := h
  have hf1 : Fr 48 0 [] pu cs m0 st1.data := Fr.start he.pre.1 hS' (hdr_win he hB0) he.ok.1.2.1 hm hs rfl rfl
    (by decide +kernel) (by decide +kernel)
  -- The old capacity and address.
  have hcap := cap_lt he
  have hc64 : cap < 2 ^ 64 := by omega
  have e0 : (Sym.load 1 0 8).eval (envR m0 m0 (Host.addrOf (k + 19)).toBitVec) = BitVec.ofNat 64 cap :=
    load_word (BitVec.add_zero _) he.cap0
  have e8 : (Sym.load 1 8 8).eval (envR m0 m0 (Host.addrOf (k + 19)).toBitVec) = p :=
    (load_word rfl he.ptr0).trans (by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq])
  have hsi : reg st1.data .rsi = BitVec.ofNat 64 cap := (hm.regs .rsi _ rfl).trans e0
  have hdx : reg st1.data .rdx = p := (hm.regs .rdx _ rfl).trans e8
  have hcx : reg st1.data .rcx = reg st1.data .r14 := (hm.regs .rcx _ rfl).trans (hm.regs .r14 _ rfl).symm
  have hdi : reg st1.data .rdi = fr 48 m0 + BitVec.ofNat 64 8 := (hm.regs .rdi _ rfl).trans (eval_ptr (sz := 56) rfl 8)
  have hsn : (reg st1.data .rsi).toNat = cap := by rw [hsi, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hc64]
  -- The new one.
  have hN : (reg m0 .rsi).toNat + (reg m0 .rdx).toNat ≤ (reg st1.data .r14).toNat ∧
      cap ≤ (reg st1.data .r14).toNat ∧ 0 < (reg st1.data .r14).toNat ∧ (2 ^ 60 ≤ (reg st1.data .r14).toNat →
        2 ^ 60 ≤ (reg m0 .rsi).toNat + (reg m0 .rdx).toNat ∨ 2 ^ 60 ≤ cap + cap) := by
    have hv := congrArg BitVec.toNat (hm.regs .r14 _ rfl)
    have hsum := addC64 hc.1
    have hdbl : ((Sym.bin .add .W64 (.load 1 0 8) (.load 1 0 8)).eval
        (envR m0 m0 (Host.addrOf (k + 19)).toBitVec)).toNat = cap + cap := by
      rw [add64, e0, toNat_add_of_lt] <;> rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hc64]
      omega
    have h1 := max2 (a := .bin .add .W64 (.reg .rdx) (.reg .rsi)) (b := .bin .add .W64 (.load 1 0 8) (.load 1 0 8))
      (env := envR m0 m0 (Host.addrOf (k + 19)).toBitVec)
    rw [hdbl, hsum] at h1
    have h2 := max4 (a := .ite (.and (.not (.cmp .ult .W64 (.bin .add .W64 (.reg .rdx) (.reg .rsi))
      (.bin .add .W64 (.load 1 0 8) (.load 1 0 8)))) (.not (.cmp .eq .W64 (.bin .add .W64 (.reg .rdx) (.reg .rsi))
      (.bin .add .W64 (.load 1 0 8) (.load 1 0 8))))) (.bin .add .W64 (.reg .rdx) (.reg .rsi))
      (.bin .add .W64 (.load 1 0 8) (.load 1 0 8))) (env := envR m0 m0 (Host.addrOf (k + 19)).toBitVec)
    have h5 := max4_big (a := .ite (.and (.not (.cmp .ult .W64 (.bin .add .W64 (.reg .rdx) (.reg .rsi))
      (.bin .add .W64 (.load 1 0 8) (.load 1 0 8)))) (.not (.cmp .eq .W64 (.bin .add .W64 (.reg .rdx) (.reg .rsi))
      (.bin .add .W64 (.load 1 0 8) (.load 1 0 8))))) (.bin .add .W64 (.reg .rdx) (.reg .rsi))
      (.bin .add .W64 (.load 1 0 8) (.load 1 0 8))) (env := envR m0 m0 (Host.addrOf (k + 19)).toBitVec)
    have h6 := max2_or (a := .bin .add .W64 (.reg .rdx) (.reg .rsi)) (b := .bin .add .W64 (.load 1 0 8) (.load 1 0 8))
      (env := envR m0 m0 (Host.addrOf (k + 19)).toBitVec)
    rw [hdbl, hsum] at h6
    rw [← hv] at h2 h5
    have h3 : (reg m0 .rdx).toNat + (reg m0 .rsi).toNat ≤ _ := h1.1
    have h4 : _ ≤ (reg st1.data .r14).toNat ∧ 0 < (reg st1.data .r14).toNat := h2
    have h7 : 4 < (reg st1.data .r14).toNat → (reg st1.data .r14).toNat = _ := h5
    refine ⟨by omega, by omega, h4.2, fun h8 ↦ ?_⟩
    have h9 := h7 (by omega)
    rcases h6 with h6 | h6
    · have h10 : _ = (reg m0 .rdx).toNat + (reg m0 .rsi).toNat := h6
      exact .inl (by omega)
    · exact .inr (by omega)
  -- The call.
  obtain ⟨ho, hoff⟩ := frame_out (F := 48) (S' := S0) (o := 8) (n := 24) hB1 he.pre he.ok.2.2 hf1.rsp0 hS (by decide)
    (by decide) (by decide)
  have hok : CallOk rt S0 σ0 (wordsBlk p cap) st1.data := hB1.callOk he.ok hf1.rsp0 hS (by decide) hf1.df
    (L' := []) (by rw [List.append_nil])
  refine Eventually.bind (Spec.apply (hg σ0) hpc1.1 ⟨by rw [hdx, hsn]; exact hok, by rw [hdi]; exact ho,
    by rw [hdx, hsn, hdi]; exact hoff, by rw [hcx]; exact hN.2.2.1⟩) fun st2 ⟨h1, h2, σ', hq⟩ ↦ ?_
  rw [hdx, hsn, hdi, hcx] at hq
  have h0 := he.pre.1.1
  have hG : ∀ q, InRange (fr 48 m0 + BitVec.ofNat 64 8) 24 q → Wr S m0 q ∨ InBlks (wordsBlk p cap) q := fun q hq ↦ by
    obtain ⟨i, hi, rfl⟩ := inRange_off hq
    refine .inl (.inl ?_)
    rw [addr_add, scratch_iff h0, fr_off he.pre.1 hS' (by omega)]
    omega
  have hGf : ∀ o, 32 ≤ o → o < 48 + 8 → ¬ InRange (fr 48 m0 + BitVec.ofNat 64 8) 24 (fr 48 m0 + BitVec.ofNat 64 o) :=
    fun o h1 h2 hq ↦ by
      rw [Sym.inRange_iff ho.1.2.1, fr_off he.pre.1 hS' (by omega), fr_off he.pre.1 hS' (by omega)] at hq
      omega
  have fin : ∀ gv, Eff rt S0 σ0 σ' (InRange (fr 48 m0 + BitVec.ofNat 64 8) 24) (wordsBlk p cap) gv st1.data st2.data →
      ((gv = wordsBlk p cap ∧ WordAt st2.data.dmem (fr 48 m0 + BitVec.ofNat 64 8) 8 1 ∧ ∃ a : BitVec 64,
          WordAt st2.data.dmem (fr 48 m0 + BitVec.ofNat 64 16) 8 a.toNat ∧ (a = 0 → 2 ^ 60 ≤ (reg st1.data .r14).toNat)) ∨ ∃ q : BitVec 64,
        gv = wordsBlk q (reg st1.data .r14).toNat ∧
          WordAt st2.data.dmem (fr 48 m0 + BitVec.ofNat 64 16) 8 q.toNat ∧ WordAt st2.data.dmem (fr 48 m0 + BitVec.ofNat 64 8) 8 0) →
      Eventually (step1 Host.exe) (Goal rt S σ0 p cap m0) st2 := fun gv e hw ↦ by
    obtain ⟨hB2, hf2⟩ := eff_next (b := 32) hB1 hf1 he.pre he.ok.2.2 hS (fun _ h ↦ .inl h) (by decide) (by decide)
      (by decide) e h2 (L' := []) (by rw [List.append_nil]) hG hGf
    have hcs : ∀ r, calleeSaved r = true → reg st2.data r = reg st1.data r := e.post.1.1
    refine back19 (n := reg st1.data .r14) hp he hS' hR hB2 hf2
      ((hcs .rbx rfl).trans ((hm.regs .rbx _ rfl).trans (BitVec.add_zero _))) (hcs .r14 rfl) (h1.trans hpc1.2)
      (hw.imp (fun ⟨h3, h4, a, h5, h6⟩ ↦ ⟨h4, a, h5, fun h0 ↦ by
        rw [h3, List.append_nil] at hB2
        exact big_of he hR hB2 (hN.2.2.2 (h6 h0))⟩) fun ⟨q, h3, h4⟩ ↦ ⟨q, by rw [h3, List.append_nil], h4⟩) hN.1 hN.2.1 hN.2.2.1
  rcases hq with ⟨e, hw, a, ha, hb⟩ | ⟨q, e, h0, hw⟩
  · refine fin _ e (.inl ⟨rfl, hw, a, ?_, hb⟩)
    rwa [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, addr_add] at ha
  · refine fin _ e (.inr ⟨q, rfl, ?_, h0⟩)
    rwa [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, addr_add] at hw

/-- **`do_reserve_and_handle` meets its contract**, with 48 bytes of stack besides `finish_grow`'s. -/
theorem reserve_usize_spec (hp : NativeRustcX64.Placed code k) (hg : GrowUsizeSpec rt S0) (hS : 48 + S0 ≤ S) :
    ReserveUsizeSpec rt S := by
  rintro σ0 p cap m0 ⟨h1, h2, h3, h4, h5, h6, h7⟩
  rw [show Kraken.label! reserveUsizeLabel = Host.addrOf (k + 0) from hp.label (j := 0) rfl]
  exact at0 hp hg ⟨h1, h2, h3, h4, h5, h6, h7⟩ hS

#guard_axioms reserve_usize_spec

end

end

end ProverAsm.Runtime.Topo.HashSet.Reserve
