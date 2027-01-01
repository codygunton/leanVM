module

public import ProverAsm.Runtime.X64.Topology.HashSet.Kit
public import ProverAsm.Runtime.X64.Topology.HashSet.Values
public import ProverAsm.Runtime.X64.Topology.HashSet.GrowWalks
public import ProverAsm.Heavy
public import ProverAsm.Runtime.X64.CallRule
-- The walks' states, whose registers and writes the proofs read.
import all ProverAsm.Runtime.X64.Topology.HashSet.GrowWalks
import ProverAsm.Runtime.X64.CallRuleTac

/-!
# `finish_grow` meets its contract

The size's check, then `realloc` of the old block or `malloc` of the first one. `Mid` is the state between two walks,
`back23` and `back33` the runs from the calls' returns.
-/

namespace ProverAsm.Runtime.Topo.HashSet.Grow

open NativeRustcX64 NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Runtime.Hrk ProverX64V3Clmul.Runtime
open NativeRustcX64.Sym hiding toNat_sub_of_le
open ProverX64V3Clmul.KeccakGkr (stackOk_mapped)
open ProverX64V3Clmul.Std.RawVecInnerFinishGrow3 (code jumpTargets)

@[expose] public section

/-- The old block. -/
abbrev old (m0 : MachineData) : List Blk := wordsBlk (reg m0 .rdx) (reg m0 .rsi).toNat

/-- **The entry**: the contract's precondition. -/
structure Ent [Kraken.Labels] (rt : Runtime) (S : Nat) (σ0 : RtState) (m0 : MachineData) : Prop where
  ok : CallOk rt S σ0 (old m0) m0
  out : OutOk σ0 S m0 (reg m0 .rdi) 24
  off : ∀ i < 24, ¬ InBlks (old m0) (reg m0 .rdi + BitVec.ofNat 64 i)
  pos : 0 < (reg m0 .rcx).toNat

/-- The function's writes. -/
def Wr (S : Nat) (m0 : MachineData) (p : BitVec 64) : Prop := scratch m0 S p ∨ InRange (reg m0 .rdi) 24 p

/-- The pushed registers, and the callee-saved ones the code leaves alone. -/
def pu : List (Reg64 × Nat) := [(.rbx, 8), (.r14, 16), (.r15, 24)]

@[inherit_doc pu]
def cs : List Reg64 := [.rbp, .r12, .r13]

/-- The slots the walks read. -/
def rds [Kraken.Labels] : List Blk := [(gotAddr "malloc", 8), (gotAddr "realloc", 8)]

/-- A walk's environment. -/
abbrev envG [Kraken.Labels] (m0 m : MachineData) (ret : BitVec 64) : Env :=
  wenv 32 m0 [(reg m0 .rdi, 24)] rds m ret

/-- **The state between two walks**, holding the blocks `L`: RBX the result, R14 the size, R15 the word `1`. -/
structure Mid [Kraken.Labels] (rt : Runtime) (S : Nat) (σ0 : RtState) (R : List Blk) (m0 : MachineData)
    (σ : RtState) (L : List Blk) (m : MachineData) : Prop where
  body : Body rt σ0 (old m0) (Wr S m0) R m0 σ L m
  fr : Fr 32 8 [] pu cs m0 m
  rbx : reg m .rbx = reg m0 .rdi
  r14 : (reg m .r14).toNat = 8 * (reg m0 .rcx).toNat
  r15 : reg m .r15 = 1#64

/-- What the function's run reaches: its return. -/
def Goal [Kraken.Labels] (rt : Runtime) (S : Nat) (σ0 : RtState) (m0 : MachineData) (st : MachineState) : Prop :=
  st.pc = retOf m0 ∧ rspOf st.data = rspOf m0 + 8#64 ∧ ∃ σ',
    (Eff rt S σ0 σ' (InRange (reg m0 .rdi) 24) (old m0) (old m0) m0 st.data ∧
      WordAt st.data.dmem (reg m0 .rdi) 8 1 ∧
      ∃ a : BitVec 64, WordAt st.data.dmem (reg m0 .rdi + 8#64) 8 a.toNat ∧ (a = 0 → 2 ^ 60 ≤ (reg m0 .rcx).toNat)) ∨
    ∃ q : BitVec 64, Eff rt S σ0 σ' (InRange (reg m0 .rdi) 24) (old m0) (wordsBlk q (reg m0 .rcx).toNat) m0 st.data ∧
      WordAt st.data.dmem (reg m0 .rdi) 8 0 ∧ WordAt st.data.dmem (reg m0 .rdi + 8#64) 8 q.toNat

end

public section

theorem saved_all (r : Reg64) (h : calleeSaved r = true) : r ∈ cs ∨ r ∈ pu.map (·.1) := by
  cases r <;> first
    | (cases h; done)
    | simp [cs, pu]

section
variable [Kraken.Labels] {rt : Runtime} {S : Nat} {σ0 σ : RtState} {L R : List Blk} {m0 m m1 : MachineData}
  {ret : BitVec 64}

theorem Ent.pre (he : Ent rt S σ0 m0) : RtPre rt S σ0 m0 := he.ok.1.1

theorem Ent.wr (he : Ent rt S σ0 m0) : WrOk σ0 (old m0) m0 (Wr S m0) := WrOk.of he.ok he.out he.off

theorem out_win (he : Ent rt S σ0 m0) (hB : Body rt σ0 (old m0) (Wr S m0) R m0 σ L m) :
    ∀ w ∈ [((reg m0 .rdi, 24) : Blk)], Win S m0 m w := fun w hw ↦ by
  rw [List.mem_singleton] at hw
  subst hw
  exact caller_win hB he.out.1 he.off (Nat.succ_pos _)

theorem env_wf (he : Ent rt S σ0 m0) (hS : 32 ≤ S) (hB : Body rt σ0 (old m0) (Wr S m0) R m0 σ L m) :
    (envG m0 m ret).WFRo := by
  have hs : ∀ r ∈ rds, ∃ l ∈ runtimeSyms, r = (gotAddr l, 8) := fun r hr ↦ by
    simp only [rds, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact ⟨"malloc", by simp [runtimeSyms], rfl⟩
    · exact ⟨"realloc", by simp [runtimeSyms], rfl⟩
  refine wenv_wf he.pre.1 hS (hB.stack he.pre he.ok.2.2) (fun r hr ↦ ?_) (List.pairwise_singleton _ _) fun w hw r hr ↦ ?_
  · rcases List.mem_append.mp hr with h | h
    · exact out_win he hB r h
    · obtain ⟨l, hl, rfl⟩ := hs r h
      exact slot_win he.pre hB.at_ hl
  · rw [List.mem_singleton] at hw
    subst hw
    obtain ⟨l, hl, rfl⟩ := hs r hr
    exact slot_apart he.pre he.out (Nat.succ_pos _) hl

theorem slots_known (h : RtAt rt σ m.dmem) : ∀ w ∈ slots, ∀ i < w.n,
    m.dmem.get? ((envG m0 m ret).base w.r + BitVec.ofNat 64 (w.off + i)) =
      some (byteOf (w.v.eval (envG m0 m ret)) i) := fun w hw ↦ by
  simp only [slots, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl
  · exact slot_known h (l := "malloc") (by simp [runtimeSyms])
  · exact slot_known h (l := "realloc") (by simp [runtimeSyms])

/-- A walk's writes are the function's. -/
theorem body_leaf (he : Ent rt S σ0 m0) (hS : 32 ≤ S) (hB : Body rt σ0 (old m0) (Wr S m0) R m0 σ L m)
    (hk : Kept m.dmem m1.dmem) {b : Nat} {lim : List (Nat × Nat × Nat)}
    (hs : SameOutside m.dmem m1.dmem (InLim (envG m0 m ret) lim)) (hl : limOk b [24] lim = true) (hb : b ≤ 32) :
    Body rt σ0 (old m0) (Wr S m0) R m0 σ L m1 :=
  hB.leaf he.wr he.pre.1 hS (out_win he hB) hk hs hl hb (fun _ h ↦ .inl h) fun w hw p hp ↦ by
    rw [List.mem_singleton] at hw
    subst hw
    exact .inl (.inr hp)

/-- A word of the result that a walk writes. -/
theorem out_word {S1 : SState} (hm : Match (envG m0 m ret) S1 m1) {o : Nat} (ho : o + 8 ≤ 24) {v : Sym}
    (hw : ∀ i < 8, findWrite 1 (o + i) S1.mem = some (v, i)) :
    WordAt m1.dmem (reg m0 .rdi + BitVec.ofNat 64 o) 8 (v.eval (envG m0 m ret)).toNat :=
  word_written hm (r := 1) (b := reg m0 .rdi) (sz := 24) rfl ho hw (Nat.lt_of_lt_of_eq (BitVec.isLt _) (by decide))

theorem out_word0 {S1 : SState} (hm : Match (envG m0 m ret) S1 m1) {v : Sym}
    (hw : ∀ i < 8, findWrite 1 (0 + i) S1.mem = some (v, i)) :
    WordAt m1.dmem (reg m0 .rdi) 8 (v.eval (envG m0 m ret)).toNat := by
  have h := out_word hm (o := 0) (by decide) hw
  rwa [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at h

end

section
variable [Host] {rt : Runtime} {S S0 k : Nat} {σ0 σ : RtState} {L R : List Blk} {m0 : MachineData}
  {st : MachineState} {ret : BitVec 64}

/-- **A return after a call**: the registers, and the effect that gives `L`. -/
theorem ret_leaf (he : Ent rt S σ0 m0) (hS : 32 ≤ S) (hR : σ0.live.Perm (old m0 ++ R)) {m : MachineData}
    (hM : Mid rt S σ0 R m0 σ L m) {S1 : SState} (hm : Match (envG m0 m ret) S1 st.data)
    (hk : Kept m.dmem st.data.dmem)
    (hs : SameOutside m.dmem st.data.dmem (InLim (envG m0 m ret) [(1, 0, 24)]))
    (h1 : S1.reg .rsp = some (.ptr 0 40)) (hpo : poppedOk pu S1 = true) (hcs : keepsAll cs S1 = true)
    (hpc : (Stop.ret (.load 0 32 8)).Ok (envG m0 m ret) k st) {give : List Blk} (hg : L.Perm give) :
    st.pc = retOf m0 ∧ rspOf st.data = rspOf m0 + 8#64 ∧
      Eff rt S σ0 σ (InRange (reg m0 .rdi) 24) (old m0) give m0 st.data := by
  obtain ⟨h3, h4, h5, h6⟩ := hM.fr.back hm h1 hpo hcs saved_all hpc
  exact ⟨h3, h4, (body_leaf he hS hM.body hk hs (b := 0) rfl (by decide)).eff hR hg (fun _ h ↦ h) h5 h6⟩

/-- **From `realloc`'s return.** -/
theorem back23 (hp : NativeRustcX64.Placed code k) (he : Ent rt S σ0 m0) (hS : 32 ≤ S) (hR : σ0.live.Perm (old m0 ++ R))
    (hM : Mid rt S σ0 R m0 σ L st.data) (hpc : st.pc = Host.addrOf (k + 23))
    (h0 : reg st.data .rax = 0 → L.Perm (old m0))
    (h1 : reg st.data .rax ≠ 0 → L.Perm (wordsBlk (reg st.data .rax) (reg m0 .rcx).toNat)) :
    Eventually (step1 Host.exe) (Goal rt S σ0 m0) st := by
  refine wstep (Ws := [(reg m0 .rdi, 24)]) (Rs := rds) (j := 0) hp w23 (env_wf he hS hM.body) hpc
    (by decide +kernel) rfl ⟨rfl, rfl, rfl, rfl, trivial⟩ ⟨hM.fr.rsp, hM.rbx.trans (BitVec.add_zero _).symm, trivial⟩
    ⟨rfl, rfl, trivial⟩ (slots_known hM.body.at_) trivial trivial [(1, 0, 24)] (by decide +kernel)
    fun lf hlf st1 h hk hs ↦ ?_
  rcases List.mem_cons.mp hlf with rfl | hlf
  · obtain ⟨hm, hc, hpc1⟩ := h
    obtain ⟨h3, h4, h5⟩ := ret_leaf he hS hR hM hm hk hs rfl (by decide +kernel) (by decide +kernel) hpc1
      (h0 (zero64 hc.1))
    have w0 := out_word0 hm (v := .reg .r15) (by decide +kernel)
    rw [show (Sym.reg .r15).eval (envG m0 st.data (Host.addrOf (k + 0)).toBitVec) = 1#64 from hM.r15] at w0
    have w8 := out_word hm (o := 8) (by decide) (v := .lit 8) (by decide +kernel)
    exact .done _ ⟨h3, h4, σ, .inl ⟨h5, w0, 8#64, w8, fun h ↦ absurd h (by decide)⟩⟩
  · rw [List.mem_singleton] at hlf
    subst hlf
    obtain ⟨hm, hc, hpc1⟩ := h
    obtain ⟨h3, h4, h5⟩ := ret_leaf he hS hR hM hm hk hs rfl (by decide +kernel) (by decide +kernel) hpc1
      (h1 (ne64 hc.1))
    have w0 := out_word0 hm (v := .lit 0) (by decide +kernel)
    have w8 := out_word hm (o := 8) (by decide) (v := .reg .rax) (by decide +kernel)
    exact .done _ ⟨h3, h4, σ, .inr ⟨reg st.data .rax, h5, w0, w8⟩⟩

/-- **From `malloc`'s return.** -/
theorem back33 (hp : NativeRustcX64.Placed code k) (he : Ent rt S σ0 m0) (hS : 32 ≤ S) (hR : σ0.live.Perm (old m0 ++ R))
    (hM : Mid rt S σ0 R m0 σ L st.data) (hpc : st.pc = Host.addrOf (k + 33))
    (h0 : reg st.data .rax = 0 → L.Perm (old m0))
    (h1 : reg st.data .rax ≠ 0 → L.Perm (wordsBlk (reg st.data .rax) (reg m0 .rcx).toNat)) :
    Eventually (step1 Host.exe) (Goal rt S σ0 m0) st := by
  refine wstep (Ws := [(reg m0 .rdi, 24)]) (Rs := rds) (j := 0) hp w33 (env_wf he hS hM.body) hpc
    (by decide +kernel) rfl ⟨rfl, rfl, rfl, rfl, trivial⟩ ⟨hM.fr.rsp, hM.rbx.trans (BitVec.add_zero _).symm, trivial⟩
    ⟨rfl, rfl, trivial⟩ (slots_known hM.body.at_) trivial trivial [(1, 0, 24)] (by decide +kernel)
    fun lf hlf st1 h hk hs ↦ ?_
  rcases List.mem_cons.mp hlf with rfl | hlf
  · obtain ⟨hm, hc, hpc1⟩ := h
    obtain ⟨h3, h4, h5⟩ := ret_leaf he hS hR hM hm hk hs rfl (by decide +kernel) (by decide +kernel) hpc1
      (h1 (ne64 (not_true hc.1)))
    have w0 := out_word0 hm (v := .lit 0) (by decide +kernel)
    have w8 := out_word hm (o := 8) (by decide) (v := .reg .rax) (by decide +kernel)
    exact .done _ ⟨h3, h4, σ, .inr ⟨reg st.data .rax, h5, w0, w8⟩⟩
  · rw [List.mem_singleton] at hlf
    subst hlf
    obtain ⟨hm, hc, hpc1⟩ := h
    obtain ⟨h3, h4, h5⟩ := ret_leaf he hS hR hM hm hk hs rfl (by decide +kernel) (by decide +kernel) hpc1
      (h0 (zero64 (not_false hc.1)))
    have w0 := out_word0 hm (v := .reg .r15) (by decide +kernel)
    rw [show (Sym.reg .r15).eval (envG m0 st.data (Host.addrOf (k + 0)).toBitVec) = 1#64 from hM.r15] at w0
    have w8 := out_word hm (o := 8) (by decide) (v := .lit 8) (by decide +kernel)
    exact .done _ ⟨h3, h4, σ, .inl ⟨h5, w0, 8#64, w8, fun h ↦ absurd h (by decide)⟩⟩

omit [Host] in
theorem words_some {p : BitVec 64} {n : Nat} (hn : n ≠ 0) : wordsBlk p n = [(p, 8 * n)] :=
  ite_eq_right (by omega)

/-- The state after a call. -/
theorem mid_call (he : Ent rt S σ0 m0) (hS : 32 + S0 ≤ S) {m1 m2 : MachineData} {σ' : RtState}
    (hB : Body rt σ0 (old m0) (Wr S m0) R m0 σ L m1) (hf : Fr 32 0 [] pu cs m0 m1) (hbx : reg m1 .rbx = reg m0 .rdi)
    (h14 : (reg m1 .r14).toNat = 8 * (reg m0 .rcx).toNat) (h15 : reg m1 .r15 = 1#64) {tk gv L' : List Blk}
    (e : Eff rt S0 σ σ' NoG tk gv m1 m2) (hr : rspOf m2 = rspOf m1 + 8#64) (hL : L.Perm (tk ++ L')) :
    Mid rt S σ0 R m0 σ' (gv ++ L') m2 := by
  obtain ⟨h1, h2⟩ := eff_next (b := 8) hB hf he.pre he.ok.2.2 hS (fun _ h ↦ .inl h) (Nat.le_refl _)
    (by decide) (by decide) e hr hL
    (fun _ h ↦ h.elim) fun _ _ _ h ↦ h
  have hc : ∀ r, calleeSaved r = true → reg m2 r = reg m1 r := e.post.1.1
  exact ⟨h1, h2, (hc .rbx rfl).trans hbx, by rw [hc .r14 rfl]; exact h14, (hc .r15 rfl).trans h15⟩

/-- **`malloc`'s call**: there is no old block. -/
theorem at30 (hp : NativeRustcX64.Placed code k) (hmal : MallocSpec rt S0) (he : Ent rt S σ0 m0) (hS : 32 + S0 ≤ S)
    (hR : σ0.live.Perm (old m0 ++ R)) (h0 : old m0 = []) (hM : Mid rt S σ0 R m0 σ [] st.data)
    (hpc : st.pc = Host.addrOf (k + 30)) : Eventually (step1 Host.exe) (Goal rt S σ0 m0) st := by
  have hS' : 32 ≤ S := by omega
  have hn := he.pos
  refine wstep (Ws := [(reg m0 .rdi, 24)]) (Rs := rds) (j := 33) hp w30 (env_wf he hS' hM.body) hpc
    (by decide +kernel) rfl ⟨rfl, rfl, rfl, rfl, trivial⟩ ⟨hM.fr.rsp, hM.rbx.trans (BitVec.add_zero _).symm, trivial⟩
    ⟨rfl, rfl, trivial⟩ (slots_known hM.body.at_) trivial trivial [(0, 0, 8)] (by decide +kernel)
    fun lf hlf st1 h hk hs ↦ ?_
  rw [List.mem_singleton] at hlf
  subst hlf
  obtain ⟨hm, -, hpc1⟩ := h
  have hB1 := body_leaf he hS' hM.body hk hs (b := 8) rfl (by decide)
  have hf1 : Fr 32 0 [] pu cs m0 st1.data := hM.fr.next he.pre.1 hS' (out_win he hM.body) hm hs (b := 8) rfl
    (by decide) rfl (by decide +kernel)
  have e14 : reg st1.data .r14 = reg st.data .r14 := hm.regs .r14 _ rfl
  have hdi : (reg st1.data .rdi).toNat = 8 * (reg m0 .rcx).toNat :=
    (congrArg BitVec.toNat (hm.regs .rdi _ rfl)).trans hM.r14
  refine Eventually.bind (Spec.apply (hmal σ) hpc1.1 ⟨hB1.rtPre he.pre he.ok.2.2 hf1.rsp0 hS, by omega, (by call_rule hf1.df)⟩)
    fun st2 ⟨h1, h2, ⟨σ1, ha⟩, h4⟩ ↦ ?_
  rw [hdi] at ha
  have hM2 := mid_call he hS hB1 hf1 ((hm.regs .rbx _ rfl).trans (BitVec.add_zero _)) (by rw [e14]; exact hM.r14)
    ((hm.regs .r15 _ rfl).trans hM.r15) (Eff.of_allocated ha h4) h2 (L' := []) (List.Perm.refl _)
  refine back33 hp he hS' hR hM2 (h1.trans hpc1.2) (fun hz ↦ ?_) fun hz ↦ ?_
  · rw [ite_eq_left hz, h0]
    exact .refl _
  · rw [ite_eq_right hz, words_some (by omega)]
    exact .refl _

/-- **After the size's check.** -/
theorem at17 (hp : NativeRustcX64.Placed code k) (hmal : MallocSpec rt S0) (hrea : ReallocSpec rt S0) (he : Ent rt S σ0 m0)
    (hS : 32 + S0 ≤ S) (hR : σ0.live.Perm (old m0 ++ R)) (hM : Mid rt S σ0 R m0 σ (old m0) st.data)
    (hsi : reg st.data .rsi = reg m0 .rsi) (hdx : reg st.data .rdx = reg m0 .rdx)
    (hpc : st.pc = Host.addrOf (k + 17)) : Eventually (step1 Host.exe) (Goal rt S σ0 m0) st := by
  have hS' : 32 ≤ S := by omega
  have hn := he.pos
  refine wstep (Ws := [(reg m0 .rdi, 24)]) (Rs := rds) (j := 23) hp w17 (env_wf he hS' hM.body) hpc
    (by decide +kernel) rfl ⟨rfl, rfl, rfl, rfl, trivial⟩ ⟨hM.fr.rsp, hM.rbx.trans (BitVec.add_zero _).symm, trivial⟩
    ⟨rfl, rfl, trivial⟩ (slots_known hM.body.at_) trivial trivial [(0, 0, 8)] (by decide +kernel)
    fun lf hlf st1 h hk hs ↦ ?_
  have hB1 := body_leaf he hS' hM.body hk hs (b := 8) rfl (by decide)
  rcases List.mem_cons.mp hlf with rfl | hlf
  · obtain ⟨hm, hc, hpc1⟩ := h
    have hz : reg m0 .rsi = 0 := hsi.symm.trans (zero64 hc.1)
    have h0 : old m0 = [] := ite_eq_left (by rw [hz]; rfl)
    have hf1 : Fr 32 8 [] pu cs m0 st1.data := hM.fr.next he.pre.1 hS' (out_win he hM.body) hm hs (b := 8) rfl
      (by decide) rfl (by decide +kernel)
    have e14 : reg st1.data .r14 = reg st.data .r14 := hm.regs .r14 _ rfl
    rw [h0] at hB1
    refine at30 (σ := σ) hp hmal he hS hR h0 ⟨?_, hf1, (hm.regs .rbx _ rfl).trans (BitVec.add_zero _),
      by rw [e14]; exact hM.r14, (hm.regs .r15 _ rfl).trans hM.r15⟩ hpc1
    rw [h0]
    exact hB1
  · rw [List.mem_singleton] at hlf
    subst hlf
    obtain ⟨hm, hc, hpc1⟩ := h
    have hz : reg m0 .rsi ≠ 0 := fun h ↦ ne64 hc.1 (hsi.trans h)
    have hz' : (reg m0 .rsi).toNat ≠ 0 := fun h ↦ hz (BitVec.eq_of_toNat_eq h)
    have h0 : old m0 = [(reg m0 .rdx, 8 * (reg m0 .rsi).toNat)] := words_some hz'
    have hf1 : Fr 32 0 [] pu cs m0 st1.data := hM.fr.next he.pre.1 hS' (out_win he hM.body) hm hs (b := 8) rfl
      (by decide) rfl (by decide +kernel)
    have e14 : reg st1.data .r14 = reg st.data .r14 := hm.regs .r14 _ rfl
    have hdi : reg st1.data .rdi = reg m0 .rdx := (hm.regs .rdi _ rfl).trans hdx
    have hsz : (reg st1.data .rsi).toNat = 8 * (reg m0 .rcx).toNat :=
      (congrArg BitVec.toNat (hm.regs .rsi _ rfl)).trans hM.r14
    have hL : (reg m0 .rdx, 8 * (reg m0 .rsi).toNat) ∈ old m0 := by rw [h0]; exact List.mem_singleton_self _
    have hbk := hB1.blk he.pre he.ok.2.2 hf1.rsp0 hS hL
    refine Eventually.bind (Spec.apply (hrea σ (8 * (reg m0 .rsi).toNat)) hpc1.1
      ⟨hB1.rtPre he.pre he.ok.2.2 hf1.rsp0 hS, by rw [hdi]; exact hB1.mem_live hL, by rw [hdi]; exact hbk.1,
        by rw [hdi]; exact hbk.2.1, by rw [hdi]; exact fun i hi ↦ (hbk.2.2 i hi).2, by omega, (by call_rule hf1.df)⟩)
      fun st2 ⟨h1, h2, ⟨σ1, ha, hh⟩, h4⟩ ↦ ?_
    rw [hdi, hsz] at ha
    have hM2 := mid_call he hS hB1 hf1 ((hm.regs .rbx _ rfl).trans (BitVec.add_zero _)) (by rw [e14]; exact hM.r14)
      ((hm.regs .r15 _ rfl).trans hM.r15) (Eff.of_realloc (q := reg st2.data .rax) (n := 8 * (reg m0 .rcx).toNat) hh h4
        (ha.imp id fun ⟨a1, a2, a3, _, _, a6⟩ ↦ ⟨a1, a2, a3, a6⟩)) h2 (L' := []) (List.Perm.of_eq h0)
    refine back23 hp he hS' hR hM2 (h1.trans hpc1.2) (fun hz ↦ ?_) fun hz ↦ ?_
    · rw [ite_eq_left hz, h0]
      exact .refl _
    · rw [ite_eq_right hz, words_some (by omega)]
      exact .refl _

omit [Host] in
/-- **The size's check** fails only for `2 ^ 60` words or more. -/
theorem size_big [Kraken.Labels] {env : Env} {x y s n : Sym} (hs : (n.eval env).toNat < 2 ^ 61 → (s.eval env).toNat = 8 * (n.eval env).toNat)
    (h : (SBool.cmp .eq .W8 (.bin .or .W8 (.bin .merge .W8 x
      (.ite (.and (.not (.cmp .ult .W64 s (.lit 9223372036854775800))) (.not (.cmp .eq .W64 s (.lit 9223372036854775800)))) (.lit 1) (.lit 0)))
      (.bin .merge .W8 y (.ite (.not (.cmp .eq .W64 (.bin .shr .W64 n (.lit 61)) (.lit 0))) (.lit 1) (.lit 0)))) (.lit 0)).eval env = false) :
    2 ^ 60 ≤ (n.eval env).toNat := by
  rw [or_flags, Bool.and_eq_false_iff, Bool.not_eq_false', Bool.not_eq_false'] at h
  refine Classical.byContradiction fun hc ↦ ?_
  rcases h with h | h
  · have h2 := max_lt h
    rw [hs (by omega), show ((Sym.lit 9223372036854775800).eval env).toNat = 2 ^ 63 - 8 by
      show (BitVec.ofNat 64 9223372036854775800).toNat = _; decide] at h2
    omega
  · refine of_decide_eq_false (eq64.symm.trans (not_true h)) (BitVec.eq_of_toNat_eq ?_)
    simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]
    show (n.eval env >>> 61).toNat = 0
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    exact Nat.div_eq_of_lt (by omega)

/-- **The entry**: the size's check. -/
theorem at0 (hp : NativeRustcX64.Placed code k) (hmal : MallocSpec rt S0) (hrea : ReallocSpec rt S0) (he : Ent rt S σ0 m0)
    (hS : 32 + S0 ≤ S) : Eventually (step1 Host.exe) (Goal rt S σ0 m0) ⟨m0, Host.addrOf (k + 0)⟩ := by
  have hS' : 32 ≤ S := by omega
  obtain ⟨R, hR⟩ := he.ok.2.1
  have hB0 : Body rt σ0 (old m0) (Wr S m0) R m0 σ0 (old m0) m0 := Body.start he.pre hR
  refine wstep (Ws := [(reg m0 .rdi, 24)]) (Rs := rds) (j := 0) hp w0 (st := ⟨m0, Host.addrOf (k + 0)⟩)
    (env_wf he hS' hB0) rfl (by decide +kernel) rfl ⟨rfl, rfl, rfl, rfl, trivial⟩
    ⟨(BitVec.sub_add_cancel _ _).symm, (BitVec.add_zero _).symm, trivial⟩ ⟨rfl, rfl, trivial⟩ (slots_known hB0.at_)
    trivial trivial [(0, 0, 32), (1, 0, 24)] (by decide +kernel) fun lf hlf st1 h hk hs ↦ ?_
  have hB1 := body_leaf he hS' hB0 hk hs (b := 32) rfl (by decide)
  rcases List.mem_cons.mp hlf with rfl | hlf
  · obtain ⟨hm, hc, hpc1⟩ := h
    have hf1 : Fr 32 8 [] pu cs m0 st1.data := Fr.start he.pre.1 hS' (out_win he hB0) he.ok.1.2.1 hm hs rfl rfl
      (by decide +kernel) (by decide +kernel)
    exact at17 hp hmal hrea he hS hR ⟨hB1, hf1, (hm.regs .rbx _ rfl).trans (BitVec.add_zero _),
      (congrArg BitVec.toNat (hm.regs .r14 _ rfl)).trans (mul8 (fits hc.1)), hm.regs .r15 _ rfl⟩ (hm.regs .rsi _ rfl)
      (hm.regs .rdx _ rfl) hpc1
  · -- The size overflows.
    rw [List.mem_singleton] at hlf
    subst hlf
    obtain ⟨hm, hc, hpc1⟩ := h
    have w8 := out_word hm (o := 8) (by decide) (v := .lit 0) (by decide +kernel)
    have hra : (Sym.load 0 32 8).eval (envG m0 m0 (Host.addrOf (k + 0)).toBitVec) = (retOf m0).toBitVec := by
      refine (load_word (a := rspOf m0) (BitVec.sub_add_cancel _ _) (wordAt_ret fun i hi ↦ ?_)).trans
        (by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq])
      have h1 := frame_scr he.pre.1 hS' (i := 32 + i) (by omega)
      rw [← addr_add, show fr 32 m0 + BitVec.ofNat 64 32 = rspOf m0 from BitVec.sub_add_cancel _ _] at h1
      exact stackOk_mapped he.pre.1 h1
    have w0 := out_word0 hm (v := .lit 1) (by decide +kernel)
    refine .done _ ⟨?_, ?_, σ0, .inl ⟨hB1.eff hR (.refl _) (fun _ h ↦ h) (fun r hr ↦ ?_)
      (hm.df.trans he.ok.1.2.1), w0, 0#64, w8, fun _ ↦ size_big mul8 hc.1⟩⟩
    · refine (show st1.pc = Int64.ofBitVec _ from hpc1).trans ?_
      rw [hra]
      exact Int64.ofBitVec_toBitVec _
    · refine (hm.regs .rsp _ rfl).trans ((eval_ptr (sz := 40) rfl 40).trans ?_)
      show rspOf m0 - BitVec.ofNat 64 32 + BitVec.ofNat 64 (32 + 8) = _
      rw [BitVec.ofNat_add, ← BitVec.add_assoc, BitVec.sub_add_cancel]
    · refine hm.regs r (.reg r) ?_
      cases r <;> first
        | (cases hr; done)
        | rfl

/-- **`finish_grow` meets its contract**, with 32 bytes of stack besides its calls' `S0`. -/
theorem grow_usize_spec (hp : NativeRustcX64.Placed code k) (hmal : MallocSpec rt S0) (hrea : ReallocSpec rt S0)
    (hS : 32 + S0 ≤ S) : GrowUsizeSpec rt S := by
  rintro σ0 m0 ⟨h1, h2, h3, h4⟩
  rw [show Kraken.label! growUsizeLabel = Host.addrOf (k + 0) from hp.label (j := 0) rfl]
  exact at0 hp hmal hrea ⟨h1, h2, h3, h4⟩ hS

#guard_axioms grow_usize_spec

end

end

end ProverAsm.Runtime.Topo.HashSet.Grow
