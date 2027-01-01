import ProverX64V3Clmul.Shim.ExecuteJoin.Exit.Words
import ProverX64V3Clmul.Shim.ExecuteJoin.Exit.Ends
import ProverAsm.Heavy

/-!
# The entry's own code after `cpu::execute::execute` returned a run: the copy of the run (x86-64)

**`Now.copy`** (61 to 68): the result has no status, so the code keeps the output's address at 16(%rsp) and copies the run's 296 bytes from 64(%rsp) to 360(%rsp).
-/

namespace ProverX64V3Clmul.Shim.ExecuteExit

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Runtime
open ProverX64V3Clmul.KeccakGkr ProverX64V3Clmul.Shim.ProveExec.Sites
open ProverX64V3Clmul.Shim.Drop (Blk)
open ProverX64V3Clmul.Shim.Drop.Trace (sl Runs)
open ProverX64V3Clmul.Shim.ExecuteJoin (Call)

theorem c61 : Runs (sl ec 61 2) s0 fun S' x ↦ S'.reg .rsp = some (.ptr 0 0) ∧ writesWithin S' [] = true ∧ noCall x = true ∧
    x = .cond (.cmp .eq .W64 (.load 0 64 8) (.lit 18446744073709551615)) ".LLeanvmProverExecute_31" ∧ keepB s0 [.r15] S' = true := by
  decide +kernel

theorem c63 : Runs (sl ec 63 4) s0 fun S' x ↦ S'.reg .rsp = some (.ptr 0 0) ∧ writesWithin S' [(0, 16, 24)] = true ∧ noCall x = true ∧
    x = .fall ∧ S'.mem = [⟨0, 16, 8, .reg .r15⟩] ∧ S'.reg .rdi = some (.ptr 0 360) ∧ S'.reg .rsi = some (.ptr 0 64) ∧ S'.reg .rdx = some (.lit 296) := by
  decide +kernel

theorem c67 : callOk ec 67 (gotS "memcpy@GOTPCREL" "memcpy") "memcpy" = true := by decide +kernel

section
variable [Host] {c : Call} {σ1 : RtState} {m1 : MachineData} {all : List Blk} {k : Nat} {st : MachineState} {R : MachineState → Prop}

/-- What the code writes before the witness is freed: the output's address, and the run's copy. -/
def Xc (c : Call) (q : BitVec 64) : Prop := InRange (c.base + BitVec.ofNat 64 16) 8 q ∨ InRange (c.base + BitVec.ofNat 64 360) 296 q

theorem xc_obj (hc : c.Legal) : ∀ q, Xc c q → scratchRet c.m c.n q := fun q h ↦ by
  rcases h with h | h <;> obtain ⟨i, hi, rfl⟩ := ProverAsm.Runtime.range_exists h <;> rw [add_ofNat_add] <;> exact frm_obj hc (by omega)

theorem xc_iff (hc : c.Legal) {o : Nat} (ho : o < 976) : Xc c (c.base + BitVec.ofNat 64 o) ↔ (16 ≤ o ∧ o < 24) ∨ (360 ≤ o ∧ o < 656) := by
  have h := rsp_facts hc
  unfold Xc
  rw [inRange_num (frm_toNat hc (o := 16) (by omega) (.inl (by omega))) (by omega), inRange_num (frm_toNat hc (o := 360) (by omega) (.inl (by omega))) (by omega), frm_toNat hc (by omega) (.inl ho)]
  omega

/-- **The copy of the run** (61 to 68). -/
theorem Now.copy (S : Start c σ1 st.data all (Xc c)) (hp : Placed ec k) (hpc : st.pc = Host.addrOf (k + 61)) (h0 : wordOf st.data.dmem (c.base + BitVec.ofNat 64 64) 8 ≠ 2 ^ 64 - 1) (h15 : st.data.regs.get64 .r15 = reg c.m .rsi)
    (cont : ∀ st', st'.pc = Host.addrOf (k + 68) → Now c σ1 st.data all (Xc c) [] σ1 st'.data → wordOf st'.data.dmem (c.base + BitVec.ofNat 64 16) 8 = (reg c.m .rsi).toNat →
      (∀ i < 296, st'.data.dmem.get? (c.base + BitVec.ofNat 64 360 + BitVec.ofNat 64 i) = st.data.dmem.get? (c.base + BitVec.ofNat 64 64 + BitVec.ofNat 64 i)) → Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  have hc := S.legal
  have h00 := rsp_facts hc
  have hb := base_toNat hc
  have hS : c.S = c.n - 976 := rfl
  have N := S.now
  refine N.runW S hp c61 rfl (by decide) noWrites (N.wf0 S) N.start0 hpc fun st1 S' x ⟨e', hk⟩ N1 hs1 hm1 hpc1 ↦ ?_
  subst e'
  have hs1 := noWrite_same hs1
  have hcd : (SBool.cmp .eq .W64 (.load 0 64 8) (.lit 18446744073709551615)).eval (En c st.data []) = false := by
    show CmpOp.apply .eq .W64 ((En c st.data []).load 0 64 8) (BitVec.ofNat 64 18446744073709551615) = _
    rw [load_frm, eq64, decide_eq_false_iff_not, ofNat64_inj (ProverX64V3Clmul.Shim.Drop.wordOf8_lt _ _) (by decide)]
    exact h0
  simp only [PcOk, hcd, Bool.false_eq_true, ↓reduceIte] at hpc1
  have h151 : st1.data.regs.get64 .r15 = reg c.m .rsi := (keepB_reg hk N.start0 hm1 .r15 (by simp)).trans h15
  refine N1.runW S hp c63 rfl (by decide) (fun p hp b sz hb q h1 h2 ↦ ?_) (N1.wf0 S) N1.start0 hpc1 fun st2 S2 x ⟨e', hmem, hdi, hsi, hdx⟩ N2 hs2 hm2 hpc2 ↦ ?_
  · rw [List.mem_singleton] at hp
    subst hp
    cases hb
    refine .inr (.inl ?_)
    rw [inRange_num (frm_toNat hc (o := 16) (by omega) (.inl (by omega))) (by omega)]
    dsimp only at h1 h2
    omega
  subst e'
  have hdi2 : reg st2.data .rdi = c.base + BitVec.ofNat 64 360 := (hm2.regs _ _ hdi).trans (ptr_frm _ 360)
  have hsi2 : reg st2.data .rsi = c.base + BitVec.ofNat 64 64 := (hm2.regs _ _ hsi).trans (ptr_frm _ 64)
  have hdx2 : (reg st2.data .rdx).toNat = 296 := by rw [show reg st2.data .rdx = BitVec.ofNat 64 296 from hm2.regs _ _ hdx]; rfl
  have w16 : wordOf st2.data.dmem (c.base + BitVec.ofNat 64 16) 8 = (reg c.m .rsi).toNat := by
    refine (word_written hm2 (r := 0) (o := 16) (b := c.base) rfl (by decide) (v := .reg .r15) (by rw [hmem]; decide)).trans ?_
    exact congrArg BitVec.toNat h151
  -- the bytes of the slot
  have old : ∀ o < 976, ¬ (16 ≤ o ∧ o < 24) → st2.data.dmem.get? (c.base + BitVec.ofNat 64 o) = st.data.dmem.get? (c.base + BitVec.ofNat 64 o) := fun o ho h ↦ by
    refine (hs2 _ ?_).trans (hs1 _ fun h ↦ h)
    rintro ⟨p, hp, b, sz, hb, h1, h2⟩
    rw [List.mem_singleton] at hp
    subst hp
    cases hb
    rw [frm_toNat hc (by omega) (.inl ho)] at h1 h2
    dsimp only at h1 h2
    omega
  have hpre := N2.pt.rtPre hc
  have hlib := contracts_up hc.contracts.1 (show c.rt.budget ≤ c.S by omega)
  refine .step _ _ (got_edge hp (by decide) (by decide +kernel) c67 hpre hpc2) fun cs e ↦ ?_
  have ed : reg cs.data .rdi = c.base + BitVec.ofNat 64 360 := (e.args .rdi (by simp)).trans hdi2
  have es : reg cs.data .rsi = c.base + BitVec.ofNat 64 64 := (e.args .rsi (by simp)).trans hsi2
  have en : (reg cs.data .rdx).toNat = 296 := by rw [show reg cs.data .rdx = reg st2.data .rdx from e.args .rdx (by simp), hdx2]
  have t360 := frm_toNat hc (o := 360) (by omega) (.inl (by omega))
  have t64 := frm_toNat hc (o := 64) (by omega) (.inl (by omega))
  have ofs : ∀ {o : Nat}, 8 ≤ o → o < 976 → ¬ scratchRet st2.data (c.S + 8) (c.base + BitVec.ofNat 64 o) := fun ho8 ho h ↦ by
    rw [scratchRet_iff (by rw [N2.pt.rsp]; omega) (by rw [N2.pt.rsp]; omega), N2.pt.rsp, frm_toNat hc (by omega) (.inl ho)] at h
    omega
  have hmp : ∀ o, o + 296 ≤ 976 → Mapped cs.data.dmem (c.base + BitVec.ofNat 64 o) 296 := fun o ho i hi ↦ by
    rw [add_ofNat_add]
    exact e.kept _ (N2.pt.obj _ (.inl (frm_obj hc (by omega)))).1
  have hcpre : MemcpyPre cs.data := by
    unfold MemcpyPre
    rw [ed, es, en, e.rsp]
    refine ⟨StackOk.mono (e.stack hpre.1) (Nat.zero_le _), hmp 360 (by omega), hmp 64 (by omega), by unfold NoWrap; omega, by unfold NoWrap; omega, ?_, ?_⟩
    · unfold Apart; omega
    · exact slot_apart hpre.1 (by decide) (by unfold NoWrap; omega) fun i hi ↦ by rw [add_ofNat_add]; exact ofs (by omega) (by omega)
  refine Eventually.bind (e.ret_of hlib.1 ⟨hcpre, e.stack hpre.1, .of_rt (.of_push (N2.pt.align hc) e.rsp (e.df.trans N2.pt.df)) (e.rtPre hpre) fun q hq ↦ ?_⟩) fun st' ⟨h1, h2, ⟨⟨d, ⟨_, hby, hso, _⟩, hsc⟩, hkp⟩, hdf⟩ ↦ ?_
  · rw [ed, en] at hq
    obtain ⟨i, hi, rfl⟩ := ProverAsm.Runtime.range_exists hq
    rw [add_ofNat_add]
    exact (N2.pt.obj _ (.inl (frm_obj hc (by omega)))).2
  rw [ed, en] at hso
  rw [ed, es, en] at hby
  -- what the copy leaves alone
  have low : ∀ q, scratch cs.data c.S q ∨ InRange (rspOf st2.data - 8#64) 8 q → scratchRet st2.data (c.S + 8) q := fun q h ↦
    h.elim (fun h ↦ e.scratch_in hpre.1 (LibcWitness.scratch_scratchRet h)) fun h ↦ slot_in hpre.1 h
  have same : ∀ q, ¬ (scratch cs.data c.S q ∨ InRange (rspOf st2.data - 8#64) 8 q) → ¬ InRange (c.base + BitVec.ofNat 64 360) 296 q → st'.data.dmem.get? q = st2.data.dmem.get? q := fun q g1 g2 ↦
    (hsc q fun h ↦ g1 (.inl h)).trans ((hso q g2).trans (e.same q fun h ↦ g1 (.inr h)))
  have frm : ∀ o, 8 ≤ o → o < 360 → st'.data.dmem.get? (c.base + BitVec.ofNat 64 o) = st2.data.dmem.get? (c.base + BitVec.ofNat 64 o) := fun o ho8 ho ↦ by
    refine same _ (fun h ↦ ofs ho8 (by omega) (low _ h)) fun h ↦ ?_
    rw [inRange_num t360 (by omega), frm_toNat hc (by omega) (.inl (by omega))] at h
    omega
  refine cont st' h1 (N2.write S h2 (hdf.trans N2.pt.df.symm) (fun q hq ↦ hkp q (e.kept q hq)) fun q hq ↦ ?_) ?_ fun i hi ↦ ?_
  · refine same q (fun h ↦ hq (.inl ?_)) fun h ↦ hq (.inr (.inr h))
    rw [low_iff hc]
    have e8 : (rspOf cs.data).toNat = c.base.toNat - 8 := by rw [e.rsp, N2.pt.rsp]; exact toNat_sub_of_le (S := 8) (by omega)
    rcases h with h | h
    · rw [scratch_iff (by omega)] at h
      omega
    · rw [N2.pt.rsp, inRange_num (toNat_sub_of_le (S := 8) (by omega)) (by omega)] at h
      omega
  · refine (ProverX64V3Clmul.Shim.Drop.wordOf_eq_of fun i hi ↦ ?_).trans w16
    rw [add_ofNat_add]
    exact frm _ (by omega) (by omega)
  · have hoff : ¬ scratch cs.data c.S (c.base + BitVec.ofNat 64 360 + BitVec.ofNat 64 i) := fun h ↦ by
      have h := low _ (.inl h)
      rw [add_ofNat_add] at h
      exact ofs (by omega) (by omega) h
    have hl : i < (NativeRustcX64.bytesOf cs.data.dmem (c.base + BitVec.ofNat 64 64) 296).length := by simpa [NativeRustcX64.bytesOf] using hi
    refine (hsc _ hoff).trans ((hby i hl).trans ?_)
    have hm := hmp 64 (by omega) i hi
    simp only [NativeRustcX64.bytesOf, List.getElem_map, List.getElem_range]
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hm
    rw [hv, Option.getD_some, ← hv, add_ofNat_add]
    exact (e.same _ fun h ↦ ofs (o := 64 + i) (by omega) (by omega) (low _ (.inr h))).trans (old (64 + i) (by omega) (by omega))

end

end ProverX64V3Clmul.Shim.ExecuteExit
