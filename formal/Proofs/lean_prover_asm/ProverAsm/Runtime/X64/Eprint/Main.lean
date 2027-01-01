module

public import ProverAsm.Runtime.X64.Eprint.Frame
public import ProverAsm.Runtime.X64.CallRule
import ProverAsm.Runtime.X64.Hrk.Steps
import ProverAsm.Heavy
import all ProverAsm.Runtime.X64.Eprint.Walks
import ProverAsm.Runtime.X64.CallRuleTac

/-!
# `__eprint` meets its contract

From the pinned code of `__eprint`, `__tls_get_addr`'s contract with its procedure linkage table entry, and the premise for
`core::fmt::write`:

- **`eprint_returnsOrFails`**: `EprintReturnsOrFails`.
- **`eprint_cause`**: the same with the cause of the stop, a failed `write` on a run from the entry to it (`AtStderrCause`).
- **`eprint_at`**: one given execution returns from `__eprint`, or it is at the stop after a `write` that it made and that failed
  (`StderrAt`), or it never returns from `core::fmt::write`.
- `stderr_stop_label`: the stop's return address is the label `.LStdioEprint_15`.

`to_write` and `ret_ok`, `stop_ok` are the code before and after the call of `core::fmt::write`. Stack: 112 bytes and `S0`, what each
callee may use.
-/

namespace ProverAsm.Runtime.Eprint

open NativeRustcX64 NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Runtime.Hrk ProverX64V3Clmul.Runtime
open ProverAsm.Statement.Commit.X64
open NativeRustcX64.Sym hiding toNat_sub_of_le
open ProverX64V3Clmul.KeccakGkr (toNat_sub_of_le toNat_add_of_lt scratchRet_iff scratch_iff stackOk_mapped)
open ProverX64V3Clmul.DispKit (Runs BackFrom Trace eventually_runsBy)
open ProverX64V3Clmul.Runtime.StdioEprint (code jumpTargets entryLabel)

public section

variable [Host] {rt : Runtime} {S S0 : Nat} {σ0 σ σ' : RtState} {tb e : BitVec 64} {M : Message} {m0 m : MachineData} {k : Nat}

/-- **To the call of `__tls_get_addr`**: the caller's registers saved, the message kept in R14 and RBX. -/
private theorem to_tls (E : EprintPre rt S σ0 tb M m0) (hS : 112 ≤ S) (hp : NativeRustcX64.Placed code k) :
    Eventually (step1 Host.exe) (fun st ↦ st.pc = Kraken.label! "__tls_get_addr@PLT" ∧ retOf st.data = Host.addrOf (k + 15) ∧
      Mid rt S σ0 tb m0 σ0 st.data ∧ Run rt σ0 σ0 (scratch m0 S) m0 st.data ∧ reg st.data .rsp = fr m0 ∧
      reg st.data .r14 = M.tpl ∧ reg st.data .rbx = M.args ∧ reg st.data .rdi = addrOf idIndexLabel) ⟨m0, Host.addrOf (k + 0)⟩ := by
  have h1 := E.call.1.1.1
  have h2 := E.call.1.1.2.1
  have hf : (fr m0).toNat = (rspOf m0).toNat - 112 := toNat_sub_of_le (S := 112) (Nat.le_trans hS h1)
  let env : Env := Env.ofMachine m0 [(fr m0, 120)] (fun _ ↦ 0) (Host.addrOf (k + 15)).toBitVec
  have hwf : env.WFRo := wfRo_split [(fr m0, 120)] [] rfl rfl (fun r hr ↦ by
    simp only [List.append_nil, List.mem_singleton] at hr
    subst hr
    exact ⟨fun i hi ↦ (E.stack (E.frame hS hi).2).1, E.fr_wrap hS⟩) (List.pairwise_singleton _ _) nofun
  have hm : Match env entryS m0 := match_ofMachine ⟨rfl, trivial⟩ ⟨by
    show rspOf m0 = rspOf m0 - 112#64 + 112#64
    rw [BitVec.sub_add_cancel], trivial⟩ (labels := []) trivial (bounds := []) trivial (aliases := []) trivial
  refine walk_run hp wEntry hwf (rets_ok (j := 15) rfl rfl) rfl hm [(0, 0, 112)] (fun lf hlf ↦ ?_) fun lf hlf st h hk hs ↦ ?_ <;>
    rw [List.mem_singleton] at hlf <;> subst hlf
  · rfl
  have hs' : SameOutside m0.dmem st.data.dmem (scratch m0 S) := hs.mono fun p ⟨q, hq, b, sz, hb, h4, h5⟩ ↦ by
    rw [List.mem_singleton] at hq
    subst hq
    cases hb
    rw [scratch_iff h1]
    simp only at h4 h5
    omega
  have hw : ∀ p, scratch m0 S p → Wr tb S m0 p := fun p ↦ .inl
  have hr : Run rt σ0 σ0 (scratch m0 S) m0 st.data := Run.of_writes ⟨E.call.1.2.1, E.call.1.2.2.1, E.call.1.2.2.2.2.1⟩ hk hs'
    (fun p hp ↦ (E.wr (hw p hp)).2.1) (fun p hp ↦ (E.wr (hw p hp)).1) (fun l hl i hi h ↦ (E.wr (hw _ h)).2.2 l hl i hi rfl)
    (.inl fun i hi ↦ hs' _ fun h ↦ (E.stat (stat_os (inRange_at E.os_wrap hi))).2.2.1 (E.ret_iff.mpr (by
      have h : scratch m0 S (addrOf hrkOsFunctions + BitVec.ofNat 64 i) := h
      rw [scratch_iff h1] at h
      omega)))
  have wr : ∀ (o : Nat) (r : Reg64), o + 8 ≤ 120 → (∀ i < 8, findWrite 0 (o + i) wEntry.S0.mem = some (.reg r, i)) →
      WordAt st.data.dmem (fr m0 + BitVec.ofNat 64 o) 8 (reg m0 r).toNat := fun o r ho hw ↦
    word_written h.1 (r := 0) (o := o) (n := 8) (b := fr m0) (sz := 120) rfl ho hw (Nat.lt_of_lt_of_eq (BitVec.isLt _) (by decide))
  refine .done _ ⟨h.2.2.1, h.2.2.2, ⟨hr.mono hw, h.1.regs .rbp _ rfl, h.1.regs .r13 _ rfl, h.1.df.trans E.call.2.1, fun q hq ↦ ?_⟩, hr,
    (h.1.regs .rsp _ rfl).trans (BitVec.add_zero _), (h.1.regs .r14 _ rfl).trans E.rdi, (h.1.regs .rbx _ rfl).trans E.rsi,
    h.1.regs .rdi _ rfl⟩
  simp only [saves, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact wr 72 .rbx (by decide) (by decide +kernel)
  · exact wr 80 .r12 (by decide) (by decide +kernel)
  · exact wr 88 .r14 (by decide) (by decide +kernel)
  · exact wr 96 .r15 (by decide) (by decide +kernel)
  · exact wr 104 .rbp (by decide) (by decide +kernel)
  · have e0 : fr m0 + BitVec.ofNat 64 112 = rspOf m0 := BitVec.sub_add_cancel _ _
    have hb : ∀ i < 8, rspOf m0 + BitVec.ofNat 64 i = fr m0 + BitVec.ofNat 64 (112 + i) := fun i _ ↦ by rw [← e0, addr_add]
    simp only [e0]
    refine (wordAt_ret fun i hi ↦ ?_).of_off hs' fun i hi hx ↦ ?_ <;> rw [hb i hi] at *
    · exact (E.stack (E.frame hS (by omega)).2).1
    · rw [scratch_iff h1, (E.frame hS (o := 112 + i) (by omega)).1] at hx
      omega

/-- What the walk's leaf at the call of `core::fmt::write` has. -/
private structure LeafOk (S1 : SState) : Prop where
  rsp : S1.reg .rsp = some (.ptr 0 0)
  rbp : S1.reg .rbp = some (.ptr 0 104)
  r13 : S1.reg .r13 = some (.reg .r13)
  rdi : S1.reg .rdi = some (.ptr 0 32)
  rsi : S1.reg .rsi = some (.label adapterVtable)
  rdx : S1.reg .rdx = some (.reg .r14)
  rcx : S1.reg .rcx = some (.reg .rbx)
  writer : ∀ i < 8, findWrite 0 (32 + i) S1.mem = some (.ptr 0 64, i)
  error : ∀ i < 8, findWrite 0 (40 + i) S1.mem = some (.lit 0, i)
  ptr : ∀ i < 8, findWrite 0 (64 + i) S1.mem = some (.label stderrLabel, i)
  futex : ∀ i < 4, findWrite 1 (8 + i) S1.mem = some (.lit 1, i)
  count : ∀ i < 4, findWrite 1 (12 + i) S1.mem = some (.lit 1, i)

omit [Host] in
private theorem ok2 : LeafOk wLock.S2 := by constructor <;> decide +kernel
omit [Host] in
private theorem ok3 : LeafOk wLock.S3 := by constructor <;> decide +kernel

omit [Host] in
private theorem ids2 : (∀ i < 8, findWrite 2 (0 + i) wLock.S2.mem = some (.bin .add .W64 (.var 1) (.lit 1), i)) ∧
    ∀ i < 8, findWrite 3 (0 + i) wLock.S2.mem = some (.bin .add .W64 (.var 1) (.lit 1), i) := by decide +kernel

/-- **From the return of `__tls_get_addr` to the call of `core::fmt::write`.** -/
private theorem to_lock (E : EprintPre rt S σ0 tb M m0) (hS : 112 ≤ S) (hp : NativeRustcX64.Placed code k) {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + 15)) (hM : Mid rt S σ0 tb m0 σ st.data) (hq : Run rt σ0 σ (scratch m0 S) m0 st.data)
    (hsp : reg st.data .rsp = fr m0 + 8#64) (h14 : reg st.data .r14 = M.tpl) (hbx : reg st.data .rbx = M.args)
    (hax : reg st.data .rax = tb) :
    Eventually (step1 Host.exe) (fun st ↦ st.pc = Kraken.label! fmtWriteLabel ∧ retOf st.data = Host.addrOf (k + 59) ∧
      Locked rt S σ0 tb M m0 σ st.data) st := by
  have h1 := E.call.1.1.1
  have hz : ∀ {a : BitVec 64}, a + BitVec.ofNat 64 0 = a := BitVec.add_zero _
  -- the statics are as at the entry
  have hst : ∀ {r : BitVec 64 × Nat}, r ∈ eprintStatics tb → ∀ {o n v : Nat}, o + n ≤ r.2 → WordAt m0.dmem (r.1 + BitVec.ofNat 64 o) n v →
      WordAt st.data.dmem (r.1 + BitVec.ofNat 64 o) n v := fun {r} hr {o n v} ho h ↦
    E.word_stat (Run.refl E.call.1) hq hr ho (fun p _ hs hw ↦ (E.stat hs).2.2.1 (E.ret_iff.mpr (by
      rw [scratch_iff h1] at hw
      omega))) h
  generalize hi : wordOf m0.dmem (idCell tb) 8 = i
  generalize hc : wordOf m0.dmem (addrOf counterLabel) 8 = c
  have hil : i < 2 ^ 64 := hi ▸ Nat.lt_of_lt_of_eq (wordOf_lt_pow _ _ _) (by decide)
  have hcl : c < 2 ^ 64 := hc ▸ Nat.lt_of_lt_of_eq (wordOf_lt_pow _ _ _) (by decide)
  have wi : WordAt st.data.dmem (idCell tb + BitVec.ofNat 64 0) 8 i :=
    hst (r := (idCell tb, 8)) (.tail _ (.head _)) (Nat.le_refl _) (by rw [hz]; exact ⟨(E.statics.bytes _ (.tail _ (.head _))).1, hi⟩)
  have wc : WordAt st.data.dmem (addrOf counterLabel + BitVec.ofNat 64 0) 8 c :=
    hst (r := (addrOf counterLabel, 8)) (.tail _ (.tail _ (.head _))) (Nat.le_refl _) (by
      rw [hz]; exact ⟨(E.statics.bytes _ (.tail _ (.tail _ (.head _)))).1, hc⟩)
  have wl0 := hst (r := (addrOf stderrLabel, 24)) (.head _) (o := 0) (n := 8) (show _ ≤ 24 by decide) (by rw [hz]; exact E.free.owner)
  have wl1 := hst (r := (addrOf stderrLabel, 24)) (.head _) (o := 8) (n := 4) (show _ ≤ 24 by decide) E.free.futex
  have wl2 := hst (r := (addrOf stderrLabel, 24)) (.head _) (o := 12) (n := 4) (show _ ≤ 24 by decide) E.free.count
  have wl3 := hst (r := (addrOf stderrLabel, 24)) (.head _) (o := 16) (n := 8) (show _ ≤ 24 by decide) E.free.borrow
  let vs : Nat → BitVec 64 := fun j ↦ if j = 0 then BitVec.ofNat 64 i else BitVec.ofNat 64 c
  let env := envAt tb m0 st.data vs (Host.addrOf (k + 59)).toBitVec
  have hwf : env.WFRo := E.env_wf hS hM.run
  have ofn : ∀ {x : Nat}, x < 2 ^ 64 → (BitVec.ofNat 64 x).toNat = x := fun h ↦ by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]
  have hm : Match env lockS st.data :=
    { match_ofMachine (m := st.data) (regions := rgs tb m0) (vars := vs) (ret := (Host.addrOf (k + 59)).toBitVec)
        (sregions := [120, 24, 8, 8]) (known := [(.rsp, .ptr 0 8), (.rbp, .ptr 0 104)])
        (labels := [(stderrLabel, 1), (counterLabel, 3)]) (bounds := [])
        (aliases := [(.bin .add .W64 (.reg .rax) (.label idOffsetLabel), 2, 0)]) ⟨rfl, rfl, rfl, rfl, trivial⟩
        ⟨hsp, hM.rbp, trivial⟩ ⟨rfl, rfl, trivial⟩ trivial ⟨by
          beta_reduce
          rw [add64]
          show reg st.data .rax + addrOf idOffsetLabel = idCell tb + BitVec.ofNat 64 0
          rw [hax, hz]
          rfl, trivial⟩ with
      known := fun w hw ↦ by
        change w ∈ [(⟨2, 0, 8, .var 0⟩ : Write), ⟨3, 0, 8, .var 1⟩, ⟨1, 0, 8, .lit 0⟩, ⟨1, 8, 4, .lit 0⟩, ⟨1, 12, 4, .lit 0⟩] at hw
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
        rcases hw with rfl | rfl | rfl | rfl | rfl
        · exact WordAt.bytes (x := BitVec.ofNat 64 i) (by rw [ofn hil]; exact wi)
        · exact WordAt.bytes (x := BitVec.ofNat 64 c) (by rw [ofn hcl]; exact wc)
        · exact WordAt.bytes (x := 0#64) wl0
        · exact WordAt.bytes (x := 0#64) wl1
        · exact WordAt.bytes (x := 0#64) wl2 }
  -- what each of the two leaves gives
  have key : ∀ {S1 : SState} {st1 : MachineState}, LeafOk S1 → Match env S1 st1.data → Run rt σ σ (Own tb m0) st.data st1.data →
      IdStep tb m0.dmem st1.data.dmem → Locked rt S σ0 tb M m0 σ st1.data := fun {S1 st1} ho h hr hid ↦ by
    have w0 : ∀ (o : Nat) (x : Sym), o + 8 ≤ 120 → (∀ i < 8, findWrite 0 (o + i) S1.mem = some (x, i)) →
        WordAt st1.data.dmem (fr m0 + BitVec.ofNat 64 o) 8 (x.eval env).toNat := fun o x ho hw ↦
      word_written h (r := 0) (o := o) (n := 8) (b := fr m0) (sz := 120) rfl ho hw (Nat.lt_of_lt_of_eq (BitVec.isLt _) (by decide))
    have w1 : ∀ (o : Nat), o + 4 ≤ 24 → (∀ i < 4, findWrite 1 (o + i) S1.mem = some (.lit 1, i)) →
        WordAt st1.data.dmem (addrOf stderrLabel + BitVec.ofNat 64 o) 4 1 := fun o ho hw ↦
      word_written h (r := 1) (o := o) (n := 4) (b := addrOf stderrLabel) (sz := 24) rfl ho hw (by
        show (BitVec.ofNat 64 1).toNat < _
        decide)
    refine ⟨E.mid hS hM hr (fun p ↦ E.own_wr hS) (fun p ↦ E.own_hi) (h.regs .rbp _ ho.rbp) ((h.regs .r13 _ ho.r13).trans hM.r13)
      (h.df.trans hM.df), ⟨w0 64 _ (by decide) ho.ptr, w1 8 (by decide) ho.futex, w1 12 (by decide) ho.count, ?_, hid⟩,
      (h.regs .rsp _ ho.rsp).trans (BitVec.add_zero _), h.regs .rdi _ ho.rdi, h.regs .rsi _ ho.rsi,
      (h.regs .rdx _ ho.rdx).trans h14, (h.regs .rcx _ ho.rcx).trans hbx, w0 32 _ (by decide) ho.writer, w0 40 _ (by decide) ho.error⟩
    refine E.word_stat hM.run hr (r := (addrOf stderrLabel, 24)) (.head _) (o := 16) (show _ ≤ 24 by decide) (fun p hp hs hw ↦ ?_) wl3
    have hlw := E.lock_wrap
    rcases hw with hw | hw | hw
    · exact (E.stat hs).2.2.1 (E.ret_iff.mpr (by omega))
    · unfold NoWrap at hlw
      simp only at hp
      rw [Sym.inRange_iff (by rw [toNat_add_of_lt (by omega)]; omega), toNat_add_of_lt (by omega)] at hp
      rw [Sym.inRange_iff (by omega)] at hw
      omega
    · have hl := E.off_lock (E.borrow_lock hp)
      exact hw.2.elim hl.1 hl.2.1
  have ev0 : (Sym.bin .and .W64 (.var 0) (.var 0)).eval env = BitVec.ofNat 64 i := and64
  have ze : (Sym.lit 0).eval env = 0#64 := rfl
  have zi : BitVec.ofNat 64 i = 0#64 ↔ i = 0 := ⟨fun h ↦ by rw [← ofn hil, h]; rfl, fun h ↦ h ▸ rfl⟩
  have hcf : i = 0 → c + 1 < 2 ^ 64 := hi ▸ hc ▸ E.ids
  have ev1 : (Sym.bin .add .W64 (.var 1) (.lit 1)).eval env = BitVec.ofNat 64 (c + 1) := by
    rw [add64, BitVec.ofNat_add]
    rfl
  refine walk_cases hp wLock hwf (rets_ok (j := 59) rfl rfl) hpc hm fun lf hlf st1 h ↦ ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hlf
  rcases hlf with rfl | rfl | rfl | rfl | rfl
  · -- the ids used up
    have h2 := h.2.1.2.1
    beta_reduce at h2
    rw [eq64, ev0, ze, decide_eq_true_eq, zi] at h2
    have h3 := h.2.1.1
    beta_reduce at h3
    rw [eq64, neg1, decide_eq_true_eq] at h3
    have h4 := congrArg BitVec.toNat (show BitVec.ofNat 64 c = -1#64 from h3)
    have h5 := hcf h2
    rw [ofn hcl, show (-1#64 : BitVec 64).toNat = 2 ^ 64 - 1 by decide] at h4
    omega
  · -- the new id would be `stderr`'s `0`
    have h2 := h.2.1.2.2.1
    beta_reduce at h2
    rw [eq64, ev0, ze, decide_eq_true_eq, zi] at h2
    have h3 := h.2.1.1
    beta_reduce at h3
    rw [eq64, ev1, ze, decide_eq_true_eq] at h3
    have h4 := congrArg BitVec.toNat h3
    rw [ofn (hcf h2)] at h4
    exact absurd h4 (Nat.succ_ne_zero _)
  · -- a new id
    have h2 := h.2.1.2.2.1
    beta_reduce at h2
    rw [eq64, ev0, ze, decide_eq_true_eq, zi] at h2
    have hr := E.leaf_run hS hM.run h.1 (lim := [(0, 0, 72), (1, 0, 16)] ++ if true = true then [(2, 0, 8), (3, 0, 8)] else []) rfl
      fun p ↦ E.lim_own hS (b := true) fun _ ↦ hi.trans h2
    refine .done _ ⟨h.2.2.1, h.2.2.2, key ok2 h.1 hr ?_⟩
    have hb : ((Sym.bin .add .W64 (.var 1) (.lit 1)).eval env).toNat = c + 1 := by rw [ev1, ofn (hcf h2)]
    have w2 := word_written h.1 (r := 2) (o := 0) (n := 8) (b := idCell tb) (sz := 8) rfl (by decide) ids2.1
      (Nat.lt_of_lt_of_eq (BitVec.isLt _) (by decide))
    have w3 := word_written h.1 (r := 3) (o := 0) (n := 8) (b := addrOf counterLabel) (sz := 8) rfl (by decide) ids2.2
      (Nat.lt_of_lt_of_eq (BitVec.isLt _) (by decide))
    rw [hz, hb] at w2 w3
    unfold IdStep
    simp only [hi, hc, h2, ite_true]
    exact ⟨w2, w3⟩
  · -- the thread's own id
    have h2 := h.2.1.2.1
    beta_reduce at h2
    rw [eq64, ev0, ze, decide_eq_false_iff_not, zi] at h2
    have hr := E.leaf_run hS hM.run h.1 (lim := [(0, 0, 72), (1, 0, 16)] ++ if false = true then [(2, 0, 8), (3, 0, 8)] else []) rfl
      fun p ↦ E.lim_own hS (b := false) nofun
    refine .done _ ⟨h.2.2.1, h.2.2.2, key ok3 h.1 hr ?_⟩
    have hno : ∀ p, InRegions (eprintStatics tb) p → (InRange (idCell tb) 8 p ∨ InRange (addrOf counterLabel) 8 p) → ¬ Own tb m0 p :=
      fun p hs hp hw ↦ by
        rcases hw with hw | hw | hw
        · exact (E.stat hs).2.2.1 (E.ret_iff.mpr (by omega))
        · have hl := E.off_lock (inRange_le (by decide) hw)
          exact hp.elim hl.1 hl.2.1
        · exact h2 (hi.symm.trans hw.1)
    have w2 := E.word_stat hM.run hr (r := (idCell tb, 8)) (.tail _ (.head _)) (o := 0) (Nat.le_refl _)
      (fun p hp hs ↦ hno p hs (.inl (by rw [hz] at hp; exact hp))) wi
    have w3 := E.word_stat hM.run hr (r := (addrOf counterLabel, 8)) (.tail _ (.tail _ (.head _))) (o := 0) (Nat.le_refl _)
      (fun p hp hs ↦ hno p hs (.inr (by rw [hz] at hp; exact hp))) wc
    rw [hz] at w2 w3
    unfold IdStep
    simp only [hi, hc, ite_eq_right h2]
    exact ⟨w2, w3⟩
  · -- a thread with the id `0`
    have h2 := h.2.1.2.1
    beta_reduce at h2
    rw [eq64, ev0, ze, decide_eq_false_iff_not] at h2
    have h3 := eval_of_not_false h.2.1.1
    rw [eq64, ze, decide_eq_true_eq] at h3
    exact absurd h3 h2

/-- **To the call of `core::fmt::write`**, from the entry. -/
private theorem to_write (E : EprintPre rt S σ0 tb M m0) (hS : 112 + S0 ≤ S) (hp : NativeRustcX64.Placed code k)
    (htls : TlsGetAddrSpec rt S0 tb) (hplt : PltJmp "__tls_get_addr") :
    Eventually (step1 Host.exe) (fun st ↦ st.pc = Kraken.label! fmtWriteLabel ∧ retOf st.data = Host.addrOf (k + 59) ∧
      ∃ σ, Locked rt S σ0 tb M m0 σ st.data) ⟨m0, Kraken.label! entryLabel⟩ := by
  have hS' : 112 ≤ S := by omega
  have h1 := E.call.1.1.1
  rw [show Kraken.label! entryLabel = Host.addrOf (k + 0) from hp.label (j := 0) rfl]
  refine (to_tls E hS' hp).bind fun st ⟨hpc, hret, hM, hq, hsp, h14, hbx, hdi⟩ ↦ ?_
  have hns : ∀ i < 16, ¬ scratch m0 S (addrOf idIndexLabel + BitVec.ofNat 64 i) := fun i hi hw ↦ (E.index.1.2.2 i hi).2 (E.ret_iff.mpr (by
    rw [scratch_iff h1] at hw
    omega))
  have hmap : Mapped st.data.dmem (addrOf idIndexLabel) 16 := fun i hi ↦ hq.kept _ (E.index.1.1 i hi) (E.index.1.2.2 i hi).1
  have hoff : wordOf st.data.dmem (addrOf idIndexLabel + 8#64) 8 = 0 := by
    refine (hq.word (n := 8) (v := 0) E.index.2 (fun i hi ↦ ?_) fun i hi ↦ ?_).2 <;> rw [addr_add]
    · exact (E.index.1.2.2 _ (by omega)).1
    · exact hns _ (by omega)
  refine (Spec.apply (TlsGetAddrSpec.plt htls hplt σ0) hpc ⟨(E.call_pre hS hM.run hsp hM.df).1, by rw [hdi]; exact hmap,
    by rw [hdi]; exact E.index.1.2.1, (by call_rule hM.df)⟩).bind fun st1 ⟨h2, h3, ⟨σ', h4, h5, h6, h7⟩, h8⟩ ↦ ?_
  have hg : NoGift σ0 σ' st.data := fun p hp ↦ (h4.2.2.2.2.1 p hp).imp_right fun h ↦ h.elim id False.elim
  have hsc : ∀ p, scratch st.data S0 p → (rspOf m0).toNat - 112 - S0 ≤ p.toNat ∧ p.toNat < (rspOf m0).toNat - 112 := fun p ↦
    (E.call_scr hS hsp).1.mp
  have hr : Run rt σ0 σ' (scratch st.data S0) st.data st1.data := Run.of_post h4 hg h5 h7 (fun p hp ↦ hp.elim id False.elim)
    (.inl fun i hi ↦ h4.2.2.2.1 _ fun h ↦ by
      have hw : Wr tb S m0 (addrOf hrkOsFunctions + BitVec.ofNat 64 i) := .inr (.inr (.inl (inRange_at E.os_wrap hi)))
      rcases h with h | h | h | h
      · exact (E.not_own hM.run hw).1 h
      · have := hsc (addrOf hrkOsFunctions + BitVec.ofNat 64 i) h
        exact (E.stat (stat_os (inRange_at E.os_wrap hi))).2.2.1 (E.ret_iff.mpr (by omega))
      · exact h
      · exact ProverX64V3Clmul.KeccakGkr.not_isNone_of_isSome (E.not_own hM.run hw).2 h)
  have hs0 : ∀ p, scratch st.data S0 p → scratch m0 S p := fun p hp ↦ by
    have := hsc p hp
    rw [scratch_iff h1]
    omega
  have hreg := h4.1.1
  refine (to_lock E hS' hp (h2.trans hret) (E.mid hS' hM hr (fun p hp ↦ .inl (hs0 p hp)) (fun p hp _ ↦ by have := hsc p hp; omega)
    ((hreg .rbp rfl).trans hM.rbp) ((hreg .r13 rfl).trans hM.r13) h8) (hq.trans (hr.mono hs0)) (h3.trans (by rw [show rspOf st.data = _ from hsp]))
    ((hreg .r14 rfl).trans h14) ((hreg .rbx rfl).trans hbx) ?_).mono fun _ h ↦ ⟨h.1, h.2.1, σ', h.2.2⟩
  rw [h6, hdi, hoff]
  exact BitVec.add_zero _

/-- The state after `core::fmt::write`, `w` the writer's error. -/
private theorem back_match (h : Back rt S σ0 tb m0 σ m) {v : Sym} {w ret : BitVec 64} (hv : v.eval (envAt tb m0 m (fun _ ↦ w) ret) = w)
    (he : WordAt m.dmem (fr m0 + BitVec.ofNat 64 40) 8 w.toNat) : Match (envAt tb m0 m (fun _ ↦ w) ret) (backS v) m :=
  { match_ofMachine (m := m) (regions := rgs tb m0) (vars := fun _ ↦ w) (ret := ret)
      (sregions := [120, 24, 8, 8]) (known := [(.rsp, .ptr 0 8), (.rbp, .ptr 0 104)])
      (labels := [(stderrLabel, 1), (counterLabel, 3)]) (bounds := []) (aliases := []) ⟨rfl, rfl, rfl, rfl, trivial⟩
      ⟨h.rsp, h.rbp, trivial⟩ ⟨rfl, rfl, trivial⟩ trivial trivial with
    known := fun x hx ↦ by
      change x ∈ [(⟨0, 40, 8, v⟩ : Write), ⟨0, 64, 8, .ptr 1 0⟩, ⟨1, 8, 4, .lit 1⟩, ⟨1, 12, 4, .lit 1⟩] at hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact WordAt.bytes (x := v.eval _) (by rw [hv]; exact he)
      · refine WordAt.bytes (x := addrOf stderrLabel + BitVec.ofInt 64 0) ?_
        rw [show addrOf stderrLabel + BitVec.ofInt 64 0 = addrOf stderrLabel from BitVec.add_zero _]
        exact h.ptr
      · exact WordAt.bytes (x := 1#64) h.futex
      · exact WordAt.bytes (x := 1#64) h.count }

omit [Host] in
/-- A free `stderr` is 24 bytes of `0`. -/
private theorem free_byte [Host] {d : DataMem} (h : StderrFree d) {i : Nat} (hi : i < 24) :
    d.get? (addrOf stderrLabel + BitVec.ofNat 64 i) = some 0 := by
  have hz : ∀ j, UInt8.ofNat (0 / 256 ^ j) = 0 := fun j ↦ by rw [Nat.zero_div]; rfl
  by_cases h1 : i < 8
  · exact (h.owner.byte h1).trans (congrArg some (hz _))
  by_cases h2 : i < 12
  · have := (h.futex.byte (i := i - 8) (by omega)).trans (congrArg some (hz _))
    rwa [addr_add, show 8 + (i - 8) = i by omega] at this
  by_cases h3 : i < 16
  · have := (h.count.byte (i := i - 12) (by omega)).trans (congrArg some (hz _))
    rwa [addr_add, show 12 + (i - 12) = i by omega] at this
  · have := (h.borrow.byte (i := i - 16) (by omega)).trans (congrArg some (hz _))
    rwa [addr_add, show 16 + (i - 16) = i by omega] at this

/-- **The return**, when the message is written. -/
private theorem ret_ok (E : EprintPre rt S σ0 tb M m0) (hS : 112 ≤ S) (hp : NativeRustcX64.Placed code k) {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + 59)) (hB : Back rt S σ0 tb m0 σ st.data) (hal : (reg st.data .rax).setWidth 8 = 0#8)
    (he : WordAt st.data.dmem (fr m0 + BitVec.ofNat 64 40) 8 0) :
    Eventually (step1 Host.exe) (fun st ↦ BackFrom m0 st ∧ EprintPost rt S σ0 tb m0 st.data) st := by
  have hwf : (envAt tb m0 st.data (fun _ ↦ 0#64) 0#64).WFRo := E.env_wf hS hB.run
  refine walk_cases hp wDone hwf (by
    intro lf hlf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hlf
    rcases hlf with rfl | rfl <;> trivial) hpc (back_match hB rfl he) fun lf hlf st1 h ↦ ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hlf
  rcases hlf with rfl | rfl
  swap
  · have h2 := h.2.1.1
    beta_reduce at h2
    rw [zero8, decide_eq_false_iff_not] at h2
    exact absurd hal h2
  have hr := E.leaf_run hS hB.run h.1 (lim := [(0, 0, 72), (1, 0, 16)] ++ if false = true then [(2, 0, 8), (3, 0, 8)] else []) (by decide +kernel)
    fun p ↦ E.lim_own hS (b := false) nofun
  -- the writes of this walk are the lock's
  have hso : SameOutside st.data.dmem st1.data.dmem (InRange (addrOf stderrLabel) 16) :=
    (h.1.sameOutside_within hwf (lim := [(1, 0, 16)]) (by decide +kernel)).mono fun p ⟨q, hq, a, sz, ha, h2, h3⟩ ↦ by
      rw [List.mem_singleton] at hq
      subst hq
      cases ha
      have hlw := E.lock_wrap
      unfold NoWrap at hlw
      refine (Sym.inRange_iff (by omega)).mpr ?_
      simp only at h2 h3
      omega
  have hsv : ∀ q ∈ saves m0, (Sym.load 0 q.1 8).eval (envAt tb m0 st.data (fun _ ↦ 0#64) 0#64) = q.2 := fun q hq ↦
    load_reg (a := fr m0 + BitVec.ofNat 64 q.1) rfl (hB.saved q hq)
  have hpop : ∀ r, calleeSaved r = true → st1.data.regs.get64 r = m0.regs.get64 r := fun r hr ↦ by
    cases r <;> cases hr
    · exact (h.1.regs .rbx _ rfl).trans (hsv (72, reg m0 .rbx) (by simp [saves]))
    · exact (h.1.regs .rbp _ rfl).trans (hsv (104, reg m0 .rbp) (by simp [saves]))
    · exact (h.1.regs .r12 _ rfl).trans (hsv (80, reg m0 .r12) (by simp [saves]))
    · exact (h.1.regs .r13 _ rfl).trans hB.r13
    · exact (h.1.regs .r14 _ rfl).trans (hsv (88, reg m0 .r14) (by simp [saves]))
    · exact (h.1.regs .r15 _ rfl).trans (hsv (96, reg m0 .r15) (by simp [saves]))
  have hrun := hB.run.trans (hr.mono fun p ↦ E.own_wr hS)
  have w1 : ∀ (o n : Nat), o + n ≤ 24 → 0 < n → (∀ i < n, findWrite 1 (o + i) wDone.S0.mem = some (.lit 0, i)) →
      WordAt st1.data.dmem (addrOf stderrLabel + BitVec.ofNat 64 o) n 0 := fun o n ho hn hw ↦
    word_written h.1 (r := 1) (o := o) (n := n) (b := addrOf stderrLabel) (sz := 24) rfl ho hw (Nat.pow_pos (by decide))
  have hz : ∀ {a : BitVec 64}, a + BitVec.ofNat 64 0 = a := BitVec.add_zero _
  have hlw := E.lock_wrap
  have hfree : StderrFree st1.data.dmem := by
    refine ⟨?_, w1 8 4 (by decide) (by decide) (by decide +kernel), w1 12 4 (by decide) (by decide) (by decide +kernel), ?_⟩
    · have := w1 0 8 (by decide) (by decide) (by decide +kernel)
      rwa [hz] at this
    · refine hB.borrow.of_off hso fun i hi hw ↦ ?_
      unfold NoWrap at hlw
      rw [addr_add, Sym.inRange_iff (by omega), toNat_add_of_lt (by omega)] at hw
      omega
  have hid : ∀ {a : BitVec 64} {v : Nat}, NoWrap a 8 → (∀ p, InRange a 8 p → ¬ InRange (addrOf stderrLabel) 24 p) →
      WordAt st.data.dmem a 8 v → WordAt st1.data.dmem a 8 v := fun hn hf hw ↦
    hw.of_off hso fun i hi h ↦ hf _ (inRange_at hn hi) (inRange_le (by decide) h)
  -- `stderr` is as at the entry
  have hsame : SameOutside m0.dmem st1.data.dmem
      fun p ↦ σ0.own p ∨ (scratch m0 S p ∨ EprintWrites tb m0.dmem p) ∨ (m0.dmem.get? p).isNone := fun p hp ↦ by
    by_cases hl : InRange (addrOf stderrLabel) 24 p
    · obtain ⟨i, hi, rfl⟩ := inRange_off hl
      exact (free_byte hfree hi).trans (free_byte E.free hi).symm
    · exact hrun.same p fun h ↦ hp (h.imp_right fun h ↦ h.imp_left fun h ↦ h.elim .inl fun h ↦ .inr (h.resolve_left hl))
  have hrun' : Run rt σ0 σ (fun p ↦ scratch m0 S p ∨ EprintWrites tb m0.dmem p) m0 st1.data := { hrun with same := hsame }
  refine .done _ ⟨⟨?_, ?_⟩, ⟨σ, hrun'.post hpop fun _ hp ↦ hp, hrun'.gift, hrun'.liveEq, hrun'.hole⟩, h.1.df.trans hB.df, hrun'.osf, hfree,
    hid E.id_wrap (fun p hp ↦ (E.off_id hp).1) hB.id.1, hid E.counter_wrap (fun p hp ↦ (E.off_counter hp).1) hB.id.2⟩
  · rw [show st1.pc = Int64.ofBitVec _ from h.2.2, hsv (112, (retOf m0).toBitVec) (by simp [saves])]
    exact Int64.ofBitVec_toBitVec _
  · refine (h.1.regs .rsp _ rfl).trans ?_
    show rspOf m0 - 112#64 + 120#64 = _
    generalize rspOf m0 = r
    bv_omega

/-- **The stop**, when the writer has an error. -/
private theorem stop_ok (E : EprintPre rt S σ0 tb M m0) (hS : 112 ≤ S) (hp : NativeRustcX64.Placed code k) {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + 59)) (hB : Back rt S σ0 tb m0 σ st.data) (hal : (reg st.data .rax).setWidth 8 ≠ 0#8)
    {w : BitVec 64} (hw : w ≠ 0#64) (he : WordAt st.data.dmem (fr m0 + BitVec.ofNat 64 40) 8 w.toNat) :
    Eventually (step1 Host.exe) AtStderrFailure st := by
  let env := envAt tb m0 st.data (fun _ ↦ w) (Host.addrOf (k + 138)).toBitVec
  have hwf : env.WFRo := E.env_wf hS hB.run
  have hz : (SBool.cmp .eq .W64 (.bin .and .W64 (.var 0) (.var 0)) (.lit 0)).eval env = false := by
    rw [eq64, and64]
    exact decide_eq_false hw
  refine walk_cases hp wFail hwf (rets_ok (j := 138) rfl rfl) hpc (back_match hB rfl he) fun lf hlf st1 h ↦ ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hlf
  rcases hlf with rfl | rfl | rfl | rfl
  · have h2 := h.2.1.1
    beta_reduce at h2
    rw [zero8, decide_eq_true_eq] at h2
    exact absurd h2 hal
  · exact .done _ ⟨k, hp, h.2.2.1, h.2.2.2⟩
  · exact absurd (eval_of_not_false h.2.1.1) (by rw [hz]; decide)
  · exact absurd (eval_of_not_false h.2.1.1) (by rw [hz]; decide)

/-- **From the return of `core::fmt::write`** to the return of `__eprint` or to its stop, there with a failed `write`. -/
private theorem from_write (E : EprintPre rt S σ0 tb M m0) (hS : 112 + S0 ≤ S) (hp : NativeRustcX64.Placed code k) {st : MachineState}
    (hL : Locked rt S σ0 tb M m0 σ m) (hret : retOf m = Host.addrOf (k + 59)) {K : MachineData → MachineData → Prop}
    (hb : BackFrom m st) (hq : WritePost rt S0 σ e K m st.data) :
    Eventually (step1 Host.exe) (fun st' ↦ (BackFrom m0 st' ∧ EprintPost rt S σ0 tb m0 st'.data) ∨ AtStderrFailure st' ∧ FailedWrite e K) st := by
  obtain ⟨σ', hB⟩ := E.write_back hS hL hq hb.2
  have hpc := hb.1.trans hret
  have h := hq.2.2.2.2
  rw [hL.rdi, show fr m0 + 32#64 + 8#64 = fr m0 + BitVec.ofNat 64 40 from addr_add _ _ _] at h
  rcases h with ⟨h1, h2⟩ | ⟨h1, ⟨w, h2, h3⟩, h4⟩
  · exact (ret_ok E (by omega) hp hpc hB h1 h2).mono fun _ ↦ .inl
  · exact (stop_ok E (by omega) hp hpc hB h1 h2 h3).mono fun _ h ↦ .inr ⟨h, h4⟩

/-- The stop is at a stop entry. -/
theorem AtStderrFailure.atStop {st : MachineState} (h : AtStderrFailure st) : AtStop st :=
  let ⟨_, _, h, _⟩ := h; ⟨panicFmtLabel, by simp [stopEntries, panicFmtLabel], h⟩

/-- **The return address of the stop is the label after the call**, `.LStdioEprint_15`. -/
theorem stderr_stop_label {st : MachineState} (h : AtStderrFailure st) :
    st.pc = Kraken.label! panicFmtLabel ∧ retOf st.data = Kraken.label! ".LStdioEprint_15" :=
  let ⟨_, hp, h1, h2⟩ := h; ⟨h1, h2.trans (hp.label (j := 138) (by decide +kernel)).symm⟩

/-- **`__eprint` returns, or it stops after a failed `write`** that a run from its entry to this stop makes. -/
theorem eprint_cause (hS : 112 + S0 ≤ S) (hp : NativeRustcX64.Placed code k) (htls : TlsGetAddrSpec rt S0 tb)
    (hplt : PltJmp "__tls_get_addr") (hw : FmtWriteSpec rt S0 e M) (σ : RtState) (m : MachineData) (E : EprintPre rt S σ tb M m) :
    Eventually (step1 Host.exe) (fun st ↦ (BackFrom m st ∧ EprintPost rt S σ tb m st.data) ∨
      AtStderrCause e ⟨m, Kraken.label! entryLabel⟩ st) ⟨m, Kraken.label! entryLabel⟩ := by
  refine (eventually_runsBy (R := fun _ ↦ False) (fun _ h ↦ h.elim) (to_write E hS hp htls hplt)).bind
    fun ⟨m1, pc⟩ ⟨⟨hpc, hret, σ1, hL⟩, hr1⟩ ↦ ?_
  obtain rfl : pc = _ := hpc
  refine (hw σ1 m1 (E.write_pre hS hL)).bind fun st2 ⟨hb, hq⟩ ↦ ?_
  refine (eventually_runsBy (R := fun _ ↦ False) (fun _ h ↦ h.elim) (from_write E hS hp hL hret hb hq)).mono fun st3 ⟨h, hr3⟩ ↦
    h.imp_right fun ⟨h1, c, r, ⟨h2, h3, h4⟩, h5⟩ ↦ ⟨h1, c, r, ⟨hr1.trans h2, h3, h4.trans hr3⟩, h5⟩

/-- **`__eprint` returns or fails** (`EprintReturnsOrFails`). -/
theorem eprint_returnsOrFails (hS : 112 + S0 ≤ S) (hp : NativeRustcX64.Placed code k) (htls : TlsGetAddrSpec rt S0 tb)
    (hplt : PltJmp "__tls_get_addr") (hw : FmtWriteSpec rt S0 e M) : EprintReturnsOrFails rt S tb M := fun σ m E ↦
  (eprint_cause hS hp htls hplt hw σ m E).mono fun _ h ↦ h.imp (fun h ↦ ⟨h.1.1, h.1.2, h.2⟩) fun h ↦ ⟨h.1.atStop, h.1⟩

/-- **`__eprint` in one given execution**, entered at the place `p`: it returns, or it is at its stop after a `write` that this execution
made and that failed, or it never returns from `core::fmt::write`. -/
theorem eprint_at {t : Nat → MachineState} {p : Nat} (ht : Trace t) (hbase : (t 0).data.fsBase = Host.tp) (hS : 112 + S0 ≤ S) (hp : NativeRustcX64.Placed code k)
    (htls : TlsGetAddrSpec rt S0 tb) (hplt : PltJmp "__tls_get_addr") (hw : FmtWriteOn t rt S0 e M) (E : EprintPre rt S σ0 tb M m0)
    (h0 : t p = ⟨m0, Kraken.label! entryLabel⟩) :
    (∃ j, p < j ∧ BackFrom m0 (t j) ∧ EprintPost rt S σ0 tb m0 (t j).data) ∨ (∃ j, StderrAt t p e j) ∨ ∃ j, p ≤ j ∧ EprintBlocked t j := by
  obtain ⟨i, h1, h2, hret, σ1, hL⟩ := (to_write E hS hp htls hplt).along_trace ht hbase h0
  have hi : t i = ⟨(t i).data, Kraken.label! fmtWriteLabel⟩ := by rw [← h2]
  rcases hw σ1 _ i (E.write_pre hS hL) hi with ⟨j, h3, hb, hq⟩ | hn
  · obtain ⟨n, h4, h5 | ⟨h5, c, r, ⟨a, b, h6, h7, h8, h9, h10⟩, h11⟩⟩ := (from_write E hS hp hL hret hb hq).along_trace ht hbase rfl
    · exact .inl ⟨n, by omega, h5⟩
    · exact .inr (.inl ⟨n, by omega, h5, c, r, ⟨a, b, by omega, h7, by omega, h9, h10⟩, h11⟩)
  · exact .inr (.inr ⟨i, h1, k, _, hp, hret, hi, hn⟩)

end

#guard_axioms stderr_stop_label
#guard_axioms eprint_cause
#guard_axioms eprint_returnsOrFails
#guard_axioms eprint_at

end ProverAsm.Runtime.Eprint
