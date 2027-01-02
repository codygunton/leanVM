module

public import ProverAsm.Runtime.X64.Eprint.Site
public import ProverAsm.Runtime.X64.Eprint.PadTo
public import ProverAsm.Runtime.X64.Eprint.PoolSiteWalks
import all ProverAsm.Runtime.X64.Eprint.PoolSiteWalks
import ProverAsm.Runtime.X64.Hrk.Steps
import ProverAsm.Heavy

/-!
# The message for a refused worker thread

If `pthread_create` refuses a worker, or the stack size is refused twice, the closure that sets the pool up prints
`parallel: cannot spawn pool worker {id}: {e}` and aborts. The code is one from directive `721` on, the error in R14.

- `poolMessage`: the message, with the number at `40` and the error at `48` from RSP. `errorArg` is the error as an argument: its word, and the
  constants `cst` that its formatting reads, none for an error of the operating system.
- **`pool_eprintPre`**: from `Site` and the message's constants (`PoolMsg`) the closure calls `__eprint` in `EprintPre`.
- **`pool_message`**: the run then comes to `std::process::abort`, or it is at the stop of `__eprint` after a failed `write`.
- **`pool_message_at`**: the same in one given execution, with the ends of a call of `write` (`EprintStuck`).

**Open**: `<std::io::Error as Display>::fmt` is a premise (`ArgOk` of `errorArg`): its code is not in `Bridge/`. **The pinned code does not meet
this premise for an error of the system**: it jumps through the word `OS_FUNCTIONS`, which `ArgOk` leaves free.
-/

namespace ProverAsm.Runtime.Eprint.PoolSite

open NativeRustcX64 NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Runtime.Hrk ProverX64V3Clmul.Runtime
open ProverAsm.Statement.Commit.X64
open NativeRustcX64.Sym hiding toNat_sub_of_le
open ProverX64V3Clmul.DispKit (BackFrom Trace CallThen)
open ProverX64V3Clmul.KeccakGkr (toNat_sub_of_le toNat_add_of_lt scratchRet_iff scratch_iff stackOk_mapped)
open ProverX64V3Clmul.Pool.ParallelPoolClosure02 (code jumpTargets)

@[expose] public section

/-- **A `std::io::Error` at `p`, the word `v`, as an argument**; its formatting reads the constants `cst` too. -/
def errorArg (p v : BitVec 64) (cst : List (BitVec 64 × List UInt8)) : Arg where
  val := p
  fn := ioErrorFmtLabel
  foot q := InRange p 8 q ∨ ∃ c ∈ cst, InRange c.1 c.2.length q
  Is d := (WordAt d p 8 v.toNat ∧ NoWrap p 8) ∧ ∀ c ∈ cst, BytesAt d c.1 c.2 ∧ NoWrap c.1 c.2.length
  frame _ _ h hf := ⟨⟨h.1.1.of_agree fun _ hi ↦ hf _ (.inl (inRange_at h.1.2 hi)), h.1.2⟩, fun c hc ↦
    ⟨fun i hi ↦ (hf _ (.inr ⟨c, hc, inRange_at (h.2 c hc).2 hi⟩)).trans ((h.2 c hc).1 i hi), (h.2 c hc).2⟩⟩

/-- `parallel: cannot spawn pool worker {}: {}` and the line's end. -/
def poolPieces : List FmtPiece :=
  [.lit [112, 97, 114, 97, 108, 108, 101, 108, 58, 32, 99, 97, 110, 110, 111, 116, 32, 115, 112, 97, 119, 110, 32, 112, 111, 111, 108, 32, 119, 111,
    114, 107, 101, 114, 32], .arg, .lit [58, 32], .arg, .lit [10]]

/-- The message's arguments, from the state at `721`. -/
def poolArgs [Host] (m : MachineData) (cst : List (BitVec 64 × List UInt8)) : List Arg :=
  [usizeArg (rspOf m + 40#64), errorArg (rspOf m + 48#64) (reg m .r14) cst]

/-- **The message.** -/
def poolMessage [Host] (m : MachineData) (cst : List (BitVec 64 × List UInt8)) : Message :=
  message (addrOf poolTemplateLabel) (rspOf m + 240#64) poolPieces (poolArgs m cst)

/-- **The message's constants** in the memory, which neither the closure's frame nor `__eprint` writes. -/
structure PoolMsg [Kraken.Labels] (σ : RtState) (S : Nat) (tb : BitVec 64) (m : MachineData) (cst : List (BitVec 64 × List UInt8)) : Prop where
  template : ∀ c ∈ (addrOf poolTemplateLabel, fmtTemplate poolPieces) :: cst, BytesAt m.dmem c.1 c.2 ∧ NoWrap c.1 c.2.length ∧
    ∀ i < c.2.length, SiteRead σ S 272 tb m (c.1 + BitVec.ofNat 64 i)
  digits : NoWrap (addrOf fmtDigitsLabel) 200 ∧ ∀ i < 200, SiteRead σ S 272 tb m (addrOf fmtDigitsLabel + BitVec.ofNat 64 i)

end

public section

variable [Host] {rt : Runtime} {S S0 S1 Sa k ke kf ks ka ki kn kg kp : Nat} {σ : RtState} {tb e : BitVec 64} {m : MachineData} {st : MachineState}
  {cst : List (BitVec 64 × List UInt8)}

omit [Host] in
theorem poolShape {A : BitVec 64} (h : A.toNat % 2 = 0) [Host] : Shape A poolPieces (poolArgs m cst) :=
  ⟨by decide, Nat.le_refl 2, h⟩

/-- **The closure calls `__eprint` in `EprintPre`** for the message. -/
theorem pool_eprintPre (hp : NativeRustcX64.Placed code k) (hpc : st.pc = Host.addrOf (k + 721)) (h : Site rt S σ tb 272 st.data)
    (hM : PoolMsg σ S tb st.data cst) :
    Eventually (step1 Host.exe) (fun st1 ↦ st1.pc = Kraken.label! ProverX64V3Clmul.Runtime.StdioEprint.entryLabel ∧ retOf st1.data = Host.addrOf (k + 733) ∧
      rspOf st1.data = rspOf st.data - 8#64 ∧ EprintPre rt S σ tb (poolMessage st.data cst) st1.data) st := by
  have h1 := h.rtp.1.1
  have h2 := h.rtp.1.2.1
  have h3 := h.room
  have hal := h.align
  unfold NoWrap at h3
  have hf : (rspOf st.data - 8#64).toNat = (rspOf st.data).toNat - 8 := toNat_sub_of_le (S := 8) (by omega)
  let env : Env := Env.ofMachine st.data [(rspOf st.data - 8#64, 280)] (fun _ ↦ 0) (Host.addrOf (k + 733)).toBitVec
  have hin : ∀ i < 280, SiteW 272 st.data (rspOf st.data - 8#64 + BitVec.ofNat 64 i) := fun i hi ↦ by
    unfold SiteW
    rw [toNat_add_of_lt (by omega)]
    omega
  have hwf : env.WFRo := wfRo_split [(rspOf st.data - 8#64, 280)] [] rfl rfl (fun r hr ↦ by
    simp only [List.append_nil, List.mem_singleton] at hr
    subst hr
    exact ⟨fun i hi ↦ (h.wr (hin i hi)).1, by show (rspOf st.data - 8#64).toNat + 280 ≤ 2 ^ 64; omega⟩) (List.pairwise_singleton _ _) nofun
  have hm : Match env (init [280] [(.rsp, .ptr 0 8)]) st.data := match_ofMachine ⟨rfl, trivial⟩ ⟨by
    show rspOf st.data = rspOf st.data - 8#64 + 8#64
    rw [BitVec.sub_add_cancel], trivial⟩ (labels := []) trivial (bounds := []) trivial (aliases := []) trivial
  refine walk_run hp w721 hwf (rets_ok (j := 733) rfl rfl) hpc hm [(0, 0, 280)] (fun lf hlf ↦ ?_) fun lf hlf st1 g hk hs ↦ ?_ <;>
    rw [List.mem_singleton] at hlf <;> subst hlf
  · rfl
  have hs' : SameOutside st.data.dmem st1.data.dmem (SiteW 272 st.data) := hs.mono fun p ⟨q, hq, b, sz, hb, h4, h5⟩ ↦ by
    rw [List.mem_singleton] at hq
    subst hq
    cases hb
    unfold SiteW
    simp only at h4 h5
    omega
  have wr : ∀ (o : Nat) (v : Sym), o + 8 ≤ 280 → (∀ i < 8, findWrite 0 (o + i) w721.S0.mem = some (v, i)) →
      WordAt st1.data.dmem (rspOf st.data - 8#64 + BitVec.ofNat 64 o) 8 (v.eval env).toNat := fun o v ho hw ↦
    word_written g.1 (r := 0) (o := o) (n := 8) (b := rspOf st.data - 8#64) (sz := 280) rfl ho hw (Nat.lt_of_lt_of_eq (BitVec.isLt _) (by decide))
  have ea : ∀ o : Nat, rspOf st.data - 8#64 + BitVec.ofNat 64 (8 + o) = rspOf st.data + BitVec.ofNat 64 o := fun o ↦ by
    rw [← addr_add, show rspOf st.data - 8#64 + BitVec.ofNat 64 8 = rspOf st.data from BitVec.sub_add_cancel _ _]
  have hfr : ∀ o < 272, (st1.data.dmem.get? (rspOf st.data + BitVec.ofNat 64 o)).isSome := fun o ho ↦ hk _ (h.frame o ho).1
  have hin' : ∀ {o n i : Nat}, o + n ≤ 272 → i < n → InRange (rspOf st.data) 272 (rspOf st.data + BitVec.ofNat 64 o + BitVec.ofNat 64 i) := fun ho hi ↦ by
    rw [addr_add]
    exact inRange_at h.room (by omega)
  have hnw : ∀ {o n : Nat}, o + n ≤ 272 → 0 < n → NoWrap (rspOf st.data + BitVec.ofNat 64 o) n := fun {o n} ho hn ↦ by
    unfold NoWrap
    rw [toNat_add_of_lt (by omega)]
    omega
  have hsub : ∀ {o n : Nat} {p : BitVec 64}, o + n ≤ 272 → InRange (rspOf st.data + BitVec.ofNat 64 o) n p → InRange (rspOf st.data) 272 p := fun ho hp ↦ by
    obtain ⟨i, hi, rfl⟩ := inRange_off hp
    exact hin' ho hi
  have rdb : ∀ {p : BitVec 64}, SiteRead σ S 272 tb st.data p → st1.data.dmem.get? p = st.data.dmem.get? p := fun hp ↦ hs' _ (hp.1.not_wr h)
  have hct : ∀ c ∈ (addrOf poolTemplateLabel, fmtTemplate poolPieces) :: cst, BytesAt st1.data.dmem c.1 c.2 := fun c hc i hi ↦
    (rdb ((hM.template c hc).2.2 i hi)).trans ((hM.template c hc).1 i hi)
  -- the arguments' words
  have a0 := wr 248 (.ptr 0 48) (by decide) (by decide +kernel)
  have a1 := wr 256 (.label usizeFmtLabel) (by decide) (by decide +kernel)
  have a2 := wr 264 (.ptr 0 56) (by decide) (by decide +kernel)
  have a3 := wr 272 (.label ioErrorFmtLabel) (by decide) (by decide +kernel)
  have a4 := wr 56 (.reg .r14) (by decide) (by decide +kernel)
  rw [ea 240, show (Sym.ptr 0 48).eval env = rspOf st.data + BitVec.ofNat 64 40 from ea 40] at a0
  rw [ea 248] at a1
  rw [ea 256, show (Sym.ptr 0 56).eval env = rspOf st.data + BitVec.ofNat 64 48 from ea 48] at a2
  rw [ea 264] at a3
  rw [ea 48] at a4
  have e0 : argAt (rspOf st.data + 240#64) 0 = rspOf st.data + BitVec.ofNat 64 240 := addr_add _ 240 0
  have e1 : argAt (rspOf st.data + 240#64) 1 = rspOf st.data + BitVec.ofNat 64 256 := addr_add _ 240 16
  refine .done _ ⟨g.2.2.1, g.2.2.2, (g.1.regs .rsp _ rfl).trans (BitVec.add_zero _), h.eprintPre ((g.1.regs .rsp _ rfl).trans (BitVec.add_zero _))
    (g.1.df.trans h.df) (g.1.regs .rdi _ rfl) ((g.1.regs .rsi _ rfl).trans (ea 240)) hk hs' ⟨hct _ (.head _), (hM.template _ (.head _)).2.1, fun j x hx ↦ ?_, fun x hx ↦ ?_⟩ fun p hp ↦ ?_⟩
  · rcases j with _ | _ | j
    · cases hx
      rw [e0]
      exact ⟨a0, by rw [show rspOf st.data + BitVec.ofNat 64 240 + 8#64 = _ from addr_add _ _ _]; exact a1, hnw (by decide) (by decide)⟩
    · cases hx
      rw [show argAt (rspOf st.data + 240#64) (0 + 1) = _ from e1]
      exact ⟨a2, by rw [show rspOf st.data + BitVec.ofNat 64 256 + 8#64 = _ from addr_add _ _ _]; exact a3, hnw (by decide) (by decide)⟩
    · cases hx
  · simp only [poolArgs, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · refine ⟨⟨fun i hi ↦ ?_, hnw (o := 40) (by decide) (by decide)⟩, fun i hi ↦ hk _ (hM.digits.2 i hi).1.1, hM.digits.1⟩
      rw [show rspOf st.data + 40#64 + BitVec.ofNat 64 i = _ from addr_add _ _ _]
      exact hfr _ (by omega)
    · exact ⟨⟨a4, hnw (o := 48) (by decide) (by decide)⟩, fun c hc ↦ ⟨hct c (.tail _ hc), (hM.template c (.tail _ hc)).2.1⟩⟩
  · rcases hp with hp | ⟨j, hj, hp⟩ | ⟨x, hx, hp⟩
    · obtain ⟨i, hi, rfl⟩ := inRange_off hp
      exact .inl ((hM.template _ (.head _)).2.2 i hi)
    · rcases j with _ | _ | j
      · rw [e0] at hp
        exact .inr (hsub (by decide) hp)
      · rw [show argAt (rspOf st.data + 240#64) (0 + 1) = _ from e1] at hp
        exact .inr (hsub (by decide) hp)
      · exact absurd hj (by simp [poolArgs])
    · simp only [poolArgs, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · rcases hp with hp | hp
        · exact .inr (hsub (o := 40) (by decide) hp)
        · obtain ⟨i, hi, rfl⟩ := inRange_off hp
          exact .inl (hM.digits.2 i hi)
      · rcases hp with hp | ⟨c, hc, hp⟩
        · exact .inr (hsub (o := 48) (by decide) hp)
        · obtain ⟨i, hi, rfl⟩ := inRange_off hp
          exact .inl ((hM.template c (.tail _ hc)).2.2 i hi)

/-- The jump to `std::process::abort` after the message. -/
private theorem to_abort (hp : NativeRustcX64.Placed code k) {m1 : MachineData} (hret : retOf m1 = Host.addrOf (k + 733)) {M : Message} (E : EprintPre rt S σ tb M m1) {r : MachineState} (hb : BackFrom m1 r)
    (hq : EprintPost rt S σ tb m1 r.data) : Eventually (step1 Host.exe) (fun st ↦ st.pc = Kraken.label! processAbortLabel) r := by
  obtain ⟨⟨σ', q1, -⟩, -⟩ := hq
  have hs : ∀ i < 8, scratchRet m1 S (rspOf m1 + BitVec.ofNat 64 i) := fun i hi ↦ by
    have h1 := E.call.1.1.1
    have h2 := E.call.1.1.2.1
    rw [scratchRet_iff h1 h2, toNat_add_of_lt (by omega)]
    omega
  have hmap : Mapped r.data.dmem (rspOf m1) 8 := fun i hi ↦ q1.1.2 _ (fun hx ↦ hx.elim (E.call.1.2.2.2.1 _ (hs i hi)) id) (stackOk_mapped E.call.1.1 (hs i hi))
  have hn : NoWrap (rspOf m1) 8 := by have := E.call.1.1.2.1; unfold NoWrap; omega
  let env : Env := Env.ofMachine r.data [(rspOf m1, 8)] (fun _ ↦ 0) (Host.addrOf (k + 734)).toBitVec
  have hwf : env.WFRo := wfRo_split [(rspOf m1, 8)] [] rfl rfl (fun r hr ↦ by
    simp only [List.append_nil, List.mem_singleton] at hr
    subst hr
    exact ⟨hmap, hn⟩) (List.pairwise_singleton _ _) nofun
  have hm : Match env (init [8] [(.rsp, .ptr 0 8)]) r.data := match_ofMachine ⟨rfl, trivial⟩ ⟨hb.2, trivial⟩ (labels := []) trivial (bounds := []) trivial
    (aliases := []) trivial
  refine walk_cases hp w733 hwf (rets_ok (j := 734) rfl rfl) (hb.1.trans hret) hm fun lf hlf st1 g ↦ ?_
  obtain rfl := List.mem_singleton.mp hlf
  exact .done _ g.2.2.1

omit [Host] in
private theorem args_even [Host] (h : Site rt S σ tb 272 m) : (rspOf m + 240#64).toNat % 2 = 0 := by
  have h1 := h.align
  have h2 := h.room
  unfold NoWrap at h2
  rw [show rspOf m + 240#64 = rspOf m + BitVec.ofNat 64 240 from rfl, toNat_add_of_lt (by omega)]
  omega

/-- **The message for a refused worker**: the run comes to `std::process::abort`, or `__eprint` is at its stop after a failed `write` that a run
from its entry to this stop makes. -/
theorem pool_message {R : Retries rt} (hS : 112 + S0 ≤ S) (hS0 : 112 + Sa ≤ S0) (hSa : 216 + S1 ≤ Sa) (hp : NativeRustcX64.Placed code k)
    (hpe : NativeRustcX64.Placed ProverX64V3Clmul.Runtime.StdioEprint.code ke) (hC : WriterCode kf ks ka ki) (hU : UsizeCode kn kg kp)
    (htls : TlsGetAddrSpec rt S0 tb) (hplt : PltJmp "__tls_get_addr") (W : WriteCalls rt Comes R.Lowers S1 e)
    (hx : ArgOk rt Comes R.Lowers R.Left Sa e (errorArg (rspOf st.data + 48#64) (reg st.data .r14) cst)) (hpc : st.pc = Host.addrOf (k + 721))
    (h : Site rt S σ tb 272 st.data) (hM : PoolMsg σ S tb st.data cst) :
    Eventually (step1 Host.exe) (fun st' ↦ st'.pc = Kraken.label! processAbortLabel ∨
      ∃ m1, AtStderrCause e ⟨m1, Kraken.label! ProverX64V3Clmul.Runtime.StdioEprint.entryLabel⟩ st') st := by
  refine (pool_eprintPre hp hpc h hM).bind fun ⟨m1, pc⟩ ⟨h1, h2, _, E⟩ ↦ ?_
  obtain rfl : pc = _ := h1
  refine (eprint_message hS hS0 (by omega) hpe hC htls hplt W (poolShape (args_even h)) (fun x hx' ↦ ?_) E).bind fun r h3 ↦ ?_
  · simp only [poolArgs, List.mem_cons, List.not_mem_nil, or_false] at hx'
    rcases hx' with rfl | rfl
    · exact usize_argOk W hC hU hSa _
    · exact hx
  · rcases h3 with ⟨h3, h4⟩ | h3
    · exact (to_abort hp h2 E h3 h4).mono fun _ ↦ .inl
    · exact .done _ (.inr ⟨m1, h3⟩)

/-- **The same in one given execution**, at `721` at the place `p`: it comes to `std::process::abort`, or `__eprint` is at its stop after a
`write` that this execution made and that failed, or it stays in the calls of `write` (`EprintStuck`). -/
theorem pool_message_at {t : Nat → MachineState} {p : Nat} (ht : Trace t) (hbase : (t 0).data.fsBase = Host.tp) (hS : 112 + S0 ≤ S) (hS0 : 112 + Sa ≤ S0) (hSa : 216 + S1 ≤ Sa)
    (hp : NativeRustcX64.Placed code k) (hpe : NativeRustcX64.Placed ProverX64V3Clmul.Runtime.StdioEprint.code ke) (hC : WriterCode kf ks ka ki)
    (hU : UsizeCode kn kg kp) (htls : TlsGetAddrSpec rt S0 tb) (hplt : PltJmp "__tls_get_addr")
    (W : WriteCalls rt (CallThen t) (fun _ _ _ _ ↦ True) S1 e)
    (hx : ArgOk rt (CallThen t) (fun _ _ _ _ ↦ True) (fun _ _ _ ↦ True) Sa e (errorArg (rspOf (t p).data + 48#64) (reg (t p).data .r14) cst))
    (hpc : (t p).pc = Host.addrOf (k + 721)) (h : Site rt S σ tb 272 (t p).data) (hM : PoolMsg σ S tb (t p).data cst) :
    (∃ j, p ≤ j ∧ (t j).pc = Kraken.label! processAbortLabel) ∨ (∃ q j, p ≤ q ∧ StderrAt t q e j) ∨ ∃ i, p ≤ i ∧ EprintStuck t e i := by
  obtain ⟨q, h0, h1, h2, -, E⟩ := (pool_eprintPre hp hpc h hM).along_trace ht hbase rfl
  have hq : t q = ⟨(t q).data, Kraken.label! ProverX64V3Clmul.Runtime.StdioEprint.entryLabel⟩ := congrArg (fun x ↦ (⟨(t q).data, x⟩ : MachineState)) h1
  have hxs : ∀ x ∈ poolArgs (t p).data cst, ArgOk rt (CallThen t) (fun _ _ _ _ ↦ True) (fun _ _ _ ↦ True) Sa e x := fun x hx' ↦ by
    simp only [poolArgs, List.mem_cons, List.not_mem_nil, or_false] at hx'
    rcases hx' with rfl | rfl
    · exact usize_argOk W hC hU hSa _
    · exact hx
  rcases eprint_ends ht hbase hS hS0 (by omega) hpe hC htls hplt W (poolShape (args_even h)) hxs E hq with ⟨j, h3, h4, h5⟩ | ⟨j, h3⟩ | ⟨i, h3, h4⟩
  · obtain ⟨l, h6, h7⟩ := (to_abort hp h2 E h4 h5).along_trace ht hbase rfl
    exact .inl ⟨l, by omega, h7⟩
  · exact .inr (.inl ⟨q, j, h0, h3⟩)
  · exact .inr (.inr ⟨i, by omega, h4⟩)

end

#guard_axioms pool_eprintPre
#guard_axioms pool_message
#guard_axioms pool_message_at

end ProverAsm.Runtime.Eprint.PoolSite
