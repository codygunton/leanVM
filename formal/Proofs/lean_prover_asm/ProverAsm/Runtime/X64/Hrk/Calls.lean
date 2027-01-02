module

public import ProverAsm.Runtime.X64.Hrk.Ctx
public import ProverAsm.Runtime.X64.Hrk.InRun

/-!
# `hashmap_random_keys`: its calls and its ends

`Goal`: what the function's run reaches, the return of `LeafPost` or one of its two real stops (`Stopped`). `GoalR`: also RSP at the stop (`stopRsp`); no request returns with it (`own_ne`), so a return and the stop are two states.
`Ends`: what a set of ends must have for the walk (`Keeps`, the return, the stops). `ends_on`: the ends for a set `On` of states. `io_back`:
the body's state after a call that fills the rest of the buffer (`Buf`). `errno_call`: after a call of
`__errno_location`. `ret_goal`: the return.
-/

namespace ProverAsm.Runtime.Hrk

open NativeRustcX64 NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverX64V3Clmul.Runtime
open ProverX64V3Clmul.DispKit (Runs)
open NativeRustcX64.Sym hiding toNat_sub_of_le
open ProverX64V3Clmul.KeccakGkr (toNat_sub_of_le toNat_add_of_lt scratchRet_iff scratch_iff stackOk_mapped)

@[expose] public section

/-- `core::panicking::panic_fmt`, one of `stopEntries`. -/
def panicFmtLabel : Label := "_RNvNtCskADBYZwJmSU_4core9panicking9panic_fmt"

/-- `core::result::unwrap_failed`, one of `stopEntries`. -/
def unwrapFailedLabel : Label := "_RNvNtCskADBYZwJmSU_4core6result13unwrap_failed"

/-- **The two real stops of `hashmap_random_keys`**, its code placed at `k`: `panic_fmt`, called for an error of
`getrandom` that std neither retries nor falls back on (returning to directive `182`, `.LLinuxHashmapRandomKeys_46`),
and `unwrap_failed`, called when `/dev/urandom` does not open or cannot be read (returning to `202`, the `ud2` before
`.LLinuxHashmapRandomKeys_41`). With each stop, its cause: what the calls gave, from the entry `m0`; for the
second stop, with the image's bytes of the test of the path (`PathMaskAt`), as that test's other branch ends there too. -/
def Stopped [Host] (V : Seen) (e : BitVec 64) (m0 : MachineData) (k : Nat) (st : MachineState) : Prop :=
  (st.pc = Kraken.label! panicFmtLabel ∧ retOf st.data = Host.addrOf (k + 182) ∧ Refused V e) ∨
    (st.pc = Kraken.label! unwrapFailedLabel ∧ retOf st.data = Host.addrOf (k + 202) ∧ (PathMaskAt m0.dmem → NoDevice V e m0))

/-- RSP at each of the two stops of the invocation from `m0`. -/
def stopRsp (m0 : MachineData) : BitVec 64 := rspOf m0 - 112#64

/-- **RSP at each request of the invocation from `m0`**: in the frame of `hashmap_random_keys` itself, or in that of `File::open_c`, 720 bytes below. -/
def OwnRsp (m0 : MachineData) (s : BitVec 64) : Prop := s = rspOf m0 - 112#64 ∨ s = rspOf m0 - 112#64 - 640#64 - 80#64

end

namespace Main

@[expose] public section

/-- What the function's run reaches; or a state in `N`. -/
def Goal [Host] (N : MachineState → Prop) (V : Seen) (e : BitVec 64) (rt : Runtime) (S : Nat) (σ0 : RtState) (m0 : MachineData) (k : Nat)
    (st : MachineState) : Prop :=
  (st.pc = retOf m0 ∧ rspOf st.data = rspOf m0 + 8#64 ∧ LeafPost rt S σ0 m0 st.data) ∨ Stopped V e m0 k st ∨ N st

/-- What the function's run reaches, with RSP at a stop; or a state in `N`. -/
def GoalR [Host] (N : MachineState → Prop) (V : Seen) (e : BitVec 64) (rt : Runtime) (S : Nat) (σ0 : RtState) (m0 : MachineData) (k : Nat)
    (st : MachineState) : Prop :=
  (st.pc = retOf m0 ∧ rspOf st.data = rspOf m0 + 8#64 ∧ LeafPost rt S σ0 m0 st.data) ∨ (Stopped V e m0 k st ∧ rspOf st.data = stopRsp m0) ∨ N st

/-- **What the run reaches, each cause a call with entry and return in `On`, before the end** (`Seen.before`), or one of `F`; or a state that is not in `On`. -/
def GoalIn [Host] (On : MachineState → Prop) (W : Seen) (A : Label → Int64 → Prop) (F : Seen) (e : BitVec 64) (rt : Runtime) (S : Nat) (σ0 : RtState) (m0 : MachineData) (k : Nat)
    (st : MachineState) : Prop :=
  GoalR (fun st ↦ ¬ On st) ((W.before On A st).sup F) e rt S σ0 m0 k st

/-- The rest of the buffer: RBX bytes from R14, up to the end of the 16 bytes at `40` in the frame. -/
def Buf (m0 m : MachineData) : Prop :=
  1 ≤ (reg m .rbx).toNat ∧ (reg m .rbx).toNat ≤ 16 ∧
    (reg m .r14).toNat + (reg m .rbx).toNat + 56 = (rspOf m0).toNat

theorem GoalR.goal [Host] {N : MachineState → Prop} {V : Seen} {e : BitVec 64} {rt : Runtime} {S : Nat} {σ0 : RtState} {m0 : MachineData} {k : Nat} {st : MachineState} (h : GoalR N V e rt S σ0 m0 k st) : Goal N V e rt S σ0 m0 k st :=
  h.imp_right (Or.imp_left And.left)

end

public section

section
variable [Host] {N : MachineState → Prop} {On : MachineState → Prop} {V : Seen} {rt : Runtime} {R : Retries rt} {Cm : CallRel} {U : AskRel} {I : RtState → DataMem → Nat → Prop} {S S0 : Nat} {σ0 σ : RtState} {m0 m m1 m2 : MachineData}
  {ret e a : BitVec 64} {ex : Option (BitVec 64)} {k n : Nat}

omit [Host] in
theorem own_frame : OwnRsp m0 (rspOf m0 - 112#64) := .inl rfl

omit [Host] in
/-- No return of a request has RSP as at a stop. -/
theorem own_ne {s : BitVec 64} (h : OwnRsp m0 s) : s + 8#64 ≠ stopRsp m0 := fun h' ↦ by
  unfold stopRsp at h'
  rcases h with rfl | rfl <;> bv_omega

/-- A call of a stop entry is the function's end. -/
theorem stopped_of {st : MachineState} {env : Env} {l : Label} {i : Nat} (h : Stop.Ok env k st (.call l i)) (hr : rspOf st.data = stopRsp m0)
    (hl : l = panicFmtLabel ∧ i = 182 ∧ Refused V e ∨ l = unwrapFailedLabel ∧ i = 202 ∧ (PathMaskAt m0.dmem → NoDevice V e m0)) :
    Eventually (step1 Host.exe) (GoalR N V e rt S σ0 m0 k) st :=
  .done _ (.inr <| .inl ⟨hl.imp (fun ⟨h1, h2, hw⟩ ↦ ⟨h1 ▸ h.1, h2 ▸ h.2, hw⟩) fun ⟨h1, h2, hw⟩ ↦
    ⟨h1 ▸ h.1, h2 ▸ h.2, hw⟩, hr⟩)

theorem _root_.ProverAsm.Runtime.Hrk.Stopped.mono {W : Seen} {st : MachineState} (hl : Seen.Le V W) (h : Stopped V e m0 k st) : Stopped W e m0 k st :=
  h.imp (fun h ↦ ⟨h.1, h.2.1, h.2.2.mono hl⟩) fun h ↦ ⟨h.1, h.2.1, fun hp ↦ (h.2.2 hp).mono hl⟩

/-- **The ends of the walk of one invocation**: `E n F` with the calls `F` kept has the return and the two stops with a cause in `F`. -/
structure Ends (Cm : CallRel) (U : AskRel) (I : RtState → DataMem → Nat → Prop) (V : Seen) (A : Label → Int64 → Prop) (e : BitVec 64) (rt : Runtime) (S : Nat) (σ0 : RtState) (m0 : MachineData) (k : Nat) (E D : Nat → Seen → MachineState → Prop) : Prop
    extends Keeps rt Cm U I V A e (OwnRsp m0) E D where
  ret : ∀ {n : Nat} {F : Seen} {st : MachineState}, st.pc = retOf m0 → rspOf st.data = rspOf m0 + 8#64 → LeafPost rt S σ0 m0 st.data → Eventually (step1 Host.exe) (E n F) st
  stop : ∀ {n : Nat} {F : Seen} {st : MachineState}, Stopped F e m0 k st → rspOf st.data = stopRsp m0 → Eventually (step1 Host.exe) (E n F) st

/-- **From a state `st` on, with the calls `F` as causes**: the end, or a cut `C` from which the run goes on. `Y` has the ends `E n`. -/
theorem goal_cut {W F : Seen} {A : Label → Int64 → Prop} {E D : Nat → Seen → MachineState → Prop} (hX : Ends Cm U I W A e rt S σ0 m0 k E D) {C : MachineState → Prop} {st : MachineState} {n : Nat} {Y : Seen → MachineState → Prop} (hY : ∀ F st, E n F st → Y F st)
    (h : Eventually (step1 Host.exe) (GoalR C F e rt S σ0 m0 k) st) (hc : ∀ st', C st' → Eventually (step1 Host.exe) (Y F) st') : Eventually (step1 Host.exe) (Y F) st :=
  h.bind fun st' h ↦ h.elim (fun h ↦ (hX.ret h.1 h.2.1 h.2.2).mono (hY F)) fun h ↦ h.elim (fun h ↦ (hX.stop h.1 h.2).mono (hY F)) (hc st')

/-- **The ends for a set `On` of states**, each cause with its entry and its return in `On`, before the end, where `R` bounds the results that ask again. -/
theorem ends_on {W : Seen} {A : Label → Int64 → Prop} : Ends Comes R.Lowers R.Left W A e rt S σ0 m0 k (fun _ F ↦ GoalIn On W A F e rt S σ0 m0 k) (fun _ F ↦ GoalIn On W A F e rt S σ0 m0 k) where
  up hl _ h := h.imp_right fun h ↦ h.imp_left fun h ↦ ⟨h.1.mono (Seen.Le.left.sup (hl.trans .right)), h.2⟩
  start hi _ := (R.total _ _ hi).imp fun _ h ↦ ⟨h, fun _ _ h ↦ h⟩
  frame h hq := R.frame _ _ _ _ h hq
  down hu hi h := let ⟨n', h1, h2⟩ := hu _ hi; h n' h1 h2
  call {n l F st P} hl hA _ _ h hc := by
    refine call_bind (On := On) hl h (fun _ h ↦ .inr (.inr h)) fun r h1 h2 hm ↦ ?_
    have hr : CallBefore On A l st.data r.data r := ⟨hm, hA, by rw [← h1]; exact .refl _⟩
    have ho : Seen.Le (W.one l st.data r.data) (W.before On A r) :=
      ⟨fun _ _ ⟨h, h1, h2, h3⟩ ↦ ⟨h, by rw [h2, h3, ← h1]; exact hr⟩, fun _ _ ⟨h, h1, h2, h3⟩ ↦ ⟨h, by rw [h2, h3, ← h1]; exact hr⟩,
        fun _ _ ⟨h, h1, h2, h3⟩ ↦ ⟨h, by rw [h2, h3, ← h1]; exact hr⟩, fun _ _ ⟨h, h1, h2, h3⟩ ↦ ⟨h, by rw [h2, h3, ← h1]; exact hr⟩⟩
    exact (ProverX64V3Clmul.DispKit.eventually_runsBy (R := fun _ ↦ False) (fun _ h ↦ h.elim) (hc r h1 h2 (fun F ↦ GoalIn On W A F e rt S σ0 m0 k) (fun _ _ h ↦ h) fun _ _ _ h ↦ h)).mono fun _ ⟨h, hr⟩ ↦
      h.imp_right fun h ↦ h.imp_left fun h ↦ ⟨h.1.mono (Seen.Le.left.sup (Seen.Le.right.sup ((ho.trans (before_mono hr)).trans .left))), h.2⟩
  ret h1 h2 h3 := .done _ (.inl ⟨h1, h2, h3⟩)
  stop h1 h2 := .done _ (.inr (.inl ⟨h1.mono .right, h2⟩))

omit [Host] in
/-- The rest of the buffer after a count `c` at most the count asked. -/
theorem Buf.next {m' : MachineData} (h : Buf m0 m) {c : BitVec 64} (hc : c.toNat < (reg m .rbx).toNat)
    (h1 : reg m' .rbx = reg m .rbx - c) (h2 : reg m' .r14 = c + reg m .r14) :
    Buf m0 m' ∧ (reg m' .rbx).toNat = (reg m .rbx).toNat - c.toNat := by
  obtain ⟨h3, h4, h5⟩ := h
  have := (rspOf m0).isLt
  have h6 : (reg m' .rbx).toNat = (reg m .rbx).toNat - c.toNat := by
    rw [h1, BitVec.toNat_sub]
    omega
  have h7 : (reg m' .r14).toNat = c.toNat + (reg m .r14).toNat := by
    rw [h2, BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]
  exact ⟨⟨by omega, by omega, by omega⟩, h6⟩

omit [Host] in
theorem Buf.congr {m' : MachineData} (h : Buf m0 m) (h1 : reg m' .rbx = reg m .rbx) (h2 : reg m' .r14 = reg m .r14) :
    Buf m0 m' := by
  unfold Buf
  rw [h1, h2]
  exact h

/-- **The buffer at a call** is the caller's. -/
theorem Called.buffer (he : Entry rt S σ0 m0) (hS : 112 + S0 ≤ S) (hM : Body rt S σ0 m0 σ m)
    (hc : Called rt S σ0 m0 σ m m1) (hB : Buf m0 m) :
    CallerBytes σ S0 m1 (reg m .r14) (reg m .rbx).toNat ∧
      ∀ p, InRange (reg m .r14) (reg m .rbx).toNat p → Low S m0 p := by
  obtain ⟨h1, h2, h3⟩ := hB
  have h4 := he.rt.1.1
  have h5 := he.rt.1.2.1
  have hf := fr_toNat he.rt (Nat.le_trans (Nat.le_add_right 112 S0) hS)
  have hn : NoWrap (reg m .r14) (reg m .rbx).toNat := by unfold NoWrap; omega
  have hlow : ∀ p, InRange (reg m .r14) (reg m .rbx).toNat p → Low S m0 p := fun p hp ↦ by
    rw [Sym.inRange_iff hn] at hp
    unfold Low
    omega
  refine ⟨⟨fun i hi ↦ ?_, hn, fun i hi ↦ ⟨?_, fun hs ↦ ?_⟩⟩, hlow⟩
  · exact hc.run.kept _ (hM.wr_map he (low_wr he (hlow _ (inRange_at hn hi))))
      (hM.wr_own he (low_wr he (hlow _ (inRange_at hn hi))))
  · exact hM.wr_own he (low_wr he (hlow _ (inRange_at hn hi)))
  · have hr : (rspOf m1).toNat = (rspOf m0).toNat - 112 := by
      rw [show rspOf m1 = _ from hc.rsp]
      exact hf
    rw [scratchRet_iff (by omega) (by omega), hr, toNat_add_of_lt (by omega)] at hs
    omega

/-- **After a call that fills the buffer**: the body's state in the runtime's new state, the callee-saved registers
kept, and a retried result with one retry less left. -/
theorem io_back (he : Entry rt S σ0 m0) (hS : 112 + S0 ≤ S) (hM : Mid rt S σ0 m0 σ m)
    (hc : Called rt S σ0 m0 σ m m1) {G : BitVec 64 → Prop} (hG : ∀ p, G p → Low S m0 p) {again : MachineData → Prop}
    (h : IoPostWith rt U S0 σ G again m1 m2) (hrsp : rspOf m2 = rspOf m1 + 8#64) :
    ∃ σ', Mid rt S σ0 m0 σ' m2 ∧ Regs6 m1 m2 ∧ Run rt σ σ' (Low S m0) m m2 ∧
      (again m2 → U σ m1.dmem σ' m2.dmem) := by
  obtain ⟨⟨σ', hp, hg, hl, hh, ha⟩, hdf⟩ := h
  have hr : Run rt σ σ' (Low S m0) m1 m2 := Run.of_post hp hg hl hh (fun p hp ↦ hp.elim (hc.scr he hS) (hG p))
    (he.toBase.os_same hp.2.2.2.1 fun p hx ho ↦ by
      have hb := he.stat_ok (os_byte ho)
      have hw : Wr S m0 p := .inr (os_byte ho)
      have lo : ∀ {p}, Low S m0 p → scratchRet m0 S p := fun h ↦ he.scr (low_scratch he.rt.1.1 h)
      rcases hx with hx | hx | hx | hx
      · exact hM.wr_own he hw hx
      · exact hb.2.2 (lo (hc.scr he hS hx))
      · exact hb.2.2 (lo (hG p hx))
      · exact ProverX64V3Clmul.KeccakGkr.not_isNone_of_isSome (hc.run.kept p (hM.wr_map he hw) (hM.wr_own he hw)) hx)
  exact ⟨σ', hc.back he (Nat.le_trans (Nat.le_add_right 112 S0) hS) hM hr hp.1.1 hrsp hdf, hp.1.1, hc.run.trans hr, ha⟩

/-- **A call of `__errno_location`**: the body's state in the same state of the runtime, RAX the thread's `errno`. -/
theorem errno_call (he : Entry rt S σ0 m0) (hS : 112 + S0 ≤ S) (hE : ErrnoLocationSpec rt S0 e)
    (hM : Mid rt S σ0 m0 σ m) {st : MachineState} (hc : Called rt S σ0 m0 σ m st.data) {env : Env} {i : Nat}
    (hpc : Stop.Ok env k st (.call "__errno_location" i)) {Q : MachineState → Prop}
    (cont : ∀ st', st'.pc = Host.addrOf (k + i) → Mid rt S σ0 m0 σ st'.data → Quiet σ m st'.data →
      Run rt σ σ (Low S m0) m st'.data → Regs6 st.data st'.data → reg st'.data .rax = e → ErrnoOwned σ st'.data.dmem e →
      Eventually (step1 Host.exe) Q st') : Eventually (step1 Host.exe) Q st := by
  have hS' : 112 ≤ S := Nat.le_trans (Nat.le_add_right 112 S0) hS
  refine Eventually.bind (Spec.apply (hE σ) hpc.1 (hc.pre he hS hM.toBody)) fun st' ⟨h1, h2, ⟨h3, h4⟩, h5, h6, h7⟩ ↦ ?_
  have hown : ∀ p, Low S m0 p → ¬ σ.own p := fun p hp ↦ hM.wr_own he (low_wr he hp)
  have hs : SameOutside st.data.dmem st'.data.dmem (Low S m0) := fun p hp ↦ h3 p fun h ↦ hp (hc.scr he hS h)
  have hr : Run rt σ σ (Low S m0) st.data st'.data := Run.of_writes hc.run.rtAt h4.2 hs hown
    (fun p hp ↦ hc.run.kept p (hM.wr_map he (low_wr he hp)) (hown p hp)) (fun l hl i hi h ↦ he.wr_got l hl i hi (low_wr he h)) (os_low he hs)
  exact cont st' (h1.trans hpc.2) (hc.back he hS' hM hr h4.1 h2 h7) (hc.quiet.trans (Quiet.of_same hs hown))
    (hc.run.trans hr) h4.1 h5 h6

/-- The registers the return pops, by their place in the frame. -/
@[expose] def pops : List (Reg64 × Nat) := [(.rbx, 64), (.r12, 72), (.r13, 80), (.r14, 88), (.r15, 96), (.rbp, 104)]

omit [Host] in
/-- Where the return finds each callee-saved register. -/
theorem pops_saves : ∀ q ∈ pops, (q.2, reg m0 q.1) ∈ saves m0 := fun q hq ↦ by
  simp only [pops, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [saves]

omit [Host] in
theorem pops_all {r : Reg64} (h : calleeSaved r = true) : ∃ o, (r, o) ∈ pops := by
  cases r <;> simp_all [calleeSaved, pops]

/-- A word of the frame, as a walk loads it. -/
theorem saved_load (hM : Mid rt S σ0 m0 σ m) {o : Nat} {x : BitVec 64} (h : (o, x) ∈ saves m0) :
    (Sym.load 0 o 8).eval (envAt m0 m ret ex) = x :=
  load_reg (a := fr m0 + BitVec.ofNat 64 o) rfl (hM.saved (o, x) h)

/-- The state at the return keeps what `LeafPost` says. -/
theorem ret_post (hM : Mid rt S σ0 m0 σ m) (hd : m1.dmem = m.dmem) (hf : m1.df = m.df)
    (hsv : ∀ r, calleeSaved r = true → m1.regs.get64 r = m0.regs.get64 r) : LeafPost rt S σ0 m0 m1 := by
  have hrun := hM.run.congr hd
  refine ⟨⟨σ, hrun.post hsv fun _ hp ↦ hp, hrun.gift, hrun.liveEq, hrun.hole, ?_⟩, hf.trans hM.df, hrun.osf⟩
  rw [hd]
  exact hM.stat

omit [Host] in
theorem fr_ret : fr m0 + BitVec.ofInt 64 120 = rspOf m0 + 8#64 := by
  show rspOf m0 - 112#64 + 120#64 = _
  generalize rspOf m0 = r
  bv_omega

/-- **The return**: from a leaf that wrote nothing and popped the caller's registers. -/
theorem ret_goal (hM : Mid rt S σ0 m0 σ m) {S1 : SState} {st : MachineState}
    (hwf : (envAt m0 m ret ex).WFRo) (hm : Match (envAt m0 m ret ex) S1 st.data) (hw : S1.mem = [])
    (hrsp : S1.reg .rsp = some (.ptr 0 120))
    (hpops : AllOf (fun q ↦ S1.reg q.1 = some (.load 0 q.2 8)) pops)
    (hpc : st.pc = Int64.ofBitVec ((Sym.load 0 112 8).eval (envAt m0 m ret ex))) :
    Eventually (step1 Host.exe) (GoalR N V e rt S σ0 m0 k) st := by
  have hd : st.data.dmem = m.dmem := hm.dmem_eq_ro hwf hw
  have hpop := popped hm hpops (f := fun r ↦ m0.regs.get64 r) fun q hq ↦ saved_load hM (pops_saves q hq)
  have hpc1 : st.pc = retOf m0 := by
    rw [hpc, saved_load hM (o := 112) (x := (retOf m0).toBitVec) (by simp [saves])]
    exact Int64.ofBitVec_toBitVec _
  have hrsp1 : rspOf st.data = rspOf m0 + 8#64 := by
    have h : st.data.regs.get64 .rsp = _ := hm.regs .rsp _ hrsp
    simp only [Sym.eval] at h
    exact h.trans fr_ret
  have hsv : ∀ r, calleeSaved r = true → st.data.regs.get64 r = m0.regs.get64 r := fun r hr ↦
    let ⟨o, ho⟩ := pops_all hr
    hpop (r, o) ho
  exact .done _ (.inl ⟨hpc1, hrsp1, ret_post hM hd hm.df hsv⟩)

end

end

end Main

end ProverAsm.Runtime.Hrk
