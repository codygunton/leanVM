module

public import ProverAsm.Runtime.X64.Eprint.Contract
public import Bridge.ProverX64V3Clmul.Code.Runtime.LockContended
public import ProverAsm.Runtime.X64.Hrk.Bounds
public import ProverX64V3Clmul.Runtime.OnRun
public import ProverX64V3Clmul.Runtime.Trace
public import ProverX64V3Clmul.Runtime.CallThen
import ProverAsm.Runtime.X64.Hrk.Steps
import all ProverAsm.Runtime.X64.Eprint.LockWalks
import ProverAsm.Heavy

/-!
# `Mutex::lock_contended`

std calls the function when the lock's word is not `0` at the first try. The word is `0` for a free lock, `1` for a held one and `2` for a held
one with waiters.

- **`lock_takes`**: a lock that is free is taken, and the function returns.
- **`lock_waits`**: with a lock that is held the function comes to the call of `syscall` for a futex wait (`AtWait`), the word then `2`. It
  spins a hundred rounds first if the word is `1`.
- **`lock_waits_again`**: from each return of this call that keeps the caller's memory, it comes to the next one.
- **`lock_stuck`**: so in one given execution of this model, where no other thread writes the word, the function does not return: there is a
  wait with no return, or a wait after each place (`LockStuck`).

The lock that `__eprint` takes is `stderr`'s. `EprintPre` asks that it is free, and then `__eprint` does not call this function.
-/

namespace ProverAsm.Runtime.Eprint.Lock

open NativeRustcX64 NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Runtime.Hrk ProverX64V3Clmul.Runtime
open NativeRustcX64.Sym hiding toNat_sub_of_le
open ProverX64V3Clmul.DispKit (BackFrom Trace CallThen)
open ProverX64V3Clmul.KeccakGkr (toNat_sub_of_le toNat_add_of_lt scratchRet_iff scratch_iff stackOk_mapped not_isNone_of_isSome)
open ProverX64V3Clmul.Runtime.LockContended (code jumpTargets entryLabel)

@[expose] public section

/-- **The entry of `lock_contended`** for the lock's word at `mu`: 4 bytes of the caller's, off the runtime's GOT slots and `OS_FUNCTIONS`, and
`__errno_location` in its GOT slot. -/
structure LockPre [Host] (rt : Runtime) (S : Nat) (σ : RtState) (mu : BitVec 64) (m : MachineData) : Prop where
  call : CallPre rt S σ m
  rdi : reg m .rdi = mu
  word : CallerBytes σ S m mu 4
  got : GotApart mu 4
  os : CallerBytes σ S m (addrOf hrkOsFunctions) 8 ∧ ∀ i < 8, ¬ InRange mu 4 (addrOf hrkOsFunctions + BitVec.ofNat 64 i)
  errno : CallerBytes σ S m (gotAddr "__errno_location") 8 ∧ WordAt m.dmem (gotAddr "__errno_location") 8 (addrOf "__errno_location").toNat ∧
    ∀ i < 8, ¬ InRange mu 4 (gotAddr "__errno_location" + BitVec.ofNat 64 i)

/-- **The entry of `syscall` for a futex wait** on the word at `mu`, which is `2`: `futex(mu, FUTEX_WAIT_BITSET_PRIVATE, 2, …)`. -/
def WaitPre [Host] (rt : Runtime) (S : Nat) (σ : RtState) (mu : BitVec 64) (m : MachineData) : Prop :=
  CallPre rt S σ m ∧ reg m .rdi = 202#64 ∧ reg m .rsi = mu ∧ reg m .rdx = 137#64 ∧ reg m .rcx = 2#64 ∧ WordAt m.dmem mu 4 2

/-- The return of a futex wait: the caller's memory as before. -/
def WaitPost [Host] (rt : Runtime) (S : Nat) (σ : RtState) (m m' : MachineData) : Prop :=
  (∃ σ', RtPost rt S σ σ' (fun _ ↦ False) m m' ∧ NoGift σ σ' m ∧ σ'.live = σ.live ∧ HoleKept m m') ∧ m'.df = false

/-- The frame's base. -/
abbrev fr (m0 : MachineData) : BitVec 64 := rspOf m0 - 80#64

/-- What the function writes. -/
def LW (S : Nat) (mu : BitVec 64) (m0 : MachineData) (p : BitVec 64) : Prop := scratch m0 S p ∨ InRange mu 4 p

/-- The state between two walks at a wait, RSP apart. -/
structure Bd [Host] (rt : Runtime) (S : Nat) (σ0 : RtState) (mu : BitVec 64) (m0 : MachineData) (σ : RtState) (m : MachineData) : Prop where
  run : Run rt σ0 σ (LW S mu m0) m0 m
  df : m.df = false
  rbp : reg m .rbp = fr m0 + 72#64
  rbx : reg m .rbx = mu
  r15 : reg m .r15 = addrOf "syscall"
  r12 : reg m .r12 = addrOf "__errno_location"
  two : WordAt m.dmem mu 4 2
  limit : WordAt m.dmem (fr m0 + 16#64) 8 0

/-- **The run is at the futex wait** of the call of `lock_contended` that was entered with `m0`. -/
def AtWait [Host] (rt : Runtime) (S S0 : Nat) (σ0 : RtState) (mu : BitVec 64) (m0 : MachineData) (st : MachineState) : Prop :=
  ∃ k σ, NativeRustcX64.Placed code k ∧ st.pc = Kraken.label! "syscall" ∧ retOf st.data = Host.addrOf (k + 66) ∧
    rspOf st.data = fr m0 ∧ WaitPre rt S0 σ mu st.data ∧ Bd rt S σ0 mu m0 σ st.data

/-- **The execution `t` stays in the call of `lock_contended` that was entered with `m0`**: there is a futex wait with no return, or there is
one after each place. -/
def LockStuck [Host] (t : Nat → MachineState) (rt : Runtime) (S S0 : Nat) (σ0 : RtState) (mu : BitVec 64) (m0 : MachineData) (p : Nat) : Prop :=
  (∃ i, p ≤ i ∧ AtWait rt S S0 σ0 mu m0 (t i) ∧ ∀ j, i < j → ¬ BackFrom (t i).data (t j)) ∨ ∀ N, ∃ i, N ≤ i ∧ p ≤ i ∧ AtWait rt S S0 σ0 mu m0 (t i)

/-- A leaf's writes: in the frame and the lock's word, this then `2`, and the time limit none. -/
def okMem (S1 : SState) : Bool :=
  writesWithin S1 [(0, 0, 80), (1, 0, 4)] &&
    ((List.range 4).all (fun i ↦ decide (findWrite 1 (0 + i) S1.mem = some (.lit 2, i))) || writesWithin S1 [(0, 0, 80)]) &&
      ((List.range 8).all (fun i ↦ decide (findWrite 0 (16 + i) S1.mem = some (.lit 0, i))) || writesWithin S1 [(0, 0, 16)])

/-- The registers at a wait's call. -/
def okRegs (S1 : SState) : Bool :=
  decide (S1.reg .rsp = some (.ptr 0 0)) && decide (S1.reg .rbp = some (.ptr 0 72)) && decide (S1.reg .rbx = some (.ptr 1 0)) &&
    decide (S1.reg .r15 = some (.label "syscall")) && decide (S1.reg .r12 = some (.label "__errno_location")) && decide (S1.reg .rdi = some (.lit 202)) &&
      decide (S1.reg .rsi = some (.ptr 1 0)) && decide (S1.reg .rdx = some (.lit 137)) && decide (S1.reg .rcx = some (.lit 2))

/-- A walk's environment. -/
def envL [Host] (mu : BitVec 64) (m0 m : MachineData) (ex : List (BitVec 64 × Nat)) (ret : BitVec 64) : Env :=
  { Env.ofMachine m ([(fr m0, 88), (mu, 4)] ++ ([(gotAddr "syscall", 8), (gotAddr "__errno_location", 8)] ++ ex)) (fun _ ↦ 0) ret with
    roRegions := List.range' 2 (2 + ex.length) }

end

public section

variable [Host] {rt : Runtime} {S S0 k : Nat} {σ0 σ : RtState} {mu e : BitVec 64} {m0 m m1 : MachineData}

omit [Host] in
private theorem allOf_mem {α : Type} {P : α → Prop} : ∀ {l : List α}, AllOf P l → ∀ x ∈ l, P x
  | _ :: _, h, _, .head _ => h.1
  | _ :: _, h, _, .tail _ hx => allOf_mem h.2 _ hx

omit [Host] in
private theorem regionsOk : ∀ l : List (BitVec 64 × Nat), RegionsOk (l.map (·.2)) l
  | [] => trivial
  | _ :: l => ⟨rfl, regionsOk l⟩

section
variable (H : LockPre rt S σ0 mu m0) (hS : 80 ≤ S)
include H

private theorem wr {p : BitVec 64} (h : LW S mu m0 p) : (m0.dmem.get? p).isSome ∧ ¬ σ0.own p ∧
    ∀ l ∈ runtimeSyms, ∀ i < 8, p ≠ gotAddr l + BitVec.ofNat 64 i := by
  rcases h with h | h
  · have hs : scratchRet m0 S p := by
      rw [scratch_iff H.call.1.1.1] at h
      exact (scratchRet_iff H.call.1.1.1 H.call.1.1.2.1).mpr (by omega)
    exact ⟨stackOk_mapped H.call.1.1 hs, H.call.1.2.2.2.1 p hs, fun l hl i hi he ↦ H.call.1.2.2.2.2.2 l hl i hi (he ▸ hs)⟩
  · obtain ⟨i, hi, rfl⟩ := inRange_off h
    exact ⟨H.word.1 i hi, (H.word.2.2 i hi).1, fun l hl j hj he ↦ H.got l hl j hj (he ▸ h)⟩

include hS in
/-- The frame's bytes. -/
private theorem frame {o : Nat} (ho : o < 88) : (fr m0 + BitVec.ofNat 64 o).toNat = (rspOf m0).toNat - 80 + o ∧ scratchRet m0 S (fr m0 + BitVec.ofNat 64 o) := by
  have h1 := H.call.1.1.1
  have h2 := H.call.1.1.2.1
  have hf : (fr m0).toNat = (rspOf m0).toNat - 80 := toNat_sub_of_le (S := 80) (Nat.le_trans hS h1)
  have h := toNat_add_of_lt (a := fr m0) (i := o) (by omega)
  exact ⟨by omega, (scratchRet_iff h1 h2).mpr (by omega)⟩

include hS in
private theorem frame_wrap : NoWrap (fr m0) 88 := by
  have h1 := H.call.1.1.1
  have h2 := H.call.1.1.2.1
  have hf : (fr m0).toNat = (rspOf m0).toNat - 80 := toNat_sub_of_le (S := 80) (Nat.le_trans hS h1)
  unfold NoWrap
  omega

/-- The two GOT slots. -/
private theorem slots {r : BitVec 64 × Nat} (hr : r ∈ [(gotAddr "syscall", 8), (gotAddr "__errno_location", 8)]) : 0 < r.2 ∧ NoWrap r.1 r.2 ∧
    ∀ i < r.2, (m0.dmem.get? (r.1 + BitVec.ofNat 64 i)).isSome ∧ ¬ σ0.own (r.1 + BitVec.ofNat 64 i) ∧ ¬ scratchRet m0 S (r.1 + BitVec.ofNat 64 i) ∧
      ¬ InRange mu 4 (r.1 + BitVec.ofNat 64 i) := by
  have hs : "syscall" ∈ runtimeSyms := by decide
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · obtain ⟨g1, g2, g3⟩ := H.call.1.2.2.2.2.1.1 _ hs
    exact ⟨Nat.zero_lt_succ _, g2, fun i hi ↦ ⟨g1.1 i hi, g3 i hi, H.call.1.2.2.2.2.2 _ hs i hi, H.got _ hs i hi⟩⟩
  · exact ⟨Nat.zero_lt_succ _, H.errno.1.2.1, fun i hi ↦ ⟨H.errno.1.1 i hi, (H.errno.1.2.2 i hi).1, (H.errno.1.2.2 i hi).2, H.errno.2.2 i hi⟩⟩

private theorem not_lw {p : BitVec 64} (h1 : ¬ scratchRet m0 S p) (h2 : ¬ InRange mu 4 p) : ¬ LW S mu m0 p := fun h ↦
  h.elim (fun h ↦ h1 (by
    rw [scratch_iff H.call.1.1.1] at h
    exact (scratchRet_iff H.call.1.1.1 H.call.1.1.2.1).mpr (by omega))) h2

include hS in
/-- **A walk of the function.** -/
private theorem lwalk (hp : NativeRustcX64.Placed code k) (hr : Run rt σ0 σ (LW S mu m0) m0 m) {st : MachineState} (hst : st.data = m)
    {ex : List (BitVec 64 × Nat)} (hex : ∀ r ∈ ex, 0 < r.2 ∧ NoWrap r.1 r.2 ∧ ∀ i < r.2, (m.dmem.get? (r.1 + BitVec.ofNat 64 i)).isSome ∧ σ.own (r.1 + BitVec.ofNat 64 i))
    {n : Nat} (hn : n = ex.length) (hsz : ex.map (·.2) = List.replicate n 4) {regs : List (Reg64 × Sym)} {kn : List Write} {cuts : List Nat} {i j : Nat} {lv : List Leaf}
    (hw : run code jumpTargets cuts i (cut n regs kn) = some lv) (hpc : st.pc = Host.addrOf (k + i)) (hret : rets j lv = true)
    (hlim : ∀ lf ∈ lv, writesWithin lf.S [(0, 0, 80), (1, 0, 4)] = true)
    (hregs : AllOf (fun p ↦ m.regs.get64 p.1 = p.2.eval (envL mu m0 m ex (Host.addrOf (k + j)).toBitVec)) regs)
    (hkn : AllOf (fun w ↦ ∀ i < w.n, m.dmem.get? ((envL mu m0 m ex (Host.addrOf (k + j)).toBitVec).base w.r + BitVec.ofNat 64 (w.off + i)) =
      some (byteOf (w.v.eval (envL mu m0 m ex (Host.addrOf (k + j)).toBitVec)) i)) kn) {R : MachineState → Prop}
    (cont : ∀ lf ∈ lv, ∀ st', lf.Holds (envL mu m0 m ex (Host.addrOf (k + j)).toBitVec) k st' → (envL mu m0 m ex (Host.addrOf (k + j)).toBitVec).WFRo →
      Run rt σ0 σ (LW S mu m0) m0 st'.data → Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  subst hst hn
  have hown : ∀ {p}, LW S mu m0 p → ¬ σ.own p ∧ (st.data.dmem.get? p).isSome := fun {p} h ↦
    ⟨hr.not_own (wr H h).1 (wr H h).2.1, hr.kept p (wr H h).1 (wr H h).2.1⟩
  have hfm : ∀ i < 88, (st.data.dmem.get? (fr m0 + BitVec.ofNat 64 i)).isSome ∧ ¬ σ.own (fr m0 + BitVec.ofNat 64 i) := fun i hi ↦
    have hs := (frame H hS hi).2; have h1 := stackOk_mapped H.call.1.1 hs; have h2 := H.call.1.2.2.2.1 _ hs; ⟨hr.kept _ h1 h2, hr.not_own h1 h2⟩
  have hmu : ∀ i < 4, (st.data.dmem.get? (mu + BitVec.ofNat 64 i)).isSome ∧ ¬ σ.own (mu + BitVec.ofNat 64 i) := fun i hi ↦
    ⟨hr.kept _ (H.word.1 i hi) (H.word.2.2 i hi).1, hr.not_own (H.word.1 i hi) (H.word.2.2 i hi).1⟩
  have hwf : (envL mu m0 st.data ex (Host.addrOf (k + j)).toBitVec).WFRo := by
    refine wfRo_split [(fr m0, 88), (mu, 4)] ([(gotAddr "syscall", 8), (gotAddr "__errno_location", 8)] ++ ex) rfl ?_ (fun r h ↦ ?_)
      (.cons (fun r h ↦ ?_) (List.pairwise_singleton _ _)) fun w hw' r h ↦ ?_
    · show List.range' 2 (2 + ex.length) = List.range' 2 ([(gotAddr "syscall", 8), (gotAddr "__errno_location", 8)] ++ ex).length
      rw [List.length_append]
      rfl
    · rcases List.mem_append.mp h with h | h
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with rfl | rfl
        · exact ⟨fun i hi ↦ (hfm i hi).1, frame_wrap H hS⟩
        · exact ⟨fun i hi ↦ (hmu i hi).1, H.word.2.1⟩
      · rcases List.mem_append.mp h with h | h
        · obtain ⟨-, g2, g3⟩ := slots H h
          exact ⟨fun i hi ↦ hr.kept _ (g3 i hi).1 (g3 i hi).2.1, g2⟩
        · exact ⟨fun i hi ↦ ((hex r h).2.2 i hi).1, (hex r h).2.1⟩
    · obtain rfl := List.mem_singleton.mp h
      exact apart_of_off (Nat.zero_lt_succ _) (Nat.zero_lt_succ _) (frame_wrap H hS) H.word.2.1 fun i hi hq ↦ by
        obtain ⟨o, ho, he⟩ := inRange_off hq
        exact (H.word.2.2 o ho).2 (he ▸ (frame H hS hi).2)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hw'
      rcases List.mem_append.mp h with h | h
      · obtain ⟨g1, g2, g3⟩ := slots H h
        rcases hw' with rfl | rfl
        · refine apart_of_off (Nat.zero_lt_succ _) g1 (frame_wrap H hS) g2 fun i hi hq ↦ ?_
          obtain ⟨o, ho, he⟩ := inRange_off hq
          exact (g3 o ho).2.2.1 (he ▸ (frame H hS hi).2)
        · refine apart_of_off (Nat.zero_lt_succ _) g1 H.word.2.1 g2 fun i hi hq ↦ ?_
          obtain ⟨o, ho, he⟩ := inRange_off hq
          exact (g3 o ho).2.2.2 (he ▸ inRange_at H.word.2.1 hi)
      · obtain ⟨g1, g2, g3⟩ := hex r h
        rcases hw' with rfl | rfl
        · refine apart_of_off (Nat.zero_lt_succ _) g1 (frame_wrap H hS) g2 fun i hi hq ↦ ?_
          obtain ⟨o, ho, he⟩ := inRange_off hq
          exact (hfm i hi).2 (he ▸ (g3 o ho).2)
        · refine apart_of_off (Nat.zero_lt_succ _) g1 H.word.2.1 g2 fun i hi hq ↦ ?_
          obtain ⟨o, ho, he⟩ := inRange_off hq
          exact (hmu i hi).2 (he ▸ (g3 o ho).2)
  have hsl : ∀ {l : Label}, (gotAddr l, 8) ∈ [(gotAddr "syscall", 8), (gotAddr "__errno_location", 8)] → WordAt m0.dmem (gotAddr l) 8 (addrOf l).toNat →
      ∀ i < 8, st.data.dmem.get? (gotAddr l + BitVec.ofNat 64 (0 + i)) = some (byteOf (addrOf l) i) := fun {l} hl hw ↦ by
    obtain ⟨-, -, g3⟩ := slots H hl
    refine WordAt.bytes (x := addrOf l) ?_
    rw [show gotAddr l + BitVec.ofNat 64 0 = gotAddr l from BitVec.add_zero _]
    exact hw.of_agree fun i hi ↦ hr.get_eq (g3 i hi).1 (g3 i hi).2.1 (not_lw H (g3 i hi).2.2.1 (g3 i hi).2.2.2)
  have k1 := hsl (.head _) (H.call.1.2.2.2.2.1.1 _ (by decide)).1
  have k2 := hsl (.tail _ (.head _)) H.errno.2.1
  have hm : Match (envL mu m0 st.data ex (Host.addrOf (k + j)).toBitVec) (cut ex.length regs kn) st.data :=
    { match_ofMachine_ro (m := st.data) (vars := fun _ ↦ 0) (ret := (Host.addrOf (k + j)).toBitVec) (ro := List.range' 2 (2 + ex.length))
        (regions := [(fr m0, 88), (mu, 4)] ++ ([(gotAddr "syscall", 8), (gotAddr "__errno_location", 8)] ++ ex))
        (sregions := [88, 4, 8, 8] ++ List.replicate ex.length 4) (known := regs) (bounds := []) (aliases := [])
        (labels := [(gotLabel "syscall", 2), (gotLabel "__errno_location", 3)]) (by
          rw [← hsz]
          exact ⟨rfl, rfl, rfl, rfl, regionsOk ex⟩) hregs ⟨rfl, rfl, trivial⟩ trivial trivial with
      known := fun w hw' ↦ by
        change w ∈ (⟨2, 0, 8, .label "syscall"⟩ : Write) :: ⟨3, 0, 8, .label "__errno_location"⟩ :: kn at hw'
        rcases List.mem_cons.mp hw' with rfl | hw'
        · exact k1
        rcases List.mem_cons.mp hw' with rfl | hw'
        · exact k2
        · exact allOf_mem hkn w hw' }
  refine walk_run hp hw hwf (rets_ok hret rfl) hpc hm [(0, 0, 80), (1, 0, 4)] hlim fun lf hlf st' h1 hk hs ↦ cont lf hlf st' h1 hwf (hr.trans ?_)
  have hR := H.call.1.1.1
  have hf0 := (frame H hS (o := 0) (by decide)).1
  rw [show fr m0 + BitVec.ofNat 64 0 = fr m0 from BitVec.add_zero _] at hf0
  have hs' : SameOutside st.data.dmem st'.data.dmem (LW S mu m0) := hs.mono fun p ⟨q, hq, b, sz, hb, h4, h5⟩ ↦ by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · cases hb
      refine .inl ((scratch_iff hR).mpr ?_)
      simp only at h4 h5
      omega
    · cases hb
      refine .inr ((Sym.inRange_iff H.word.2.1).mpr ?_)
      simp only at h4 h5
      omega
  exact Run.of_writes hr.rtAt hk hs' (fun p hp ↦ (hown hp).1) (fun p hp ↦ (hown hp).2) (fun l hl i hi hx ↦ (wr H hx).2.2 l hl i hi rfl)
    (.inl fun i hi ↦ hs' _ (not_lw H (H.os.1.2.2 i hi).2 (H.os.2 i hi)))

include hS in
/-- The two words after a walk. -/
private theorem leaf_words {ex : List (BitVec 64 × Nat)} {ret : BitVec 64} {S1 : SState} (hwf : (envL mu m0 m ex ret).WFRo)
    (hm : Match (envL mu m0 m ex ret) S1 m1) (hok : okMem S1 = true) (h1 : writesWithin S1 [(0, 0, 80)] = true → WordAt m.dmem mu 4 2)
    (h2 : writesWithin S1 [(0, 0, 16)] = true → WordAt m.dmem (fr m0 + 16#64) 8 0) :
    WordAt m1.dmem mu 4 2 ∧ WordAt m1.dmem (fr m0 + 16#64) 8 0 := by
  simp only [okMem, Bool.and_eq_true, Bool.or_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq] at hok
  obtain ⟨⟨-, g1⟩, g2⟩ := hok
  have hR := H.call.1.1.1
  have hf0 := (frame H hS (o := 0) (by decide)).1
  rw [show fr m0 + BitVec.ofNat 64 0 = fr m0 from BitVec.add_zero _] at hf0
  constructor
  · rcases g1 with g1 | g1
    · have := word_written hm (r := 1) (o := 0) (n := 4) (b := mu) (sz := 4) (v := .lit 2) rfl (by decide) g1 (by
        show (BitVec.ofNat 64 2).toNat < _
        decide)
      rwa [show mu + BitVec.ofNat 64 0 = mu from BitVec.add_zero _] at this
    · refine (h1 g1).of_off (hm.sameOutside_within hwf g1) fun i hi ⟨q, hq, b, sz, hb, h4, h5⟩ ↦ (H.word.2.2 i hi).2 ?_
      obtain rfl := List.mem_singleton.mp hq
      cases hb
      refine (scratchRet_iff hR H.call.1.1.2.1).mpr ?_
      simp only at h4 h5
      omega
  · rcases g2 with g2 | g2
    · exact word_written hm (r := 0) (o := 16) (n := 8) (b := fr m0) (sz := 88) (v := .lit 0) rfl (by decide) g2 (Nat.pow_pos (by decide))
    · refine (h2 g2).of_off (hm.sameOutside_within hwf g2) fun i hi ⟨q, hq, b, sz, hb, h4, h5⟩ ↦ ?_
      obtain rfl := List.mem_singleton.mp hq
      cases hb
      rw [show fr m0 + 16#64 + BitVec.ofNat 64 i = _ from addr_add _ 16 i, (frame H hS (o := 16 + i) (by omega)).1] at h5
      simp only at h5
      omega

/-- **A leaf at a wait.** -/
private theorem leaf_wait (hS : 80 + S0 ≤ S) (hp : NativeRustcX64.Placed code k) {ex : List (BitVec 64 × Nat)} {lf : Leaf} {st1 : MachineState}
    (h : lf.Holds (envL mu m0 m ex (Host.addrOf (k + 66)).toBitVec) k st1) (hwf : (envL mu m0 m ex (Host.addrOf (k + 66)).toBitVec).WFRo)
    (hr : Run rt σ0 σ (LW S mu m0) m0 st1.data) (hd : m.df = false) (hst : lf.stop = .call "syscall" 66) (hreg : okRegs lf.S = true) (hok : okMem lf.S = true)
    (h1 : writesWithin lf.S [(0, 0, 80)] = true → WordAt m.dmem mu 4 2)
    (h2 : writesWithin lf.S [(0, 0, 16)] = true → WordAt m.dmem (fr m0 + 16#64) 8 0) : AtWait rt S S0 σ0 mu m0 st1 := by
  obtain ⟨w1, w2⟩ := leaf_words H (by omega) hwf h.1 hok h1 h2
  simp only [okRegs, Bool.and_eq_true, decide_eq_true_eq] at hreg
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨g1, g2⟩, g3⟩, g4⟩, g5⟩, g6⟩, g7⟩, g8⟩, g9⟩ := hreg
  have hz : ∀ {a : BitVec 64}, a + BitVec.ofInt 64 0 = a := BitVec.add_zero _
  have hsp : rspOf st1.data = fr m0 := (h.1.regs .rsp _ g1).trans hz
  have hR := H.call.1.1.1
  have hal := H.call.2.2
  have hpc := h.2.2
  rw [hst] at hpc
  have hd1 := h.1.df.trans hd
  refine ⟨k, σ, hp, hpc.1, hpc.2, hsp, ⟨⟨hr.rtPre (j := 80) H.call.1 hsp hS, hd1, ?_⟩, h.1.regs .rdi _ g6, (h.1.regs .rsi _ g7).trans hz, h.1.regs .rdx _ g8, h.1.regs .rcx _ g9, w1⟩,
    ⟨hr, hd1, h.1.regs .rbp _ g2, (h.1.regs .rbx _ g3).trans hz, h.1.regs .r15 _ g4, h.1.regs .r12 _ g5, w1, w2⟩⟩
  rw [hsp, show (fr m0).toNat = (rspOf m0).toNat - 80 from toNat_sub_of_le (S := 80) (by omega)]
  omega

/-- The state after a call that leaves the caller's memory. -/
private theorem back (hS : 80 + S0 ≤ S) {σ' : RtState} (h : Bd rt S σ0 mu m0 σ m) (hsp : rspOf m = fr m0) (h1 : RtPost rt S0 σ σ' (fun _ ↦ False) m m1)
    (h2 : NoGift σ σ' m) (h3 : σ'.live = σ.live) (h4 : HoleKept m m1) (hd : m1.df = false) : Bd rt S σ0 mu m0 σ' m1 := by
  have hR := H.call.1.1.1
  have hR2 := H.call.1.1.2.1
  have hf : (rspOf m).toNat = (rspOf m0).toNat - 80 := by rw [hsp]; exact toNat_sub_of_le (S := 80) (by omega)
  have hsc : ∀ {p}, scratch m S0 p → (rspOf m0).toNat - S ≤ p.toNat ∧ p.toNat < (rspOf m0).toNat - 80 := fun {p} hp ↦ by
    rw [scratch_iff (by omega), hf] at hp
    omega
  have hns : ∀ {p}, ¬ scratchRet m0 S p → ¬ scratch m S0 p := fun hn hp ↦ hn ((scratchRet_iff hR hR2).mpr (by have := hsc hp; omega))
  have ho : OsStep m.dmem m1.dmem := .inl fun i hi ↦ h1.2.2.2.1 _ fun hx ↦ by
    obtain ⟨g1, -, g3⟩ := H.os.1
    rcases hx with hx | hx | hx | hx
    · exact h.run.not_own (g1 i hi) (g3 i hi).1 hx
    · exact hns (g3 i hi).2 hx
    · exact hx
    · exact not_isNone_of_isSome (h.run.kept _ (g1 i hi) (g3 i hi).1) hx
  have hr : Run rt σ σ' (scratch m S0) m m1 := Run.of_post h1 h2 h3 h4 (fun _ hp ↦ hp.elim id False.elim) ho
  have hreg := h1.1.1
  refine ⟨h.run.trans (hr.mono fun p hp ↦ .inl ((scratch_iff hR).mpr (by have := hsc hp; omega))), hd, (hreg .rbp rfl).trans h.rbp, (hreg .rbx rfl).trans h.rbx,
    (hreg .r15 rfl).trans h.r15, (hreg .r12 rfl).trans h.r12, hr.word h.two (fun i hi ↦ h.run.not_own (H.word.1 i hi) (H.word.2.2 i hi).1) fun i hi ↦ hns (H.word.2.2 i hi).2,
    hr.word h.limit (fun i hi ↦ ?_) fun i hi hx ↦ ?_⟩ <;> rw [show fr m0 + 16#64 + BitVec.ofNat 64 i = _ from addr_add _ 16 i] at *
  · have hs := (frame H (by omega) (o := 16 + i) (by omega)).2
    exact h.run.not_own (stackOk_mapped H.call.1.1 hs) (H.call.1.2.2.2.1 _ hs)
  · have := hsc hx
    rw [(frame H (by omega) (o := 16 + i) (by omega)).1] at this
    omega

end

/-- What a wait's walk takes of the state. -/
private theorem body_ok (h : Bd rt S σ0 mu m0 σ m) (hsp : rspOf m = fr m0 + 8#64) {ex : List (BitVec 64 × Nat)} {ret : BitVec 64} :
    AllOf (fun p ↦ m.regs.get64 p.1 = p.2.eval (envL mu m0 m ex ret)) body ∧
      AllOf (fun w : Write ↦ ∀ i < w.n, m.dmem.get? ((envL mu m0 m ex ret).base w.r + BitVec.ofNat 64 (w.off + i)) =
        some (byteOf (w.v.eval (envL mu m0 m ex ret)) i)) waitK := by
  refine ⟨⟨hsp, h.rbp, h.rbx.trans (BitVec.add_zero _).symm, h.r15, h.r12, trivial⟩, ?_⟩
  have k1 : ∀ i < 4, m.dmem.get? (mu + BitVec.ofNat 64 (0 + i)) = some (byteOf 2#64 i) := WordAt.bytes (x := 2#64) (by
    rw [show mu + BitVec.ofNat 64 0 = mu from BitVec.add_zero _]
    exact h.two)
  have k2 : ∀ i < 8, m.dmem.get? (fr m0 + BitVec.ofNat 64 (16 + i)) = some (byteOf 0#64 i) := WordAt.bytes (x := 0#64) h.limit
  exact ⟨k1, k2, trivial⟩

/-- **A free lock is taken.** -/
theorem lock_takes (H : LockPre rt S σ0 mu m0) (hS : 80 ≤ S) (hp : NativeRustcX64.Placed code k) (h0 : WordAt m0.dmem mu 4 0) :
    Eventually (step1 Host.exe) (fun st ↦ BackFrom m0 st ∧ RtPost rt S σ0 σ0 (InRange mu 4) m0 st.data ∧ WordAt st.data.dmem mu 4 1) ⟨m0, Kraken.label! entryLabel⟩ := by
  rw [show Kraken.label! entryLabel = Host.addrOf (k + 0) from hp.label (j := 0) rfl]
  have hz : ∀ {a : BitVec 64}, a + BitVec.ofInt 64 0 = a := BitVec.add_zero _
  have k1 : ∀ i < 4, m0.dmem.get? (mu + BitVec.ofNat 64 (0 + i)) = some (byteOf 0#64 i) := WordAt.bytes (x := 0#64) (by
    rw [show mu + BitVec.ofNat 64 0 = mu from BitVec.add_zero _]
    exact h0)
  refine lwalk H hS hp (Run.refl H.call.1) (st := ⟨m0, Host.addrOf (k + 0)⟩) rfl (ex := []) nofun rfl rfl (j := 0) e0 rfl rfl (by decide +kernel) ⟨by
      show rspOf m0 = rspOf m0 - 80#64 + 80#64
      rw [BitVec.sub_add_cancel], H.rdi.trans hz.symm, trivial⟩ ⟨k1, trivial⟩ fun lf hlf st1 h hwf hr ↦ ?_
  obtain rfl := List.mem_singleton.mp hlf
  have e8 : fr m0 + BitVec.ofNat 64 80 = rspOf m0 := BitVec.sub_add_cancel _ _
  have hrt : WordAt m0.dmem (fr m0 + BitVec.ofNat 64 80) 8 (retOf m0).toBitVec.toNat := by
    rw [e8]
    refine wordAt_ret fun i hi ↦ ?_
    rw [← e8, addr_add]
    exact stackOk_mapped H.call.1.1 (frame H hS (by omega)).2
  have hw := word_written h.1 (r := 1) (o := 0) (n := 4) (b := mu) (sz := 4) (v := .lit 1) rfl (by decide) (by decide +kernel) (by
    show (BitVec.ofNat 64 1).toNat < _
    decide)
  refine .done _ ⟨⟨?_, (h.1.regs .rsp _ rfl).trans ?_⟩, hr.post (fun r hr ↦ ?_) fun _ hp ↦ hp, by rwa [show mu + BitVec.ofNat 64 0 = mu from BitVec.add_zero _] at hw⟩
  · rw [show st1.pc = Int64.ofBitVec _ from h.2.2, show (Sym.load 0 80 8).eval _ = (retOf m0).toBitVec from load_reg (a := fr m0 + BitVec.ofNat 64 80) rfl hrt]
    exact Int64.ofBitVec_toBitVec _
  · show rspOf m0 - 80#64 + 88#64 = _
    rw [show (88#64 : BitVec 64) = 80#64 + 8#64 by decide, ← BitVec.add_assoc, BitVec.sub_add_cancel]
  · cases r <;> cases hr
    · exact h.1.regs .rbx _ rfl
    · exact h.1.regs .rbp _ rfl
    · exact h.1.regs .r12 _ rfl
    · exact h.1.regs .r13 _ rfl
    · exact h.1.regs .r14 _ rfl
    · exact h.1.regs .r15 _ rfl

/-- **With a held lock the function comes to a futex wait.** -/
theorem lock_waits (H : LockPre rt S σ0 mu m0) (hS : 80 + S0 ≤ S) (hp : NativeRustcX64.Placed code k)
    (h0 : WordAt m0.dmem mu 4 1 ∨ WordAt m0.dmem mu 4 2) :
    Eventually (step1 Host.exe) (AtWait rt S S0 σ0 mu m0) ⟨m0, Kraken.label! entryLabel⟩ := by
  rw [show Kraken.label! entryLabel = Host.addrOf (k + 0) from hp.label (j := 0) rfl]
  have hz : ∀ {a : BitVec 64}, a + BitVec.ofInt 64 0 = a := BitVec.add_zero _
  have hsp : rspOf m0 = rspOf m0 - 80#64 + 80#64 := by rw [BitVec.sub_add_cancel]
  rcases h0 with h0 | h0
  · have k1 : ∀ i < 4, m0.dmem.get? (mu + BitVec.ofNat 64 (0 + i)) = some (byteOf 1#64 i) := WordAt.bytes (x := 1#64) (by
      rw [show mu + BitVec.ofNat 64 0 = mu from BitVec.add_zero _]
      exact h0)
    refine lwalk H (by omega) hp (Run.refl H.call.1) (st := ⟨m0, Host.addrOf (k + 0)⟩) rfl (ex := []) nofun rfl rfl (j := 66) e1 rfl rfl (by decide +kernel)
      ⟨hsp, H.rdi.trans hz.symm, trivial⟩ ⟨k1, trivial⟩ fun lf hlf st1 h hwf hr ↦ ?_
    obtain rfl := List.mem_singleton.mp hlf
    exact .done _ (leaf_wait H hS hp h hwf hr H.call.2.1 rfl (by decide +kernel) (by decide +kernel) (fun h ↦ absurd h (by decide +kernel)) fun h ↦ absurd h (by decide +kernel))
  · have k1 : ∀ i < 4, m0.dmem.get? (mu + BitVec.ofNat 64 (0 + i)) = some (byteOf 2#64 i) := WordAt.bytes (x := 2#64) (by
      rw [show mu + BitVec.ofNat 64 0 = mu from BitVec.add_zero _]
      exact h0)
    refine lwalk H (by omega) hp (Run.refl H.call.1) (st := ⟨m0, Host.addrOf (k + 0)⟩) rfl (ex := []) nofun rfl rfl (j := 66) e2 rfl rfl (by decide +kernel)
      ⟨hsp, H.rdi.trans hz.symm, trivial⟩ ⟨k1, trivial⟩ fun lf hlf st1 h hwf hr ↦ ?_
    obtain rfl := List.mem_singleton.mp hlf
    exact .done _ (leaf_wait H hS hp h hwf hr H.call.2.1 rfl (by decide +kernel) (by decide +kernel) (fun _ ↦ h0) fun h ↦ absurd h (by decide +kernel))

/-- **After a futex wait that returned, the function comes to the next one**: the lock's word is still `2`. `σ` is the runtime's state at the
wait, and `hrt`, `hsp`, `hB` are `AtWait`. -/
theorem lock_waits_again (H : LockPre rt S σ0 mu m0) (hS : 80 + S0 ≤ S) (hE : ErrnoLocationSpec rt S0 e) {c r : MachineState}
    (hp : NativeRustcX64.Placed code k) (hrt : retOf c.data = Host.addrOf (k + 66)) (hsp : rspOf c.data = fr m0) (hB : Bd rt S σ0 mu m0 σ c.data)
    (hb : BackFrom c.data r) (hq : WaitPost rt S0 σ c.data r.data) : Eventually (step1 Host.exe) (AtWait rt S S0 σ0 mu m0) r := by
  obtain ⟨⟨σ', q1, q2, q3, q4⟩, q5⟩ := hq
  have hS' : 80 ≤ S := by omega
  have hB1 := back H hS hB hsp q1 q2 q3 q4 q5
  have hsp1 : rspOf r.data = fr m0 + 8#64 := by rw [hb.2, hsp]
  obtain ⟨b1, b2⟩ := body_ok hB1 hsp1 (ex := []) (ret := (Host.addrOf (k + 66)).toBitVec)
  refine lwalk H hS' hp hB1.run rfl (ex := []) nofun rfl rfl (j := 66) w66 (hb.1.trans hrt) rfl (by decide +kernel) b1 b2 fun lf hlf st1 h hwf hr ↦ ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hlf
  rcases hlf with rfl | rfl
  · exact .done _ (leaf_wait H hS hp h hwf hr hB1.df rfl (by decide +kernel) (by decide +kernel) (fun _ ↦ hB1.two) fun _ ↦ hB1.limit)
  -- the wait returned `-1`: the function reads `errno`
  obtain ⟨g1, g2⟩ := leaf_words H hS' hwf h.1 (by decide +kernel) (fun _ ↦ hB1.two) fun _ ↦ hB1.limit
  have hz : ∀ {a : BitVec 64}, a + BitVec.ofInt 64 0 = a := BitVec.add_zero _
  have hB2 : Bd rt S σ0 mu m0 σ' st1.data := ⟨hr, h.1.df.trans hB1.df, h.1.regs .rbp _ rfl, (h.1.regs .rbx _ rfl).trans hz, h.1.regs .r15 _ rfl, h.1.regs .r12 _ rfl, g1, g2⟩
  obtain ⟨b3, b4⟩ := body_ok hB2 (h.1.regs .rsp _ rfl) (ex := []) (ret := (Host.addrOf (k + 69)).toBitVec)
  refine lwalk H hS' hp hB2.run rfl (ex := []) nofun rfl rfl (j := 69) w68 h.2.2 rfl (by decide +kernel) b3 b4 fun lf hlf st2 h' hwf' hr' ↦ ?_
  obtain rfl := List.mem_singleton.mp hlf
  obtain ⟨g3, g4⟩ := leaf_words H hS' hwf' h'.1 (by decide +kernel) (fun _ ↦ hB2.two) fun _ ↦ hB2.limit
  have hB3 : Bd rt S σ0 mu m0 σ' st2.data := ⟨hr', h'.1.df.trans hB2.df, h'.1.regs .rbp _ rfl, (h'.1.regs .rbx _ rfl).trans hz, h'.1.regs .r15 _ rfl, h'.1.regs .r12 _ rfl, g3, g4⟩
  have hsp2 : rspOf st2.data = fr m0 := (h'.1.regs .rsp _ rfl).trans hz
  have hR := H.call.1.1.1
  have hpre : CallPre rt S0 σ' st2.data := ⟨hr'.rtPre (j := 80) H.call.1 hsp2 hS, hB3.df, by
    have := H.call.2.2
    rw [hsp2, show (fr m0).toNat = (rspOf m0).toNat - 80 from toNat_sub_of_le (S := 80) (by omega)]
    omega⟩
  refine (Spec.apply (hE σ') h'.2.2.1 hpre).bind fun st3 ⟨hpc3, hsp3, hn, hax, hown, hd3⟩ ↦ ?_
  have hsc : ∀ p, scratch st2.data S0 p → scratchRet st2.data S0 p := fun p hp ↦ by
    rw [scratch_iff hpre.1.1.1] at hp
    exact (scratchRet_iff hpre.1.1.1 hpre.1.1.2.1).mpr (by omega)
  have hns : ∀ i < 8, ¬ scratch st2.data S0 (addrOf hrkOsFunctions + BitVec.ofNat 64 i) := fun i hi hx ↦ (H.os.1.2.2 i hi).2 (by
    have hR2 := H.call.1.1.2.1
    rw [scratch_iff hpre.1.1.1, hsp2, show (fr m0).toNat = (rspOf m0).toNat - 80 from toNat_sub_of_le (S := 80) (by omega)] at hx
    exact (scratchRet_iff hR hR2).mpr (by omega))
  have hr3 : Run rt σ' σ' (scratch st2.data S0) st2.data st3.data := Run.of_writes hr'.rtAt hn.2.2 hn.1 (fun p hp ↦ hpre.1.2.2.2.1 p (hsc p hp))
    (fun p hp ↦ stackOk_mapped hpre.1.1 (hsc p hp)) (fun l hl i hi hx ↦ hpre.1.2.2.2.2.2 l hl i hi (hsc _ hx)) (.inl fun i hi ↦ hn.1 _ (hns i hi))
  have hB4 := back H hS hB3 hsp2 (hr3.post hn.2.1 fun _ hp ↦ .inl hp) hr3.gift rfl hr3.hole hd3
  have hsp4 : rspOf st3.data = fr m0 + 8#64 := by rw [hsp3, hsp2]
  obtain ⟨b5, b6⟩ := body_ok hB4 hsp4 (ex := [(e, 4)]) (ret := (Host.addrOf (k + 66)).toBitVec)
  obtain ⟨c1, c2, c3, c4, c5, -⟩ := b5
  refine lwalk H hS' hp hB4.run rfl (ex := [(e, 4)]) (fun r hr ↦ by
    obtain rfl := List.mem_singleton.mp hr
    exact ⟨Nat.zero_lt_succ _, hown.2.1, fun i hi ↦ ⟨hown.1 i hi, hown.2.2 i hi⟩⟩) rfl rfl (j := 66) w69 (hpc3.trans h'.2.2.2) rfl (by decide +kernel)
    ⟨c1, c2, c3, c4, c5, hax.trans hz.symm, trivial⟩ b6 fun lf hlf st4 h4 hwf4 hr4 ↦ ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hlf
  rcases hlf with rfl | rfl
  · exact .done _ (leaf_wait H hS hp h4 hwf4 hr4 hB4.df rfl (by decide +kernel) (by decide +kernel) (fun _ ↦ hB4.two) fun _ ↦ hB4.limit)
  · exact .done _ (leaf_wait H hS hp h4 hwf4 hr4 hB4.df rfl (by decide +kernel) (by decide +kernel) (fun _ ↦ hB4.two) fun _ ↦ hB4.limit)

/-- **With a held lock an execution of this model stays in the function**, for a futex wait that keeps the caller's memory if it returns. -/
theorem lock_stuck {t : Nat → MachineState} {p : Nat} (ht : Trace t) (hbase : (t 0).data.fsBase = Host.tp) (H : LockPre rt S σ0 mu m0) (hS : 80 + S0 ≤ S) (hp : NativeRustcX64.Placed code k)
    (hE : ErrnoLocationSpec rt S0 e) (hW : ∀ σ, CallSpec (CallThen t) "syscall" (WaitPre rt S0 σ mu) (WaitPost rt S0 σ))
    (h0 : WordAt m0.dmem mu 4 1 ∨ WordAt m0.dmem mu 4 2) (hs : t p = ⟨m0, Kraken.label! entryLabel⟩) : LockStuck t rt S S0 σ0 mu m0 p := by
  by_cases hb : ∃ i, p ≤ i ∧ AtWait rt S S0 σ0 mu m0 (t i) ∧ ∀ j, i < j → ¬ BackFrom (t i).data (t j)
  · exact .inl hb
  refine .inr fun N ↦ ?_
  induction N with
  | zero =>
    obtain ⟨i, h1, h2⟩ := (lock_waits H hS hp h0).along_trace ht hbase hs
    exact ⟨i, Nat.zero_le _, h1, h2⟩
  | succ N ih =>
    obtain ⟨i, h1, h2, h3⟩ := ih
    obtain ⟨k', σ, g1, g2, g3, g4, g5, g6⟩ := id h3
    have hi : t i = ⟨(t i).data, Kraken.label! "syscall"⟩ := congrArg (fun q ↦ (⟨(t i).data, q⟩ : MachineState)) g2
    rcases hW σ _ g5 i hi with ⟨j, h4, h5, h6, h7⟩ | hn
    · obtain ⟨l, h8, h9⟩ := (lock_waits_again H hS hE g1 g3 g4 g6 ⟨h5, h6⟩ h7).along_trace ht hbase rfl
      exact ⟨l, by omega, by omega, h9⟩
    · exact absurd ⟨i, h2, h3, hn⟩ hb

end

#guard_axioms lock_takes
#guard_axioms lock_waits
#guard_axioms lock_waits_again
#guard_axioms lock_stuck

end ProverAsm.Runtime.Eprint.Lock
