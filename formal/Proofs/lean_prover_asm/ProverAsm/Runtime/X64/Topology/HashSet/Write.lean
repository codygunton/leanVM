module

public import ProverAsm.Runtime.X64.Topology.HashSet.Kit
public import ProverAsm.Runtime.X64.Topology.HashSet.Values
public import ProverAsm.Runtime.X64.Topology.HashSet.WriteWalks
public import ProverAsm.Heavy
-- The walks' states, whose registers and writes the proofs read.
import all ProverAsm.Runtime.X64.Topology.HashSet.WriteWalks

/-!
# `Hasher::write` meets its contract

The code first completes the hasher's pending word (`13` to `42`, at most 8 bytes, bytewise from `28`), compresses it
(`53`), then the message's whole words (`90`), and keeps the rest, below 8 bytes (`115` to `146`). Each cut states only
where its next read of the message is, in numbers: nothing is said of the hash.

`St` is the state at every cut; `step` a walk between two cuts, which reads `wl` of the message; `atN` the run from
directive `N`.
-/

namespace ProverAsm.Runtime.Topo.HashSet.Write

open NativeRustcX64 NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Runtime.Hrk ProverX64V3Clmul.Runtime
open NativeRustcX64.Sym hiding toNat_sub_of_le
open ProverX64V3Clmul.KeccakGkr (toNat_sub_of_le)
open ProverX64V3Clmul.Std.HasherWrite (code jumpTargets)

@[expose] public section

/-- **The entry**: the contract's precondition. -/
structure Ent (S : Nat) (m0 : MachineData) : Prop where
  stack : StackOk m0 S
  df : m0.df = false
  self : ReadOk S m0 (reg m0 .rdi) 72
  msg : ReadOk S m0 (reg m0 .rsi) (reg m0 .rdx).toNat
  off : ∀ i < (reg m0 .rdx).toNat, ¬ InRange (reg m0 .rdi) 72 (reg m0 .rsi + BitVec.ofNat 64 i)

/-- The function's writes. -/
def Wr (S : Nat) (m0 : MachineData) (p : BitVec 64) : Prop := scratch m0 S p ∨ InRange (reg m0 .rdi) 72 p

/-- The pushed register, and the callee-saved ones the code leaves alone. -/
def puW : List (Reg64 × Nat) := [(.rbx, 0)]

@[inherit_doc puW]
def csW : List Reg64 := [.rbp, .r12, .r13, .r14, .r15]

/-- **The state at a cut.** -/
structure St (S : Nat) (m0 m : MachineData) : Prop where
  fr : Fr 8 0 [] puW csW m0 m
  rdi : reg m .rdi = reg m0 .rdi
  kept : Kept m0.dmem m.dmem
  same : SameOutside m0.dmem m.dmem (Wr S m0)

/-- What the function's run reaches: its return. -/
def Goal (S : Nat) (m0 : MachineData) (st : MachineState) : Prop :=
  st.pc = retOf m0 ∧ rspOf st.data = rspOf m0 + 8#64 ∧ Saved m0 st.data ∧
    SameOutside m0.dmem st.data.dmem (Wr S m0) ∧ st.data.df = false

/-- The bytes of the message that a walk reads: `(offset, size)`. -/
def rds (m0 : MachineData) (wl : List (Nat × Nat)) : List Blk :=
  wl.map fun q ↦ (reg m0 .rsi + BitVec.ofNat 64 q.1, q.2)

/-- A walk's environment. -/
def envW [Host] (k : Nat) (m0 m : MachineData) (wl : List (Nat × Nat)) : Env :=
  wenv 8 m0 [(reg m0 .rdi, 72)] (rds m0 wl) m (Host.addrOf (k + 0)).toBitVec

/-- A leaf at a cut keeps the frame and the hasher's address; a leaf at the return restores the registers. -/
def leafOk (lf : Leaf) : Bool :=
  match lf.stop with
  | .at _ => decide (lf.S.reg .rsp = some (.ptr 0 0)) && decide (lf.S.reg .rdi = some (.ptr 1 0)) && keepsAll csW lf.S
  | .ret a => decide (a = .load 0 8 8) && decide (lf.S.reg .rsp = some (.ptr 0 16)) && poppedOk puW lf.S &&
      keepsAll csW lf.S
  | _ => false

/-- What is left to show of a leaf: the run from its cut. -/
def Rest [Host] (S k : Nat) (m0 : MachineData) (env : Env) (lf : Leaf) : Prop :=
  match lf.stop with
  | .at i => ∀ st1 : MachineState, St S m0 st1.data → st1.pc = Host.addrOf (k + i) → Match env lf.S st1.data →
      CondsOk env lf.conds → Eventually (step1 Host.exe) (Goal S m0) st1
  | _ => True

end

public section

theorem saved_all (r : Reg64) (h : calleeSaved r = true) : r ∈ csW ∨ r ∈ puW.map (·.1) := by
  cases r <;> first
    | (cases h; done)
    | simp [csW, puW]

theorem one {o n N : Nat} (h0 : 0 < n) (h : o + n ≤ N) : ∀ q ∈ [(o, n)], 0 < q.2 ∧ q.1 + q.2 ≤ N := fun q hq ↦ by
  rw [List.mem_singleton] at hq
  subst hq
  exact ⟨h0, h⟩

theorem rds_sizes (f : Nat → BitVec 64) :
    ∀ wl : List (Nat × Nat), RegionsOk (wl.map (·.2)) (wl.map fun q ↦ (f q.1, q.2))
  | [] => trivial
  | _ :: wl => ⟨rfl, rds_sizes f wl⟩

variable [Host] {S k : Nat} {m0 : MachineData} {st : MachineState}

omit [Host] in
theorem self_win {m : MachineData} (he : Ent S m0) (hk : Kept m0.dmem m.dmem) :
    ∀ w ∈ [((reg m0 .rdi, 72) : Blk)], Win S m0 m w := fun w hw ↦ by
  rw [List.mem_singleton] at hw
  subst hw
  exact he.self.win hk (by decide)

/-- The environment of a walk is well formed: what it reads is in the message. -/
theorem env_wf {m : MachineData} (he : Ent S m0) (hS : 8 ≤ S) (hk : Kept m0.dmem m.dmem) {wl : List (Nat × Nat)}
    (hwl : ∀ q ∈ wl, 0 < q.2 ∧ q.1 + q.2 ≤ (reg m0 .rdx).toNat) : (envW k m0 m wl).WFRo := by
  have hr : ∀ r ∈ rds m0 wl, Win S m0 m r ∧ Apart (reg m0 .rdi) 72 r.1 r.2 := fun r hr ↦ by
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hr
    obtain ⟨h1, h2⟩ := hwl q hq
    have h3 := he.msg.sub (o := q.1) (k := q.2) h2
    refine ⟨h3.win hk h1, (apart_of_off h1 (by decide) h3.2.1 he.self.2.1 fun i hi ↦ ?_).symm⟩
    rw [addr_add]
    exact he.off _ (by omega)
  refine wenv_wf he.stack hS (stackAt_of_kept he.stack hk) (fun r hr' ↦ ?_) (List.pairwise_singleton _ _) fun w hw r hr' ↦ ?_
  · rcases List.mem_append.mp hr' with h | h
    · exact self_win he hk r h
    · exact (hr r h).1
  · rw [List.mem_singleton] at hw
    subst hw
    exact (hr r hr').2

/-- **A leaf**: the state at its cut, or the function's return. -/
theorem leaf_step {m : MachineData} {wl : List (Nat × Nat)} {b : Nat} {lim : List (Nat × Nat × Nat)} {lf : Leaf}
    (he : Ent S m0) (hS : 8 ≤ S) (hk : Kept m0.dmem m.dmem) (hsm : SameOutside m0.dmem m.dmem (Wr S m0))
    (hl : limOk b [72] lim = true) (hb : b ≤ 8) (hok : leafOk lf = true)
    (hfr : lf.S.reg .rsp = some (.ptr 0 ((0 : Nat) : Int)) → keepsAll csW lf.S = true →
      Match (envW k m0 m wl) lf.S st.data → Fr 8 0 [] puW csW m0 st.data)
    (hret : lf.stop = .ret (.load 0 8 8) → Fr 8 0 [] puW csW m0 m)
    (h : lf.Holds (envW k m0 m wl) k st) (hk1 : Kept m.dmem st.data.dmem)
    (hs : SameOutside m.dmem st.data.dmem (InLim (envW k m0 m wl) lim)) (c : Rest S k m0 (envW k m0 m wl) lf) :
    Eventually (step1 Host.exe) (Goal S m0) st := by
  have hs1 : SameOutside m0.dmem st.data.dmem (Wr S m0) := (hsm.trans hs).mono fun p hp ↦ hp.elim id fun hp ↦ by
    rcases inLim hl hp with h | ⟨w, hw, h⟩
    · have h1 := he.stack.1
      refine .inl ((ProverX64V3Clmul.KeccakGkr.scratch_iff h1).mpr ?_)
      rw [fr_toNat he.stack hS] at h
      omega
    · rw [List.mem_singleton] at hw
      subst hw
      exact .inr ((Sym.inRange_iff he.self.2.1).mpr h)
  have hk' : Kept m0.dmem st.data.dmem := fun p hp ↦ hk1 p (hk p hp)
  obtain ⟨cs, S1, stop⟩ := lf
  obtain ⟨hm, hc, hpc⟩ := h
  cases stop <;> simp only [leafOk, Bool.and_eq_true, decide_eq_true_eq, Bool.false_eq_true] at hok
  · exact c st ⟨hfr hok.1.1 hok.2 hm, (hm.regs .rdi _ hok.1.2).trans (BitVec.add_zero _), hk', hs1⟩ hpc hm hc
  · obtain ⟨⟨⟨rfl, h1⟩, h2⟩, h3⟩ := hok
    obtain ⟨h4, h5, h6, h7⟩ := (hret rfl).back hm h1 h2 h3 saved_all hpc
    exact .done _ ⟨h4, h5, ⟨h6, hk'⟩, hs1, h7⟩

/-- **A walk between two cuts**, which reads the bytes `wl` of the message. -/
theorem step (hp : NativeRustcX64.Placed code k) (he : Ent S m0) (hS : 8 ≤ S) (h : St S m0 st.data) (wl : List (Nat × Nat))
    (hwl : ∀ q ∈ wl, 0 < q.2 ∧ q.1 + q.2 ≤ (reg m0 .rdx).toNat) {i : Nat} {al : List (Sym × Nat × Int)}
    {lv : List Leaf} (hw : run code jumpTargets cuts i (cutW (wl.map (·.2)) al) = some lv)
    (hpc : st.pc = Host.addrOf (k + i))
    (ha : AllOf (fun p ↦ p.1.eval (envW k m0 st.data wl) = (envW k m0 st.data wl).base p.2.1 + BitVec.ofInt 64 p.2.2)
      al)
    (hj : retsTo 0 lv = true) (hlim : (lv.all fun lf ↦ writesWithin lf.S [(1, 0, 72)]) = true)
    (hok : lv.all leafOk = true) (cont : AllOf (Rest S k m0 (envW k m0 st.data wl)) lv) :
    Eventually (step1 Host.exe) (Goal S m0) st := by
  refine wstep hp hw (env_wf he hS h.kept hwl) hpc hj (by simp [rds])
    ⟨rfl, rfl, rds_sizes (fun o ↦ reg m0 .rsi + BitVec.ofNat 64 o) wl⟩
    ⟨h.fr.rsp, h.rdi.trans (BitVec.add_zero _).symm, trivial⟩ trivial (fun _ h ↦ nomatch h) ha trivial
    [(1, 0, 72)] hlim fun lf hlf st1 hh hk hs ↦ ?_
  exact leaf_step he hS h.kept h.same (b := 0) rfl (by decide) (List.all_eq_true.mp hok lf hlf)
    (fun h1 h2 hm ↦ h.fr.next he.stack hS (self_win he h.kept) hm hs (b := 0) rfl (by decide) h1 h2)
    (fun _ ↦ h.fr) hh hk hs (mem_of_allOf cont hlf)

/-! ## The rest of the message -/

/-- One register's offset. -/
theorem al_one {m : MachineData} {n : Nat} {r : Reg64} (hr : reg m .rsi = reg m0 .rsi) :
    (at_ r).eval (envW k m0 m [((reg m r).toNat, n)]) =
      (envW k m0 m [((reg m r).toNat, n)]).base 2 + BitVec.ofInt 64 0 := by
  rw [at_, add64]
  refine Eq.trans ?_ (BitVec.add_zero _).symm
  show reg m .rsi + reg m r = reg m0 .rsi + BitVec.ofNat 64 (reg m r).toNat
  rw [hr, BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-- The end: the rest is stored. -/
theorem at146 (hp : NativeRustcX64.Placed code k) (he : Ent S m0) (hS : 8 ≤ S) (h : St S m0 st.data)
    (hpc : st.pc = Host.addrOf (k + 146)) : Eventually (step1 Host.exe) (Goal S m0) st :=
  step hp he hS h [] (fun _ h ↦ nomatch h) w146 hpc trivial (by decide +kernel) (by decide +kernel)
    (by decide +kernel) ⟨trivial, trivial⟩

/-- The rest's last byte. -/
theorem at140 (hp : NativeRustcX64.Placed code k) (he : Ent S m0) (hS : 8 ≤ S) (h : St S m0 st.data)
    (hpc : st.pc = Host.addrOf (k + 140)) (hsi : reg st.data .rsi = reg m0 .rsi)
    (h9 : (reg st.data .r8).toNat + (reg st.data .r9).toNat ≤ (reg m0 .rdx).toNat)
    (hax : (reg st.data .rax).toNat < (reg st.data .r9).toNat) : Eventually (step1 Host.exe) (Goal S m0) st :=
  step hp he hS h [((reg st.data .rax).toNat + (reg st.data .r8).toNat, 1)] (one (by decide) (by omega)) w140 hpc
    ⟨by
      dsimp only
      rw [add64, add64]
      refine Eq.trans ?_ (BitVec.add_zero _).symm
      show reg st.data .rsi + (reg st.data .rax + reg st.data .r8) = reg m0 .rsi + BitVec.ofNat 64 _
      rw [hsi, sum64], trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)
    ⟨fun _ h1 hpc1 _ _ ↦ at146 hp he hS h1 hpc1, trivial⟩

/-- Is there one more byte. -/
theorem at137 (hp : NativeRustcX64.Placed code k) (he : Ent S m0) (hS : 8 ≤ S) (h : St S m0 st.data)
    (hpc : st.pc = Host.addrOf (k + 137)) (hsi : reg st.data .rsi = reg m0 .rsi)
    (h9 : (reg st.data .r8).toNat + (reg st.data .r9).toNat ≤ (reg m0 .rdx).toNat) (h8 : (reg st.data .r9).toNat < 8)
    (hax : (reg st.data .rax).toNat < 8) : Eventually (step1 Host.exe) (Goal S m0) st :=
  step hp he hS h [] (fun _ h ↦ nomatch h) w137 hpc trivial (by decide +kernel) (by decide +kernel)
    (by decide +kernel) ⟨fun _ h1 hpc1 _ _ ↦ at146 hp he hS h1 hpc1, fun st1 h1 hpc1 hm hc ↦ by
      have e8 : reg st1.data .r8 = reg st.data .r8 := hm.regs .r8 _ rfl
      have e9 : reg st1.data .r9 = reg st.data .r9 := hm.regs .r9 _ rfl
      have ea : reg st1.data .rax = reg st.data .rax := hm.regs .rax _ rfl
      have hlt : (reg st.data .rax).toNat % 2 ^ 32 < (reg st.data .r9).toNat % 2 ^ 32 := lt32 (not_false hc.1)
      exact at140 hp he hS h1 hpc1 ((hm.regs .rsi _ rfl).trans hsi) (by rw [e8, e9]; exact h9)
        (by rw [ea, e9]; omega), trivial⟩

/-- `rax or 2`, for `rax` 0 or 4. -/
theorem or2 {env : Env} (h : (env.regs .rax).toNat = 0 ∨ (env.regs .rax).toNat = 4) :
    ((Sym.bin .or .W64 (.reg .rax) (.lit 2)).eval env).toNat = (env.regs .rax).toNat + 2 := by
  simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]
  have hx : env.regs .rax = BitVec.ofNat 64 (env.regs .rax).toNat := by
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  rcases h with h | h <;> rw [h] at hx ⊢ <;> rw [hx] <;> decide

/-- The rest's two bytes. -/
theorem at130 (hp : NativeRustcX64.Placed code k) (he : Ent S m0) (hS : 8 ≤ S) (h : St S m0 st.data)
    (hpc : st.pc = Host.addrOf (k + 130)) (hsi : reg st.data .rsi = reg m0 .rsi)
    (h9 : (reg st.data .r8).toNat + (reg st.data .r9).toNat ≤ (reg m0 .rdx).toNat) (h8 : (reg st.data .r9).toNat < 8)
    (hax : (reg st.data .rax).toNat = 0 ∨ (reg st.data .rax).toNat = 4)
    (hlt : (reg st.data .rax).toNat + 1 < (reg st.data .r9).toNat) : Eventually (step1 Host.exe) (Goal S m0) st :=
  step hp he hS h [((reg st.data .rax).toNat + (reg st.data .r8).toNat, 2)] (one (by decide) (by omega)) w130 hpc
    ⟨by
      dsimp only
      rw [add64, at_, add64]
      refine Eq.trans ?_ (BitVec.add_zero _).symm
      show reg st.data .rax + (reg st.data .rsi + reg st.data .r8) = reg m0 .rsi + BitVec.ofNat 64 _
      rw [hsi, sum64, ← BitVec.add_assoc, ← BitVec.add_assoc, BitVec.add_comm (reg st.data .rax)], trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    ⟨fun st1 h1 hpc1 hm _ ↦ by
      have e8 : reg st1.data .r8 = reg st.data .r8 := hm.regs .r8 _ rfl
      have e9 : reg st1.data .r9 = reg st.data .r9 := hm.regs .r9 _ rfl
      have ea : (reg st1.data .rax).toNat = (reg st.data .rax).toNat + 2 :=
        (congrArg BitVec.toNat (hm.regs .rax _ rfl)).trans (or2 hax)
      exact at137 hp he hS h1 hpc1 ((hm.regs .rsi _ rfl).trans hsi) (by rw [e8, e9]; exact h9) (by rw [e9]; exact h8)
        (by omega), trivial⟩

/-- The rest's four bytes. -/
theorem at118 (hp : NativeRustcX64.Placed code k) (he : Ent S m0) (hS : 8 ≤ S) (h : St S m0 st.data)
    (hpc : st.pc = Host.addrOf (k + 118)) (hsi : reg st.data .rsi = reg m0 .rsi)
    (h9 : (reg st.data .r8).toNat + (reg st.data .r9).toNat ≤ (reg m0 .rdx).toNat) (h8 : (reg st.data .r9).toNat < 8)
    (h4 : 4 ≤ (reg st.data .r9).toNat) : Eventually (step1 Host.exe) (Goal S m0) st :=
  step hp he hS h [((reg st.data .r8).toNat, 4)] (one (by decide) (by omega)) w118 hpc ⟨al_one hsi, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    ⟨fun st1 h1 hpc1 hm hc ↦ by
      have e8 : reg st1.data .r8 = reg st.data .r8 := hm.regs .r8 _ rfl
      have e9 : reg st1.data .r9 = reg st.data .r9 := hm.regs .r9 _ rfl
      have ea : (reg st1.data .rax).toNat = 4 := congrArg BitVec.toNat (hm.regs .rax _ rfl)
      have hlt : 5 < (reg st.data .r9).toNat % 2 ^ 32 := lt32 hc.1
      exact at130 hp he hS h1 hpc1 ((hm.regs .rsi _ rfl).trans hsi) (by rw [e8, e9]; exact h9) (by rw [e9]; exact h8)
        (.inr ea) (by rw [ea, e9]; omega),
    fun st1 h1 hpc1 hm _ ↦ by
      have e8 : reg st1.data .r8 = reg st.data .r8 := hm.regs .r8 _ rfl
      have e9 : reg st1.data .r9 = reg st.data .r9 := hm.regs .r9 _ rfl
      have ea : (reg st1.data .rax).toNat = 4 := congrArg BitVec.toNat (hm.regs .rax _ rfl)
      exact at137 hp he hS h1 hpc1 ((hm.regs .rsi _ rfl).trans hsi) (by rw [e8, e9]; exact h9) (by rw [e9]; exact h8)
        (by omega), trivial⟩

/-- The rest, `r9 < 8` bytes at `r8`. -/
theorem at115 (hp : NativeRustcX64.Placed code k) (he : Ent S m0) (hS : 8 ≤ S) (h : St S m0 st.data)
    (hpc : st.pc = Host.addrOf (k + 115)) (hsi : reg st.data .rsi = reg m0 .rsi)
    (h9 : (reg st.data .r8).toNat + (reg st.data .r9).toNat ≤ (reg m0 .rdx).toNat)
    (h8 : (reg st.data .r9).toNat < 8) : Eventually (step1 Host.exe) (Goal S m0) st :=
  step hp he hS h [] (fun _ h ↦ nomatch h) w115 hpc trivial (by decide +kernel) (by decide +kernel)
    (by decide +kernel)
    ⟨fun st1 h1 hpc1 hm _ ↦ by
      have e8 : reg st1.data .r8 = reg st.data .r8 := hm.regs .r8 _ rfl
      have e9 : reg st1.data .r9 = reg st.data .r9 := hm.regs .r9 _ rfl
      have ea : (reg st1.data .rax).toNat = 0 := congrArg BitVec.toNat (hm.regs .rax _ rfl)
      exact at137 hp he hS h1 hpc1 ((hm.regs .rsi _ rfl).trans hsi) (by rw [e8, e9]; exact h9) (by rw [e9]; exact h8)
        (by omega),
    fun st1 h1 hpc1 hm hc ↦ by
      have e8 : reg st1.data .r8 = reg st.data .r8 := hm.regs .r8 _ rfl
      have e9 : reg st1.data .r9 = reg st.data .r9 := hm.regs .r9 _ rfl
      have ea : (reg st1.data .rax).toNat = 0 := congrArg BitVec.toNat (hm.regs .rax _ rfl)
      have hlt : 1 < (reg st.data .r9).toNat % 2 ^ 32 := lt32 (not_false hc.1)
      exact at130 hp he hS h1 hpc1 ((hm.regs .rsi _ rfl).trans hsi) (by rw [e8, e9]; exact h9) (by rw [e9]; exact h8)
        (.inl ea) (by rw [ea, e9]; omega),
    fun st1 h1 hpc1 hm hc ↦ by
      have e8 : reg st1.data .r8 = reg st.data .r8 := hm.regs .r8 _ rfl
      have e9 : reg st1.data .r9 = reg st.data .r9 := hm.regs .r9 _ rfl
      have hle : 4 ≤ (reg st.data .r9).toNat % 2 ^ 32 := le32 hc.1
      exact at118 hp he hS h1 hpc1 ((hm.regs .rsi _ rfl).trans hsi) (by rw [e8, e9]; exact h9) (by rw [e9]; exact h8)
        (by rw [e9]; omega), trivial⟩

/-! ## The whole words -/

/-- **The loop over the message's words**: `rdx` bytes of them are left at `nd`, `r8` is `n` words on. -/
theorem at90 (hp : NativeRustcX64.Placed code k) (he : Ent S m0) (hS : 8 ≤ S) {nd q : Nat} : ∀ (f : Nat) {n : Nat}
    {st : MachineState}, St S m0 st.data → st.pc = Host.addrOf (k + 90) → reg st.data .rsi = reg m0 .rsi →
    (reg st.data .r8).toNat = nd + 8 * n → (reg st.data .rdx).toNat = 8 * q → nd + 8 * n < 8 * q →
    nd + 8 * q + (reg st.data .r9).toNat ≤ (reg m0 .rdx).toNat → (reg st.data .r9).toNat < 8 → q ≤ n + f →
    Eventually (step1 Host.exe) (Goal S m0) st
  | 0, n, st, _, _, _, _, _, h1, _, _, h2 => absurd h1 (by omega)
  | f + 1, n, st, h, hpc, hsi, hr8, hdx, hlt, hle, h8, hf => by
    have hN := (reg m0 .rdx).isLt
    refine step hp he hS h [((reg st.data .r8).toNat, 8)] (one (by decide) (by omega)) w90 hpc ⟨al_one hsi, trivial⟩
      (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
    have hv : (reg st.data .r8 + 8#64).toNat = nd + 8 * (n + 1) := by
      rw [ProverX64V3Clmul.KeccakGkr.toNat_add_of_lt (i := 8) (by omega)]
      omega
    have hv' : ((Sym.bin .add .W64 (.lit 8) (.reg .r8)).eval
        (envW k m0 st.data [((reg st.data .r8).toNat, 8)])).toNat = nd + 8 * (n + 1) := by
      rw [add64]
      show (8#64 + reg st.data .r8).toNat = _
      rw [BitVec.add_comm, hv]
    refine ⟨fun st1 h1 hpc1 hm hc ↦ ?_, fun st1 h1 hpc1 hm hc ↦ ?_, trivial⟩
    · have e8 : (reg st1.data .r8).toNat = nd + 8 * (n + 1) := (congrArg BitVec.toNat (hm.regs .r8 _ rfl)).trans hv'
      have e9 : reg st1.data .r9 = reg st.data .r9 := hm.regs .r9 _ rfl
      have ed : reg st1.data .rdx = reg st.data .rdx := hm.regs .rdx _ rfl
      have hl := lt64 hc.1
      rw [hv'] at hl
      have hl' : nd + 8 * (n + 1) < (reg st.data .rdx).toNat := hl
      exact at90 hp he hS f h1 hpc1 ((hm.regs .rsi _ rfl).trans hsi) e8 (by rw [ed]; exact hdx) (by omega)
        (by rw [e9]; exact hle) (by rw [e9]; exact h8) (by omega)
    · have e8 : (reg st1.data .r8).toNat = nd + 8 * (n + 1) := (congrArg BitVec.toNat (hm.regs .r8 _ rfl)).trans hv'
      have e9 : reg st1.data .r9 = reg st.data .r9 := hm.regs .r9 _ rfl
      exact at115 hp he hS h1 hpc1 ((hm.regs .rsi _ rfl).trans hsi) (by rw [e8, e9]; omega) (by rw [e9]; exact h8)

/-- The message's bytes from `r8`: its words and the rest. -/
theorem at78 (hp : NativeRustcX64.Placed code k) (he : Ent S m0) (hS : 8 ≤ S) (h : St S m0 st.data)
    (hpc : st.pc = Host.addrOf (k + 78)) (hsi : reg st.data .rsi = reg m0 .rsi)
    (hdx : reg st.data .rdx = reg m0 .rdx) (h8 : (reg st.data .r8).toNat ≤ (reg m0 .rdx).toNat) :
    Eventually (step1 Host.exe) (Goal S m0) st := by
  refine step hp he hS h [] (fun _ h ↦ nomatch h) w78 hpc trivial (by decide +kernel) (by decide +kernel)
    (by decide +kernel) ?_
  have hsub : ((Sym.bin .sub .W64 (.reg .rdx) (.reg .r8)).eval (envW k m0 st.data [])).toNat =
      (reg m0 .rdx).toNat - (reg st.data .r8).toNat := by
    rw [sub64]
    show (reg st.data .rdx - reg st.data .r8).toNat = _
    rw [hdx, BitVec.toNat_sub_of_le (BitVec.le_def.mpr h8)]
  have hrest : ((Sym.bin .and .W32 (.un .trunc .W32 (.bin .sub .W64 (.reg .rdx) (.reg .r8))) (.lit 7)).eval
      (envW k m0 st.data [])).toNat = ((reg m0 .rdx).toNat - (reg st.data .r8).toNat) % 8 := by
    rw [and7, hsub, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (Nat.mod_lt _ (by decide)) (by decide))]
  have hwords : ((Sym.bin .and .W64 (.bin .sub .W64 (.reg .rdx) (.reg .r8)) (.lit 18446744073709551608)).eval
      (envW k m0 st.data [])).toNat = ((reg m0 .rdx).toNat - (reg st.data .r8).toNat) / 8 * 8 := by
    simp only [Sym.eval, BinOp.apply, low_W64, ext_W64] at hsub ⊢
    rw [and_high (c := 3) (by decide), hsub]
  refine ⟨fun st1 h1 hpc1 hm hc ↦ ?_, fun st1 h1 hpc1 hm hc ↦ ?_, trivial⟩
  · have e8 : reg st1.data .r8 = reg st.data .r8 := hm.regs .r8 _ rfl
    have e9 := (congrArg BitVec.toNat (hm.regs .r9 _ rfl)).trans hrest
    have e9' : (reg st1.data .r9).toNat = ((reg m0 .rdx).toNat - (reg st.data .r8).toNat) % 8 := e9
    exact at115 hp he hS h1 hpc1 ((hm.regs .rsi _ rfl).trans hsi) (by rw [e8, e9']; omega) (by rw [e9']; omega)
  · have e8 : reg st1.data .r8 = reg st.data .r8 := hm.regs .r8 _ rfl
    have e9 := (congrArg BitVec.toNat (hm.regs .r9 _ rfl)).trans hrest
    have e9' : (reg st1.data .r9).toNat = ((reg m0 .rdx).toNat - (reg st.data .r8).toNat) % 8 := e9
    have ed := (congrArg BitVec.toNat (hm.regs .rdx _ rfl)).trans hwords
    have ed' : (reg st1.data .rdx).toNat = 8 * (((reg m0 .rdx).toNat - (reg st.data .r8).toNat) / 8) :=
      ed.trans (Nat.mul_comm _ _)
    have hl := lt64 (not_false hc.1)
    rw [hwords] at hl
    have hl' : (reg st.data .r8).toNat < ((reg m0 .rdx).toNat - (reg st.data .r8).toNat) / 8 * 8 := hl
    exact at90 hp he hS (nd := (reg st.data .r8).toNat) (n := 0) _ h1 hpc1 ((hm.regs .rsi _ rfl).trans hsi)
      (by rw [e8]; rfl) ed' (by omega) (by rw [e9']; omega) (by rw [e9']; omega) (Nat.le_add_left _ _)

/-! ## The pending word -/

/-- The pending word is compressed. -/
theorem at53 (hp : NativeRustcX64.Placed code k) (he : Ent S m0) (hS : 8 ≤ S) (h : St S m0 st.data)
    (hpc : st.pc = Host.addrOf (k + 53)) (hsi : reg st.data .rsi = reg m0 .rsi)
    (hdx : reg st.data .rdx = reg m0 .rdx) (h8 : (reg st.data .r8).toNat ≤ (reg m0 .rdx).toNat) :
    Eventually (step1 Host.exe) (Goal S m0) st :=
  step hp he hS h [] (fun _ h ↦ nomatch h) w53 hpc trivial (by decide +kernel) (by decide +kernel)
    (by decide +kernel)
    ⟨fun st1 h1 hpc1 hm _ ↦ by
      have e8 : reg st1.data .r8 = reg st.data .r8 := hm.regs .r8 _ rfl
      exact at78 hp he hS h1 hpc1 ((hm.regs .rsi _ rfl).trans hsi) ((hm.regs .rdx _ rfl).trans hdx)
        (by rw [e8]; exact h8), trivial⟩

/-- Is the pending word complete. -/
theorem at42 (hp : NativeRustcX64.Placed code k) (he : Ent S m0) (hS : 8 ≤ S) (h : St S m0 st.data)
    (hpc : st.pc = Host.addrOf (k + 42)) (hsi : reg st.data .rsi = reg m0 .rsi)
    (hdx : reg st.data .rdx = reg m0 .rdx) : Eventually (step1 Host.exe) (Goal S m0) st :=
  step hp he hS h [] (fun _ h ↦ nomatch h) w42 hpc trivial (by decide +kernel) (by decide +kernel)
    (by decide +kernel)
    ⟨fun st1 h1 hpc1 hm hc ↦ by
      have e8 : reg st1.data .r8 = reg st.data .r8 := hm.regs .r8 _ rfl
      have hle : (reg st.data .r8).toNat ≤ (reg st.data .rdx).toNat := le64 (not_true hc.1)
      exact at53 hp he hS h1 hpc1 ((hm.regs .rsi _ rfl).trans hsi) ((hm.regs .rdx _ rfl).trans hdx)
        (by rw [e8, ← hdx]; exact hle), trivial, trivial⟩

/-- Its last byte. -/
theorem at37 (hp : NativeRustcX64.Placed code k) (he : Ent S m0) (hS : 8 ≤ S) (h : St S m0 st.data)
    (hpc : st.pc = Host.addrOf (k + 37)) (hsi : reg st.data .rsi = reg m0 .rsi)
    (hdx : reg st.data .rdx = reg m0 .rdx) (hax : (reg st.data .rax).toNat < (reg m0 .rdx).toNat) :
    Eventually (step1 Host.exe) (Goal S m0) st :=
  step hp he hS h [((reg st.data .rax).toNat, 1)] (one (by decide) (by omega)) w37 hpc ⟨al_one hsi, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    ⟨fun _ h1 hpc1 hm _ ↦ at42 hp he hS h1 hpc1 ((hm.regs .rsi _ rfl).trans hsi) ((hm.regs .rdx _ rfl).trans hdx),
      trivial⟩

/-- Is there one more byte. -/
theorem at34 (hp : NativeRustcX64.Placed code k) (he : Ent S m0) (hS : 8 ≤ S) (h : St S m0 st.data)
    (hpc : st.pc = Host.addrOf (k + 34)) (hsi : reg st.data .rsi = reg m0 .rsi)
    (hdx : reg st.data .rdx = reg m0 .rdx) (h11 : (reg st.data .r11).toNat ≤ (reg m0 .rdx).toNat) :
    Eventually (step1 Host.exe) (Goal S m0) st :=
  step hp he hS h [] (fun _ h ↦ nomatch h) w34 hpc trivial (by decide +kernel) (by decide +kernel)
    (by decide +kernel)
    ⟨fun _ h1 hpc1 hm _ ↦ at42 hp he hS h1 hpc1 ((hm.regs .rsi _ rfl).trans hsi) ((hm.regs .rdx _ rfl).trans hdx),
    fun st1 h1 hpc1 hm hc ↦ by
      have ea : reg st1.data .rax = reg st.data .rax := hm.regs .rax _ rfl
      have hlt : (reg st.data .rax).toNat < (reg st.data .r11).toNat := lt64 (not_false hc.1)
      exact at37 hp he hS h1 hpc1 ((hm.regs .rsi _ rfl).trans hsi) ((hm.regs .rdx _ rfl).trans hdx)
        (by rw [ea]; omega), trivial⟩

/-- Two bytes of it. -/
theorem at28 (hp : NativeRustcX64.Placed code k) (he : Ent S m0) (hS : 8 ≤ S) (h : St S m0 st.data)
    (hpc : st.pc = Host.addrOf (k + 28)) (hsi : reg st.data .rsi = reg m0 .rsi)
    (hdx : reg st.data .rdx = reg m0 .rdx) (h11 : (reg st.data .r11).toNat ≤ (reg m0 .rdx).toNat)
    (hax : (reg st.data .rax).toNat + 1 < (reg st.data .r11).toNat) : Eventually (step1 Host.exe) (Goal S m0) st :=
  step hp he hS h [((reg st.data .rax).toNat, 2)] (one (by decide) (by omega)) w28 hpc ⟨al_one hsi, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    ⟨fun st1 h1 hpc1 hm _ ↦ by
      have e11 : reg st1.data .r11 = reg st.data .r11 := hm.regs .r11 _ rfl
      exact at34 hp he hS h1 hpc1 ((hm.regs .rsi _ rfl).trans hsi) ((hm.regs .rdx _ rfl).trans hdx)
        (by rw [e11]; exact h11), trivial⟩

/-- Four bytes of it. -/
theorem at13 (hp : NativeRustcX64.Placed code k) (he : Ent S m0) (hS : 8 ≤ S) (h : St S m0 st.data)
    (hpc : st.pc = Host.addrOf (k + 13)) (hsi : reg st.data .rsi = reg m0 .rsi)
    (hdx : reg st.data .rdx = reg m0 .rdx) (h11 : (reg st.data .r11).toNat ≤ (reg m0 .rdx).toNat)
    (h4 : 4 ≤ (reg st.data .r11).toNat) : Eventually (step1 Host.exe) (Goal S m0) st :=
  step hp he hS h [(0, 4)] (one (by decide) (by omega)) w13 hpc
    ⟨hsi.trans (by
      refine Eq.trans ?_ (BitVec.add_zero _).symm
      exact (BitVec.add_zero (reg m0 .rsi)).symm), trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    ⟨fun st1 h1 hpc1 hm hc ↦ by
      have e11 : reg st1.data .r11 = reg st.data .r11 := hm.regs .r11 _ rfl
      have ea : (reg st1.data .rax).toNat = 4 := congrArg BitVec.toNat (hm.regs .rax _ rfl)
      have hlt : 5 < (reg st.data .r11).toNat := lt64 hc.1
      exact at28 hp he hS h1 hpc1 ((hm.regs .rsi _ rfl).trans hsi) ((hm.regs .rdx _ rfl).trans hdx)
        (by rw [e11]; exact h11) (by rw [ea, e11]; exact hlt),
    fun st1 h1 hpc1 hm _ ↦ by
      have e11 : reg st1.data .r11 = reg st.data .r11 := hm.regs .r11 _ rfl
      exact at34 hp he hS h1 hpc1 ((hm.regs .rsi _ rfl).trans hsi) ((hm.regs .rdx _ rfl).trans hdx)
        (by rw [e11]; exact h11), trivial⟩

omit [Host] in
/-- The bytes that complete the pending word are at most the message's. -/
theorem min_le [Kraken.Labels] {env : Env} {x y : Sym} :
    ((Sym.ite (.cmp .ult .W64 x y) x y).eval env).toNat ≤ (y.eval env).toNat := by
  rw [Sym.eval]
  split
  · next h => exact Nat.le_of_lt (lt64 h)
  · exact Nat.le_refl _

/-- **The walk from the entry**, whose leaves are cuts. -/
theorem step0 (hp : NativeRustcX64.Placed code k) (he : Ent S m0) (hS : 8 ≤ S) {lv : List Leaf}
    (hw : run code jumpTargets cuts 0 cutE = some lv)
    (hj : retsTo 0 lv = true) (hlim : (lv.all fun lf ↦ writesWithin lf.S [(0, 0, 8), (1, 0, 72)]) = true)
    (hok : (lv.all fun lf ↦ leafOk lf && pushedOk 8 puW lf.S && decide (lf.stop ≠ .ret (.load 0 8 8))) = true)
    (cont : AllOf (Rest S k m0 (envW k m0 m0 [])) lv) :
    Eventually (step1 Host.exe) (Goal S m0) ⟨m0, Host.addrOf (k + 0)⟩ := by
  have hk0 : Kept m0.dmem m0.dmem := fun _ h ↦ h
  refine wstep (Ws := [(reg m0 .rdi, 72)]) (Rs := []) (j := 0) hp hw (st := ⟨m0, Host.addrOf (k + 0)⟩)
    (env_wf (wl := []) he hS hk0 fun _ h ↦ nomatch h) rfl hj rfl ⟨rfl, rfl, trivial⟩
    ⟨(BitVec.sub_add_cancel _ _).symm, (BitVec.add_zero _).symm, trivial⟩ trivial (fun _ h ↦ nomatch h) trivial trivial
    [(0, 0, 8), (1, 0, 72)] hlim fun lf hlf st1 hh hk hs ↦ ?_
  have h1 := List.all_eq_true.mp hok lf hlf
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
  exact leaf_step (wl := []) (b := 8) (lim := [(0, 0, 8), (1, 0, 72)]) he hS hk0 (fun _ _ ↦ rfl) rfl (Nat.le_refl _)
    h1.1.1 (fun h2 h3 hm ↦ Fr.start he.stack hS (self_win he hk0) he.df hm hs rfl h2 h1.1.2 h3)
    (fun h2 ↦ absurd h2 h1.2) hh hk hs (mem_of_allOf cont hlf)

/-- **The entry.** -/
theorem at0 (hp : NativeRustcX64.Placed code k) (he : Ent S m0) (hS : 8 ≤ S) :
    Eventually (step1 Host.exe) (Goal S m0) ⟨m0, Host.addrOf (k + 0)⟩ := by
  refine step0 hp he hS w0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    ⟨fun st1 h1 hpc1 hm _ ↦ ?_, fun st1 h1 hpc1 hm _ ↦ ?_, fun st1 h1 hpc1 hm hc ↦ ?_,
      fun st1 h1 hpc1 hm hc ↦ ?_, trivial⟩
  · have e8 : (reg st1.data .r8).toNat = 0 := congrArg BitVec.toNat (hm.regs .r8 _ rfl)
    exact at78 hp he hS h1 hpc1 (hm.regs .rsi _ rfl) (hm.regs .rdx _ rfl) (by omega)
  · have e11 : (reg st1.data .r11).toNat ≤ (reg m0 .rdx).toNat :=
      Nat.le_trans (Nat.le_of_eq (congrArg BitVec.toNat (hm.regs .r11 _ rfl))) min_le
    exact at34 hp he hS h1 hpc1 (hm.regs .rsi _ rfl) (hm.regs .rdx _ rfl) e11
  · have e11 : (reg st1.data .r11).toNat ≤ (reg m0 .rdx).toNat :=
      Nat.le_trans (Nat.le_of_eq (congrArg BitVec.toNat (hm.regs .r11 _ rfl))) min_le
    have ea : (reg st1.data .rax).toNat = 0 := congrArg BitVec.toNat (hm.regs .rax _ rfl)
    have hlt := lt64 (not_false hc.1)
    rw [← hm.regs .r11 _ rfl] at hlt
    have hlt' : 1 < (reg st1.data .r11).toNat := hlt
    exact at28 hp he hS h1 hpc1 (hm.regs .rsi _ rfl) (hm.regs .rdx _ rfl) e11 (by omega)
  · have e11 : (reg st1.data .r11).toNat ≤ (reg m0 .rdx).toNat :=
      Nat.le_trans (Nat.le_of_eq (congrArg BitVec.toNat (hm.regs .r11 _ rfl))) min_le
    have hle := le64 hc.1
    rw [← hm.regs .r11 _ rfl] at hle
    exact at13 hp he hS h1 hpc1 (hm.regs .rsi _ rfl) (hm.regs .rdx _ rfl) e11 hle

/-- **`Hasher::write` meets its contract**, with 8 bytes of stack. -/
theorem sip_write_spec (hp : NativeRustcX64.Placed code k) (hS : 8 ≤ S) : SipWriteSpec S := by
  rintro m0 ⟨h1, h2, h3, h4, h5⟩
  rw [show Kraken.label! sipWriteLabel = Host.addrOf (k + 0) from hp.label (j := 0) rfl]
  refine (at0 hp ⟨h1, h2, h3, h4, h5⟩ hS).mono fun st h ↦ ?_
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩

#guard_axioms sip_write_spec

end

end ProverAsm.Runtime.Topo.HashSet.Write
